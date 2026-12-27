import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28140 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 8265042148516679974936) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 882793497424855054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638241481)) (node (node (lf 92919001325703) (lf 774711497837576227) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633913990596238000266) (lf 7084387486198430908456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 1044925280483147812) (lf 131405532684431) (lf 131405532684431)) (lf 1693417238545760312)) (node (node (lf 927828394321764486) (lf 900827140743299136) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 2007189) (lf 8265060179407863906358) (lf 2007189) (lf 2007189)) (lf 1827033) (lf 3440925)) (node (node (lf 10671546503) (lf 7822239221555506102288) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 107762877620292) (lf 4362592311) (lf 4362592311)) (lf 1843423) (lf 3408207))) (node (node (node (lf 1089541) (lf 918841536031588368) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 8264898036627138740254) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527527676485877768) (lf 765702107344224292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68726792478765)) (node (node (lf 1006739467) (lf 837764099630121004) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 7822338313941447966760) (lf 11611185293) (lf 11611185293)) (node (lf 114912858317001) (lf 8707718980185845383210) (lf 114912858317001) (lf 114912858317001)) (lf 2072701)) (node (node (lf 114908697059465) (lf 927851487487967304) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076626847213796245654) (lf 7822338323837052616762) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288969) (lf 3457325)) (node (node (lf 88520954912905) (lf 9298077826646756917264) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405495) (lf 1071944681372106760) (lf 106115691405495) (lf 106115691405495)) (lf 1925349) (lf 3391835))) (node (node (node (lf 11074183301) (lf 878301993096364056) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 7822257243650597011486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 882798996190953514) (lf 13893214411) (lf 13893214411)) (lf 909391)) (node (node (lf 5167751181) (lf 1135001675037114412) (lf 5167751181) (lf 5167751181)) (node (lf 3288703017) (lf 7822257251347178405932) (lf 3288703017) (lf 3288703017)) (lf 15101206729) (lf 16913268928)) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 8265060184905422045248) (lf 12416639129) (lf 12416639129)) (lf 680011) (lf 3391803)) (node (node (lf 10671579283) (lf 7084306412609045069848) (lf 10671579283) (lf 10671579283)) (node (lf 1581247) (lf 720654015100207116) (lf 1581247) (lf 1581247)) (lf 7852630117) (lf 3211625))) (node (node (node (lf 1122313) (lf 1135014318682636312) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 9298113863140357341214) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 1044936279357980728) (lf 121509793800333) (lf 121509793800333)) (lf 68727329415253)) (node (node (lf 43432789811215) (lf 864793387331960867) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (lf 102762974726248130400632852) (lf 3408145)) (node (node (lf 954846693886673028) (lf 6862900443329807499280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845856939) (lf 9298167931624653324364) (lf 16845856939) (lf 16845856939)) (lf 6510321741) (lf 3342661)) (node (node (lf 1288063580368977934) (lf 8264961083723387158552) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681115943859833552900) (lf 8707601870102859120652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274535) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 9298077831044803428376) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 1098966279539032078) (lf 15503843527) (lf 15503843527)) (lf 1049465172316979368)) (node (node (lf 110510650499205) (lf 864783498371137576) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 7822257249148155150376) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125265038) (lf 8707691955289546227748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1024123)) (node (node (lf 26939175854093) (lf 927848738507571264) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 8265096208204882935862) (lf 31339772796967) (lf 31339772796967)) (lf 1728711) (lf 3359007)) (node (node (lf 1253401) (lf 7822257235954015617040) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 1098992666072997968) (lf 532543) (lf 532543)) (lf 1585320401323098192) (lf 3391829))) (node (node (node (lf 2483134469) (lf 954842291477438480) (lf 2483134469) (lf 2483134469)) (node (lf 11342749829) (lf 7084324430306089467934) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 1044925284241702948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093)) (node (node (lf 11476770955) (lf 864785697394393132) (lf 11476770955) (lf 11476770955)) (node (lf 3288686607) (lf 9298086847040151207976) (lf 3288686607) (lf 3288686607)) (node (lf 123709085573321) (lf 1044936275599491120) (lf 123709085573321) (lf 123709085573321)) (lf 1711436586065690716)) (node (node (lf 114909770817673) (lf 1135017070347386952) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558553) (lf 8265069188806141919290) (lf 35737953558553) (lf 35737953558553)) (lf 5973286937) (lf 3326257)) (node (node (lf 6789122479188201341064) (lf 9298113855443775946768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565935583414) (lf 7674611221371986198536) (lf 105565935583414) (lf 105565935583414)) (lf 1990887) (lf 3375457))) (node (node (node (lf 2617319431) (lf 878304192119652376) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 7527136360068471586846) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 97867272699952) (lf 13893197963) (lf 13893197963)) (lf 1958125)) (node (node (lf 112711552835723) (lf 864791194952532022) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 7527136367765052981292) (lf 4362477585) (lf 4362477585)) (lf 8265082710607389065360) (lf 3260675)) (node (node (lf 5704425491) (lf 1135023667417153620) (lf 5704425491) (lf 5704425491)) (node (lf 12416524441) (lf 9298086860234290741312) (lf 12416524441) (lf 12416524441)) (lf 1007643) (lf 3350935)) (node (node (lf 12550627467) (lf 9297915701458217795608) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 738678309214519308) (lf 565315) (lf 565315)) (lf 7852564517) (lf 3195245))) (node (node (node (lf 13745036271621) (lf 878304192522305566) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521160329) (lf 7084324435803647606824) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707800064226900869260) (lf 1044949473497514064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13724936101522781798484)) (node (node (lf 5301854223) (lf 900827140340645946) (lf 5301854223) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 7822257256844736544822) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 9003002018649834406084) (lf 3227925)) (node (node (lf 1677910023) (lf 9297870661063897497616) (lf 1677910023) (lf 1677910023)) (node (lf 16980123835) (lf 87970057707528) (lf 16980123835) (lf 16980123835)) (lf 8389369941) (lf 3408201)) (node (node (lf 105014032031887) (lf 7527109335172172431384) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 8707628891700623392780) (lf 125908377215173) (lf 125908377215173)) (lf 15638257863) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 711647908310794256) (lf 1335431) (lf 1335431)) (node (lf 1008911880453030032) (lf 9298113859841822457880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259987013) (lf 765699907515662356) (lf 57729259987013) (lf 57729259987013)) (lf 7449960523)) (node (node (lf 110511187435657) (lf 954855490918711336) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 7527136365566029725736) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 855775192826642470) (lf 44535523155985) (lf 44535523155985)) (lf 1007731)) (node (node (lf 10035244958226898321416) (lf 954870336271843392) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11437260579666835849238) (lf 7527136375461634375738) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1630359) (lf 3490079)) (node (node (lf 31337759285257) (lf 7527136352371890192400) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341815) (lf 7674476113383164837896) (lf 4228341815) (lf 4228341815)) (lf 193520556769360) (lf 3539285))) (node (node (node (lf 4630814725) (lf 1134996725959720976) (lf 4630814725) (lf 4630814725)) (node (lf 3691323431) (lf 9297933719155262193694) (lf 3691323431) (lf 3691323431)) (node (lf 8560262142083443769480) (lf 828753601639153702) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980484301)) (node (node (lf 13624500363) (lf 900827139401121836) (lf 13624500363) (lf 13624500363)) (node (lf 7449485351) (lf 7084369473998944649260) (lf 7449485351) (lf 7449485351)) (node (lf 123709085573265) (lf 8781532985775163473976) (lf 123709085573265) (lf 123709085573265)) (lf 25636585534)) (node (node (lf 936836693155233932) (lf 1008918479804039244) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655833) (lf 9298167921729048674362) (lf 3825655833) (lf 3825655833)) (lf 14564368537) (lf 3309875)) (node (node (lf 7969822190145161576584) (lf 6715326495137909162008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 7674674271766769500168) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3514795))) (node (node (node (lf 10134560903) (lf 918817891967852568) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 9298023791147809767454) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710733) (lf 114359947362352) (lf 59928551710733) (lf 59928551710733)) (lf 1941713)) (node (node (lf 774698310208405636) (lf 954870335600754742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132547092496) (lf 9298023798844391161900) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1745107) (lf 3326211)) (node (node (lf 10182981044251920580612) (lf 6346364587667236257808) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909018) (lf 8265069196502723313736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1810635) (lf 3473729)) (node (node (lf 156136825372692) (lf 7379472332187444281368) (lf 156136825372692) (lf 156136825372692)) (node (lf 1630403) (lf 882793497290637324) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 918841536971112478) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 7822194198753371848744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806735) (lf 747687701318516772) (lf 61028331806735) (lf 61028331806735)) (lf 1135041812513980628)) (node (node (lf 113809185431687) (lf 954870335869190202) (lf 113809185431687) (lf 113809185431687)) (node (lf 12013838485) (lf 7527136373262611120182) (lf 12013838485) (lf 12013838485)) (lf 9003002017000365523092) (lf 3375385)) (node (node (lf 3691241495) (lf 9297915697060171284496) (lf 3691241495) (lf 3691241495)) (node (lf 2072769) (lf 1004417075240370184) (lf 2072769) (lf 2072769)) (lf 1024093) (lf 3293515)) (node (node (lf 8191210140627843104910) (lf 9297996766251510611992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 7674674273965792755724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 878301992559493136) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 6862945487022662680606) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1098966279941685268) (lf 57729259970569) (lf 57729259970569)) (lf 16846250155)) (node (node (lf 7379382255801213173892) (lf 1008913530189774888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 9298023796645367906344) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 8781478932684030279718) (lf 53331750395977) (lf 53331750395977)) (lf 16980598971)) (node (node (lf 10035389090457605734408) (lf 1008913531800387648) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505322663) (lf 9298023806540972556346) (lf 135802505322663) (lf 135802505322663)) (lf 6510288981) (lf 3227941)) (node (node (lf 84628054252196339615170568) (lf 7822320286348798918672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228309023) (lf 765699906710355976) (lf 4228309023) (lf 4228309023)) (lf 8302034753247350751392) (lf 3473751))) (node (node (node (lf 13221568645) (lf 878294296514854936) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 9297978755151535980574) (lf 127005875314855) (lf 127005875314855)) (node (lf 7181279307) (lf 93469226172458) (lf 7181279307) (lf 7181279307)) (lf 1957999)) (node (node (lf 1140957189) (lf 1008900885470511148) (lf 1140957189) (lf 1140957189)) (node (lf 7449436199) (lf 9297978762848117375020) (lf 7449436199) (lf 7449436199)) (lf 114912724066449) (lf 2072801)) (node (node (lf 3422724115) (lf 1008919577168183374) (lf 3422724115) (lf 3422724115)) (node (lf 3825541145) (lf 8265042170506912530496) (lf 3825541145) (lf 3825541145)) (lf 1008925627771322520) (lf 3424567)) (node (node (lf 221203) (lf 8264852997332330070040) (lf 221203) (lf 221203)) (node (lf 175926223028280) (lf 8707800026287440527368) (lf 175926223028280) (lf 175926223028280)) (lf 8929278100447367282850) (lf 3260771))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 8265060166213724373022) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 936846589766008882) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056519836713138)) (node (node (lf 918828891648401540) (lf 1008913531129298998) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289668611578869858322) (lf 9298059827641410191404) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1744981) (lf 3293449)) (node (node (lf 10268876933) (lf 7822104113566684741648) (lf 10268876933) (lf 10268876933)) (node (lf 12819325099) (lf 7822347340931912024140) (lf 12819325099) (lf 12819325099)) (lf 2056347) (lf 3178821)) (node (node (lf 1302559) (lf 9297933715856727310360) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1071944681640542220) (lf 55531042054213) (lf 55531042054213)) (lf 15369543845) (lf 3342709))) (node (node (node (lf 79791760605864921497911300) (lf 1134993975837745182) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7181131819) (lf 7084369471799921393704) (lf 7181131819) (lf 7181131819)) (node (lf 12322920481182758551566) (lf 7010528450110397169700) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7852597305)) (node (node (lf 711647915559436422) (lf 1135009371618508858) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2007225) (lf 9298023804341949300790) (lf 2007225) (lf 2007225)) (lf 679959) (lf 3490073)) (node (node (lf 10268893319) (lf 8264916043329066860560) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 78070896001038) (lf 35738356244535) (lf 35738356244535)) (lf 14832804045) (lf 3457357)) (node (node (lf 106113677910169) (lf 7822284261949826400280) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 747685508603494414) (lf 1630279) (lf 1630279)) (lf 7047274569) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 9298059816646293913624) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893181639) (lf 936836692953399310) (lf 13893181639) (lf 13893181639)) (lf 15638241449)) (node (node (lf 110511187370119) (lf 774711505823563816) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 7379535391378320605224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297862) (lf 1062939679261065252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 206715166064696)) (node (node (lf 927828394254614662) (lf 918839882200645667) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443023509) (lf 9298077847537477845046) (lf 16443023509) (lf 16443023509)) (lf 1777863) (lf 3473693)) (node (node (lf 12282224791) (lf 8264961079325340647440) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 114359947386960) (lf 35738356211743) (lf 35738356211743)) (lf 1827023) (lf 3457359))) (node (node (node (lf 1409359877) (lf 927848735286345744) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 9297915704756752678942) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99135754527527676485861384) (lf 90170691289124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68726792233005)) (node (node (lf 2885787659) (lf 837764093187670060) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 8265060171711282511912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 8781505956480817807402) (lf 123709085573325) (lf 123709085573325)) (lf 14020088513050675347548)) (node (node (lf 114909770817679) (lf 954873085252239432) (lf 114909770817679) (lf 114909770817679)) (node (lf 9076653869361651826838) (lf 8265060181606887161914) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794713) (lf 3211569)) (node (node (lf 101715631349909) (lf 8265069165716397735952) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 1098966279136378888) (lf 106115691405471) (lf 106115691405471)) (lf 1876163) (lf 3490139))) (node (node (node (lf 13221666949) (lf 837753097467224088) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 8264979101420431556638) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 1044928582776586282) (lf 15772262603) (lf 15772262603)) (lf 16040943823)) (node (node (lf 81000834017446539126980612) (lf 1135001672419401772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 8264979109117012951084) (lf 4362477613) (lf 4362477613)) (lf 123709085524113) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 1135023662652096547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719513) (lf 9298077853035035983936) (lf 106115288719513) (lf 106115288719513)) (lf 1007699) (lf 3473723)) (node (node (lf 10671579275) (lf 7379454317788934766616) (lf 10671579275) (lf 10671579275)) (node (lf 1581241) (lf 7674485122781442850828) (lf 1581241) (lf 1581241)) (lf 7315693637) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 756691601501478942) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168319113) (lf 9298167906335885885470) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886822541) (lf 1062950677867495480) (lf 130305886822541) (lf 130305886822541)) (lf 8389566565)) (node (node (lf 5301739535) (lf 864793393975787578) (lf 5301739535) (lf 5301739535)) (node (lf 16308953267) (lf 9298113870836938735660) (lf 16308953267) (lf 16308953267)) (lf 102762974708232082422267924) (lf 3457297)) (node (node (lf 1237015) (lf 7084261372214724771856) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 9298113889528636407886) (lf 105015911276715) (lf 105015911276715)) (lf 8389402717) (lf 3293511)) (node (node (lf 10551816850382935736334) (lf 9297978751853001097240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747322053) (lf 747674507178983436) (lf 117111747322053) (lf 117111747322053)) (lf 7449927751) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 107215269134371) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 8265069170114444247064) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893165191) (lf 6789167509130851991566) (lf 13893165191) (lf 13893165191)) (lf 7449976939)) (node (node (lf 92919001325701) (lf 878307491728326696) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 8264979106917989695528) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 8707718976887310499876) (lf 1712209) (lf 1712209)) (lf 8389615731)) (node (node (lf 26939175837705) (lf 954868679756480547) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638441930775) (lf 9298113876334496874550) (lf 34638441930775) (lf 34638441930775)) (lf 2023635) (lf 3408159)) (node (node (lf 13745439023113) (lf 8264979093723850162192) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 720652915320127496) (lf 4362592287) (lf 4362592287)) (lf 1585320401323098192) (lf 3424597))) (node (node (node (lf 4630618117) (lf 954870333050617872) (lf 4630618117) (lf 4630618117)) (node (lf 15369314469) (lf 7379472335485979164702) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 1062939682751217700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061)) (node (node (lf 10403045515) (lf 864785690951942188) (lf 10403045515) (lf 10403045515)) (node (lf 7449485355) (lf 8265096200508301541416) (lf 7449485355) (lf 7449485355)) (node (lf 14027448521) (lf 1062953972912341040) (lf 14027448521) (lf 14027448521)) (lf 14020088513050675347548)) (node (node (lf 720655664502898824) (lf 927853686511222860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543159) (lf 9298086856935755857978) (lf 4362543159) (lf 4362543159)) (lf 729113) (lf 3162419)) (node (node (lf 7969714099905612644488) (lf 9298167898639304491024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565935583390) (lf 828737101985349640) (lf 105565935583390) (lf 105565935583390)) (lf 1892547) (lf 3408225))) (node (node (node (lf 4764803079) (lf 864780748853870616) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061863) (lf 7600923336363444011038) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634004080183119200394) (lf 101165807632432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1958121)) (node (node (lf 95117487743109) (lf 878307492667850806) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055115281) (lf 7600923344060025405484) (lf 26941055115281) (lf 26941055115281)) (lf 696403) (lf 3285391)) (node (node (lf 1677893637) (lf 1135030264486920288) (lf 1677893637) (lf 1677893637)) (node (lf 106115288604825) (lf 8265096213702441074752) (lf 106115288604825) (lf 106115288604825)) (lf 12765696388744587329562) (lf 3375425)) (node (node (lf 837756402512576650) (lf 6715389545532692463640) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 581699) (lf 765699906978791436) (lf 581699) (lf 581699)) (lf 16443580645) (lf 3244397))) (node (node (node (lf 40133315338245) (lf 864780749256523806) (lf 40133315338245) (lf 40133315338245)) (node (lf 828755251310133384) (lf 7379472340983537303592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854109071898132620) (lf 1098992669026058320) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662549)) (node (node (lf 87420906365067) (lf 918841538850160698) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466533) (lf 8264979114614571089974) (lf 1466533) (lf 1466533)) (lf 8117540287063797563540) (lf 3277077)) (node (node (lf 3691192343) (lf 6346436645261274316816) (lf 3691192343) (lf 3691192343)) (node (lf 1532077) (lf 855758701561626632) (lf 1532077) (lf 1532077)) (lf 761941) (lf 3424585)) (node (node (lf 105014031999119) (lf 7600896311467144855576) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 828739301008605196) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 711647910458277904) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 9298167903037351002136) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 87970862727188) (lf 40136939708425) (lf 40136939708425)) (lf 7181262891)) (node (node (lf 110512261177481) (lf 1008898681950502947) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 7600923341861002149928) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1044926379994775590) (lf 53331750412361) (lf 53331750412361)) (lf 1007723)) (node (node (lf 10035389073414974177288) (lf 1008911876090232867) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 7600923351756606799930) (lf 101717107957927) (lf 101717107957927)) (lf 2023575) (lf 3522847)) (node (node (lf 10330428896601853558792) (lf 7822284257551779889168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341791) (lf 6789041405042750504968) (lf 4228341791) (lf 4228341791)) (lf 15101304993) (lf 3359063))) (node (node (node (lf 9463472261) (lf 1134986279256612880) (lf 9463472261) (lf 9463472261)) (node (lf 6912663591) (lf 6863008537417445982238) (lf 6912663591) (lf 6912663591)) (node (lf 8560262142083443753096) (lf 855775199403425830) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16980484269)) (node (node (lf 1155085) (lf 918841537910636588) (lf 1155085) (lf 1155085)) (node (lf 4228259855) (lf 7379517379178834346028) (lf 4228259855) (lf 4228259855)) (node (lf 14027448465) (lf 8781695115361749106744) (lf 14027448465) (lf 14027448465)) (lf 210014909087806)) (node (node (lf 936836693155233928) (lf 1135019267223158860) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953443865) (lf 7527172407557188288576) (lf 35737953443865) (lf 35737953443865)) (lf 15101272265) (lf 3326259)) (node (node (lf 7969822190145161560200) (lf 6862900447727854010392) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356228145) (lf 7674701293364533772296) (lf 35738356228145) (lf 35738356228145)) (lf 1925283) (lf 3539297))) (node (node (node (lf 11208302727) (lf 918841536568459288) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 7822320294045380313118) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 127554087092272) (lf 59928551661581) (lf 59928551661581)) (lf 1908945)) (node (node (lf 918813498284261508) (lf 1008906378532012067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (lf 1728707) (lf 3350935)) (node (node (lf 10268876947) (lf 6715299469142098378768) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957843482) (lf 8265096218100487585864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1810587) (lf 3506497)) (node (node (lf 156136825372684) (lf 7527046284777389129752) (lf 156136825372684) (lf 156136825372684)) (node (lf 1663171) (lf 936836692819181580) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 927848736225869854) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962452104) (lf 8264916056523206393896) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197523471) (lf 6789149506826970382372) (lf 61028197523471) (lf 61028197523471)) (lf 16577880247)) (node (node (lf 113810124972175) (lf 1008908582051905594) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443138197) (lf 7600923349557583544374) (lf 16443138197) (lf 16443138197)) (lf 729159) (lf 3408153)) (node (node (lf 84022336846697872777953286) (lf 6862963493724590800912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2072749) (lf 87970326142988) (lf 2072749) (lf 2072749)) (lf 15101305045) (lf 3375437)) (node (node (lf 8191210140627843072142) (lf 7379562404179991855128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 8781478918390379118604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 878304191582781456) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 7084306415907579953182) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 7674584206371291693076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187)) (node (node (lf 7379454313395251101828) (lf 1134999476013858856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532859376786292748) (lf 7822320299542938452008) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388905489) (lf 855777391849898026) (lf 44535388905489) (lf 44535388905489)) (lf 16846315707)) (node (node (lf 79724190736521) (lf 1135012670153392192) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 7822320309438543102010) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5973385289) (lf 3326245)) (node (node (lf 10330573028832560988168) (lf 9298059812248247402512) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516151) (lf 87970057420808) (lf 516151) (lf 516151)) (lf 942183) (lf 3490135))) (node (node (node (lf 10000375941) (lf 774702701744513048) (lf 10000375941) (lf 10000375941)) (node (lf 819747502366670982) (lf 7084387480700872769566) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5167996939) (lf 801734202898137130) (lf 5167996939) (lf 5167996939)) (lf 909419)) (node (node (lf 3020038157) (lf 1008900880973979692) (lf 3020038157) (lf 3020038157)) (node (lf 7449600043) (lf 7084387488397454164012) (lf 7449600043) (lf 7449600043)) (lf 15101206733) (lf 2072769)) (node (node (lf 3422740499) (lf 1008919579315667022) (lf 3422740499) (lf 3422740499)) (node (lf 11511056563710617518104) (lf 9298059838636526469184) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 761931) (lf 3506487)) (node (node (lf 221195) (lf 9297870665461944008728) (lf 221195) (lf 221195)) (node (lf 175926223028272) (lf 8781587002582412951560) (lf 175926223028272) (lf 175926223028272)) (lf 7315726437) (lf 3309923))) (node (node (node (lf 11208417415) (lf 1134990677302861848) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 9298077834343338311710) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 855785095008075832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157)) (node (node (lf 1171471) (lf 1135007169977434147) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 8265060173910305767468) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 64327135043605) (lf 3178765)) (node (node (lf 117108257235077) (lf 8264825971336519286800) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325083) (lf 9298086866831360507980) (lf 12819325083) (lf 12819325083)) (lf 9224371956932425629850) (lf 3195205)) (node (node (lf 1288046537603203086) (lf 6863008534118911098904) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 46734143692805) (lf 1098966279404814348) (lf 46734143692805) (lf 46734143692805)) (lf 9003074085041038983332) (lf 3252619))) (node (node (node (lf 79791760605869319544422404) (lf 1134996726899245086) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837764100167843978) (lf 7822239234749645635624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12322920481182758518798) (lf 8707628904894762926116) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 206715971502168)) (node (node (lf 7600770206283894702214) (lf 1135009369000796218) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443187349) (lf 8265042165009354391606) (lf 16443187349) (lf 16443187349)) (lf 581655) (lf 3522841)) (node (node (lf 12282175639) (lf 9297933711458680799248) (lf 12282175639) (lf 12282175639)) (node (lf 4362592315) (lf 936830091924209684) (lf 4362592315) (lf 4362592315)) (lf 16980353237) (lf 3490125)) (node (node (lf 123705863954585) (lf 8265006119719660945432) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302198343) (lf 765699907113009166) (lf 5302198343) (lf 5302198343)) (lf 7047258185) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 7822338305145354944536) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503794375) (lf 1044923084010487822) (lf 15503794375) (lf 15503794375)) (lf 128108474212521)) (node (node (lf 84122371432581) (lf 774711499381112872) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 7527109343968265453608) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 7674674287159932289060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1693417238545760312)) (node (node (lf 1187857) (lf 918839882200670272) (lf 1187857) (lf 1187857)) (node (lf 1098979476094877844) (lf 8265069186607118663734) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 2023641) (lf 3490077)) (node (node (lf 12282159239) (lf 9297978747454954586128) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 114354779979824) (lf 4362592311) (lf 4362592311)) (lf 1826975) (lf 3539279))) (node (node (node (lf 4630585349) (lf 954842291477176336) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 6715389548831227346974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 828752502127525924) (lf 110514274869385) (lf 110514274869385)) (lf 13429788191944845590572)) (node (node (lf 5033287691) (lf 878304193461829676) (lf 5033287691) (lf 5033287691)) (node (lf 3288686631) (lf 9298077839840896450600) (lf 3288686631) (lf 3288686631)) (node (lf 14027448525) (lf 855785088431358000) (lf 14027448525) (lf 14027448525)) (lf 1711436586065756268)) (node (node (lf 88520417976457) (lf 1008916280780783688) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 9298077849736501100602) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288921) (lf 3244337)) (node (node (lf 101715094446217) (lf 9298086833846011674640) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 7674584199774221926408) (lf 106115691372703) (lf 106115691372703)) (lf 1876131) (lf 3539291))) (node (node (node (lf 13221798021) (lf 837759151089598488) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 9297996769550045495326) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 1062942981286101034) (lf 13758980235) (lf 13758980235)) (lf 16040911055)) (node (node (lf 95117487743115) (lf 1135014320024813612) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 9297996777246626889772) (lf 3288702993) (lf 3288702993)) (lf 14027399313) (lf 3187075)) (node (node (lf 1220629) (lf 1135023665269669972) (lf 1220629) (lf 1220629)) (node (lf 101717107875993) (lf 7822347334334842257472) (lf 101717107875993) (lf 101717107875993)) (lf 1007691) (lf 3506491)) (node (node (lf 12550660251) (lf 7600815246673852039192) (lf 12550660251) (lf 12550660251)) (node (lf 1581217) (lf 666609713886167052) (lf 1581217) (lf 1581217)) (lf 7315693605) (lf 3342697))) (node (node (node (lf 40133315338247) (lf 756691603313459230) (lf 40133315338247) (lf 40133315338247)) (node (lf 128105521160357) (lf 6715389554328785485864) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132676) (lf 936856485370658884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566549)) (node (node (lf 2080497675) (lf 864793387533336634) (lf 2080497675) (lf 2080497675)) (node (lf 12550824083) (lf 9298167914032467279916) (lf 12550824083) (lf 12550824083)) (lf 119311307415701) (lf 3522833)) (node (node (lf 1677910035) (lf 7822131135164449013776) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 9298167932724164952142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 794717) (lf 3342663)) (node (node (lf 88521357615247) (lf 7084387477402337886232) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840344261) (lf 8781397853597086302220) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 113262784528419) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079192) (lf 9298086838244058185752) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 8560117990604973473806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742795)) (node (node (lf 110511187370117) (lf 900827139132686376) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 9297996775047603634216) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 6789167522324991524902) (lf 44535523156041) (lf 44535523156041)) (lf 8389615723)) (node (node (lf 44533509398541) (lf 954868685058244672) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437260579666835947558) (lf 9298167919530025418806) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1728663) (lf 3440927)) (node (node (lf 31337759301653) (lf 9297996761853464100880) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341815) (lf 630578717843881992) (lf 4228341815) (lf 4228341815)) (lf 193520556802136) (lf 3473749))) (node (node (node (lf 2483200005) (lf 1008913528579162128) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 7822194193255813709854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560226109437932765320) (lf 765703206855852070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941)) (node (node (lf 11476787339) (lf 878307491996762156) (lf 11476787339) (lf 11476787339)) (node (lf 4228259879) (lf 9298113868637915480104) (lf 4228259879) (lf 4228259879)) (node (lf 114912858284177) (lf 7674674294856513683506) (lf 114912858284177) (lf 114912858284177)) (lf 1711436585663037532)) (node (node (lf 7674566190327676371080) (lf 954875282128011340) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772715033) (lf 8265096210403906191418) (lf 31339772715033) (lf 31339772715033)) (lf 15101272277) (lf 3227955)) (node (node (lf 7969822190145161576596) (lf 6198817661073102192664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105565935550622) (lf 936823494652854280) (lf 105565935550622) (lf 105565935550622)) (lf 1892515) (lf 3440993))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128487) (lf 7822284265248361283614) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 104464342564912) (lf 1679437) (lf 1679437)) (lf 1958097)) (node (node (lf 112709673787525) (lf 900827140072210486) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 7822284272944942678060) (lf 35737416605713) (lf 35737416605713)) (lf 942163) (lf 3293443)) (node (node (lf 5704458261) (lf 5829855753602429288464) (lf 5704458261) (lf 5704458261)) (node (lf 864792845495894168) (lf 9298113881832055013440) (lf 864792845495894168) (lf 864792845495894168)) (lf 1827037) (lf 3408193)) (node (node (lf 156132396138508) (lf 6862963498122637312024) (lf 156132396138508) (lf 156132396138508)) (node (lf 614467) (lf 87970325856268) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 878307491057238046) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044936279962468516) (lf 7527046293573482151976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854107422429315212) (lf 1062977066146562152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549845)) (node (node (lf 113809185431691) (lf 927848738104918074) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466517) (lf 9297996782744185028662) (lf 1466517) (lf 1466517)) (lf 9003002018649834406036) (lf 3293461)) (node (node (lf 2080563219) (lf 6862945479326081286160) (lf 2080563219) (lf 2080563219)) (node (lf 2072763) (lf 936823494854443016) (lf 2072763) (lf 2072763)) (lf 8389369933) (lf 3457353)) (node (node (lf 8191075032088930599054) (lf 7822257240352062128152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 855760899175481356) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 878288798419763216) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 6346436652957855711262) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 936836693356052500) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059)) (node (node (lf 110512261243017) (lf 1008898686447255592) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 7822284270745919422504) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 7010591501604692099110) (lf 44535523123217) (lf 44535523123217)) (lf 1007675)) (node (node (lf 10035389090457605750796) (lf 1008911880586788928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642841255) (lf 7822284280641524072506) (lf 105015642841255) (lf 105015642841255)) (lf 9076798002143725928598) (lf 3178789)) (node (node (lf 10330573011789929414664) (lf 8265006115321614434320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516155) (lf 7674485120582419595272) (lf 516155) (lf 516155)) (lf 15101272225) (lf 3408215))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 7084369466302363254814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 882796797167697958) (lf 1663051) (lf 1663051)) (lf 15906480301)) (node (node (lf 1140957195) (lf 927848737165393964) (lf 1140957195) (lf 1140957195)) (node (lf 7449600049) (lf 7822239236948668891180) (lf 7449600049) (lf 7449600049)) (node (lf 123709085556937) (lf 8560226106682844512324) (lf 123709085556937) (lf 123709085556937)) (lf 25636487230)) (node (node (lf 936836693155217544) (lf 1135019269370642508) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543145) (lf 7600959383852160712768) (lf 4362543145) (lf 4362543145)) (lf 15101272217) (lf 3359031)) (node (node (lf 1269787) (lf 7084261376612771282968) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 7674728314962298044424) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990851) (lf 3162467))) (node (node (node (lf 13355786375) (lf 927848735823216664) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 9298059819944828796958) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 129753110380592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130857723298000)) (node (node (lf 918828891648401546) (lf 1008906383028650038) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284424723) (lf 7822320301741961707564) (lf 32439284424723) (lf 32439284424723)) (lf 1990867) (lf 3547567)) (node (node (lf 117108257235091) (lf 6862873421732043227152) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104749883086422042) (lf 9298113886230101524552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1728667) (lf 3522881)) (node (node (lf 1279072873453092876) (lf 7822194189957278826520) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1613893) (lf 1044923083876270092) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3178869))) (node (node (node (lf 40134926082057) (lf 954870333990141982) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 9297933724652820332584) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551622) (lf 8560036937906308562980) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16577781943)) (node (node (lf 113810124955787) (lf 1008913531397734458) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515685) (lf 7822284278442500816950) (lf 1515685) (lf 1515685)) (lf 729111) (lf 3424537)) (node (node (lf 10268893331) (lf 7084324422609508073488) (lf 10268893331) (lf 10268893331)) (node (lf 138551351525548) (lf 936825693877698572) (lf 138551351525548) (lf 138551351525548)) (lf 15101305037) (lf 3391821)) (node (node (lf 8191210140077751713934) (lf 7527136356769936703512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 8560226075896518934540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 878307490117713936) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 7527028273677414498334) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 936830091722620948) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1941613)) (node (node (lf 7379454317793767399558) (lf 1135014319756378152) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234469) (lf 8265042157312772997160) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395921) (lf 1062942977795948586) (lf 53331750395921) (lf 53331750395921)) (lf 16846250171)) (node (node (lf 88520417992845) (lf 1135014321366990912) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651925158) (lf 8265042167208377647162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 729173) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 7822338300747308433424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309023) (lf 828750301493657608) (lf 4228309023) (lf 4228309023)) (lf 106994141370981130044981282) (lf 3539287))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981128999074) (lf 7379535385880762466334) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7181295691) (lf 828755800662409258) (lf 7181295691) (lf 7181295691)) (lf 7449927759)) (node (node (lf 5167521805) (lf 1008913530458210348) (lf 5167521805) (lf 5167521805)) (node (lf 7449436175) (lf 7379535393577343860780) (lf 7449436175) (lf 7449436175)) (lf 123709085556881) (lf 16980385985)) (node (node (lf 10134659219) (lf 1135020366734786638) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 7600977398250670227520) (lf 12953526455) (lf 12953526455)) (lf 1007709) (lf 3309881)) (node (node (lf 483355) (lf 6346436649659320827928) (lf 483355) (lf 483355)) (node (lf 1441187619047669808) (lf 9002947931467330224136) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852597349) (lf 3342691))) (node (node (node (lf 13356032135) (lf 1134996726496591896) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 7822347315643144585246) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 882806692772347960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389566579)) (node (node (lf 17043571204107) (lf 1135007172595253302) (lf 17043571204107) (lf 17043571204107)) (node (lf 11289920815357025861650) (lf 9298077842039919706156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 102762974726248130400632900) (lf 3244301)) (node (node (lf 14295441557) (lf 9297843639466133225488) (lf 14295441557) (lf 14295441557)) (node (lf 16845889723) (lf 8265096220299510841420) (lf 16845889723) (lf 16845889723)) (lf 1810525) (lf 3260741)) (node (node (lf 1288063580369010710) (lf 7084369463003828371480) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 97926681079912863791333380) (lf 6272631652368769122316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944167) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 1134993975838007326) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578930204834) (lf 8264961092519480180776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322920480632667160590) (lf 828752495148138532) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 206715971502136)) (node (node (lf 927820697673220230) (lf 1135014320964337722) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1351829) (lf 9298059833138968330294) (lf 1351829) (lf 1351829)) (lf 1540279456575832086) (lf 3375389)) (node (node (lf 10671546515) (lf 6863008529720864587792) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 101165807853624) (lf 35738356244511) (lf 35738356244511)) (lf 16980353229) (lf 3539277)) (node (node (lf 106113677910161) (lf 9298023787849274884120) (lf 106113677910161) (lf 106113677910161)) (node (lf 6912811079) (lf 87970460073998) (lf 6912811079) (lf 6912811079)) (lf 7047028777) (lf 3359103))))) (node (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 8265060162915189489688) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512007) (lf 1071944681774759950) (lf 13490512007) (lf 13490512007)) (lf 15638012073)) (node (node (lf 92918464454789) (lf 878296496611885096) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 7600896320263237877800) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 8560118002699601379364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056315)) (node (node (lf 9346855575561) (lf 918841539252813888) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9298086854736732602422) (lf 1499191) (lf 1499191)) (lf 1777815) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 7084387473004291375120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 936849883133509688) (lf 4362592287) (lf 4362592287)) (lf 1843297) (lf 3375445))) (node (node (node (lf 1409392645) (lf 954852740864573456) (lf 1409392645) (lf 1409392645)) (node (lf 11611218085) (lf 6862963501421172195358) (lf 11611218085) (lf 11611218085)) (node (lf 114912455598217) (lf 936838893184614436) (lf 114912455598217) (lf 114912455598217)) (lf 13429720636300764741676)) (node (node (lf 9597722763) (lf 864785690750451747) (lf 9597722763) (lf 9597722763)) (node (lf 4228259883) (lf 8265069178910537269288) (lf 4228259883) (lf 4228259883)) (node (lf 114912858316945) (lf 936849882931986480) (lf 114912858316945) (lf 114912858316945)) (lf 1711436586065756252)) (node (node (lf 114909770817677) (lf 1135017068199903304) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 7822347331036307374138) (lf 1515577) (lf 1515577)) (lf 729161) (lf 3309873)) (node (node (lf 119307280490633) (lf 8265096187314162008080) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911309471) (lf 7674593206973476683784) (lf 105015911309471) (lf 105015911309471)) (lf 1925351) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 837753098071392280) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 7379562407478526738462) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772278987) (lf 1098971778305130538) (lf 15772278987) (lf 15772278987)) (lf 131407344877774)) (node (node (lf 112709673787531) (lf 878304194132918326) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 7379562415175108132908) (lf 4362477609) (lf 4362477609)) (lf 15101206673) (lf 3252619)) (node (node (lf 1677893651) (lf 1135023662652096579) (lf 1677893651) (lf 1677893651)) (node (lf 12953526425) (lf 8265069192104676802624) (lf 12953526425) (lf 12953526425)) (lf 614427) (lf 3522875)) (node (node (lf 12550627475) (lf 8264898033328603856920) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 7674512144379207122956) (lf 1597507) (lf 1597507)) (lf 7852564549) (lf 3178861))) (node (node (node (lf 40133852209159) (lf 878294296917508126) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104447385737) (lf 6862963506918730334248) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 1071964474192019524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852564565)) (node (node (lf 2080497671) (lf 878307492936286266) (lf 2080497671) (lf 2080497671)) (node (lf 133603213631667) (lf 7084387493895012302902) (lf 133603213631667) (lf 133603213631667)) (lf 134704470204565) (lf 3178773)) (node (node (lf 2080579607) (lf 8264852992934283558928) (lf 2080579607) (lf 2080579607)) (node (lf 1581243) (lf 9298167936022699835476) (lf 1581243) (lf 1581243)) (lf 6241820749) (lf 3375433)) (node (node (lf 105014166282391) (lf 7379535382582227583000) (lf 105014166282391) (lf 105014166282391)) (node (lf 112713432342661) (lf 765688905688498188) (lf 112713432342661) (lf 112713432342661)) (lf 16577798375) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 878285499884830736) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 8265096191712208519192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 9002947934765865107470) (lf 1646665) (lf 1646665)) (lf 7315742763)) (node (node (lf 92919001391241) (lf 918841537642201128) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964965) (lf 7379562412976084877352) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 828753594659766310) (lf 53331750412365) (lf 53331750412365)) (lf 8389615675)) (node (node (lf 44533509398537) (lf 954868679756505152) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437260579666835947542) (lf 7379562422871689527354) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 2023623) (lf 3473695)) (node (node (lf 31337759301641) (lf 7379562399781945344016) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638576148511) (lf 6789032397843495747592) (lf 34638576148511) (lf 34638576148511)) (lf 193520556802128) (lf 3490133))) (node (node (node (lf 4630683653) (lf 1134986279256350736) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 91270202916902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676909)) (node (node (lf 11476885643) (lf 900814494413422636) (lf 11476885643) (lf 11476885643)) (node (lf 3288653839) (lf 6863008545114027376684) (lf 3288653839) (lf 3288653839)) (node (lf 15101206735) (lf 7674728341350577111096) (lf 15101206735) (lf 15101206735)) (lf 25636585582)) (node (node (lf 936828446616682632) (lf 954875284275494988) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655849) (lf 9298113878533520130106) (lf 3825655849) (lf 3825655849)) (lf 14564368585) (lf 3277107)) (node (node (lf 7969822186296669536392) (lf 6346391613663047041048) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015844192414) (lf 7674647250169005228040) (lf 105015844192414) (lf 105015844192414)) (lf 1990891) (lf 3490145))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 8265006123018195828766) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 107762877497392) (lf 59928551710789) (lf 59928551710789)) (lf 1941737)) (node (node (lf 112711552868493) (lf 927848737836482614) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416572945) (lf 8265006130714777223212) (lf 35737416572945) (lf 35737416572945)) (lf 679955) (lf 3318163)) (node (node (lf 5704425477) (lf 6198790635077291409424) (lf 5704425477) (lf 5704425477)) (node (lf 1531963) (lf 9298167925027583557696) (lf 1531963) (lf 1531963)) (lf 1810643) (lf 3440961)) (node (node (lf 1279072873453092876) (lf 7084324427007554584600) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1614019) (lf 828750301762093068) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 900827138461597726) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 7600833269868454576168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 1099009161700474990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547861)) (node (node (lf 87420906365063) (lf 954865386523361338) (lf 87420906365063) (lf 87420906365063)) (node (lf 2007219) (lf 7379562420672666271798) (lf 2007219) (lf 2007219)) (lf 9002984002601856041108) (lf 3293463)) (node (node (lf 2080563207) (lf 7084306408210998558736) (lf 2080563207) (lf 2080563207)) (node (lf 1581229) (lf 950373879711924232) (lf 1581229) (lf 1581229)) (lf 761933) (lf 3539273)) (node (node (lf 8191210140627843104918) (lf 8264979098121896673304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1062926485121531916) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 878294295977984016) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 6715371534432717832222) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1071944682177413140) (lf 57729796874309) (lf 57729796874309)) (lf 16040943787)) (node (node (lf 6198790635083801870468) (lf 1008898681950724136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 8265006128515753967656) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412305) (lf 8560118003799113007142) (lf 53331750412305) (lf 53331750412305)) (lf 8255266875)) (node (node (lf 10035389090457605750792) (lf 1008911876090257472) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642742935) (lf 8265006138411358617658) (lf 105015642742935) (lf 105015642742935)) (lf 1777753) (lf 3195173)) (node (node (lf 10330573028832560988180) (lf 9298023783451228373008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341791) (lf 7674512142180183867400) (lf 4228341791) (lf 4228341791)) (lf 15101206689) (lf 3424599))) (node (node (node (lf 11074084997) (lf 878288798956634136) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707719) (lf 7822239229252087496734) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302231115) (lf 936839992696242214) (lf 5302231115) (lf 5302231115)) (lf 9298226494919463764140)) (node (node (lf 5167489035) (lf 1008900880973791267) (lf 5167489035) (lf 5167489035)) (node (lf 7449485327) (lf 8264961094718503436332) (lf 7449485327) (lf 7449485327)) (node (lf 14027432137) (lf 9002947964452679057476) (lf 14027432137) (lf 14027432137)) (lf 210014909087806)) (node (node (lf 1543675923) (lf 954876383787122766) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 7822320312737077985344) (lf 4362543129) (lf 4362543129)) (lf 14564270233) (lf 3408183)) (node (node (lf 253979) (lf 7822131139562495524888) (lf 253979) (lf 253979)) (node (lf 1441187619047669808) (lf 8560226073697495678984) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990819) (lf 3195235))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 7822338308443889827870) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344237589254090412032012) (lf 134151156957232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852679219)) (node (node (lf 918828891447050372) (lf 1008906378532118582) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 63225878470707) (lf 8265042159511796252716) (lf 63225878470707) (lf 63225878470707)) (lf 1728659) (lf 3178761)) (node (node (lf 14295408787) (lf 7084234350616960499728) (lf 14295408787) (lf 14295408787)) (node (lf 12819325107) (lf 9298167929425630068808) (lf 12819325107) (lf 12819325107)) (lf 1663131) (lf 3547567)) (node (node (lf 156136825323532) (lf 8264916047727113371672) (lf 156136825323532) (lf 156136825323532)) (node (lf 46734412161093) (lf 1062937482385784844) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3309941))) (node (node (node (lf 79790579942186610048679940) (lf 1008913529518686238) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959791659) (lf 6863008542915004121128) (lf 3959791659) (lf 3959791659)) (node (lf 12322785372643846045710) (lf 765702099828031524) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 135805928259766)) (node (node (lf 113810124955783) (lf 1135009369000722467) (lf 113810124955783) (lf 113810124955783)) (node (lf 1515669) (lf 8265006136212335362102) (lf 1515669) (lf 1515669)) (lf 680007) (lf 3473689)) (node (node (lf 10671562903) (lf 7822194185559232315408) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 765690007548936206) (lf 1564735) (lf 1564735)) (lf 16980386013) (lf 3440973)) (node (node (lf 88521357598865) (lf 7600923333064909127704) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670172895966150788) (lf 9002947933666353479692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 3473789)))) (node (node (node (node (lf 7158066364012550996100) (lf 900827137522073616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7822176178857304195102) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 7674674278363839266836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 68726792478797)) (node (node (lf 7379454317793767399556) (lf 837764092583575587) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234445) (lf 9298059825442386935848) (lf 11611234445) (lf 11611234445)) (node (lf 53331750363153) (lf 8560118005998136262698) (lf 53331750363153) (lf 53331750363153)) (lf 1135045111048913082)) (node (node (lf 114908697059469) (lf 918844288233209928) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 9298059835337991585850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5973385241) (lf 3227943)) (node (node (lf 84122774184073) (lf 8265060158517142978576) (lf 84122774184073) (lf 84122774184073)) (node (lf 516127) (lf 936836692550746120) (lf 516127) (lf 516127)) (lf 1892581) (lf 3359067))) (node (node (node (lf 13221601413) (lf 774702703288090648) (lf 13221601413) (lf 13221601413)) (node (lf 1035920284480454790) (lf 7527109338470707314718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99740291179273090748661770) (lf 855777398426681386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 909415)) (node (node (lf 42334217707533) (lf 1135001672419213347) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600015) (lf 7600896322462261133356) (lf 7449600015) (lf 7449600015)) (lf 14027432081) (lf 1843393)) (node (node (lf 10403094675) (lf 1135020368882270286) (lf 10403094675) (lf 10403094675)) (node (lf 12416639145) (lf 7822338327135587500096) (lf 12416639145) (lf 12416639145)) (lf 761883) (lf 3359035)) (node (node (lf 3959676955) (lf 6862945483724127797272) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 9003074032256896827400) (lf 175926222979120) (lf 175926222979120)) (lf 7047258181) (lf 3178857))) (node (node (node (lf 7305658333200028598407) (lf 1134990677303123992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 8265096195010743402526) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 936849888300892216) (lf 112713566560397) (lf 112713566560397)) (lf 7852679253)) (node (node (lf 2080514063) (lf 1135014320695902262) (lf 2080514063) (lf 2080514063)) (node (lf 12550856883) (lf 9298086849239174463532) (lf 12550856883) (lf 12550856883)) (lf 102762089264516544363790356) (lf 3375377)) (node (node (lf 14295408773) (lf 6715326490739862650896) (lf 14295408773) (lf 14295408773)) (node (lf 12550758555) (lf 9298113888429124780108) (lf 12550758555) (lf 12550758555)) (lf 6510321749) (lf 3293509)) (node (node (lf 1288063580369010702) (lf 7822239225953552613400) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926681115941660810297348) (lf 738667307924226060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274567) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 1135014319085289502) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053936882281627786) (lf 9297978760649094119464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113813078204559) (lf 855774093315014692) (lf 113813078204559) (lf 113813078204559)) (lf 206715971371064)) (node (node (lf 927828394321764490) (lf 900825489529700416) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2007205) (lf 7822338321638029361206) (lf 2007205) (lf 2007205)) (lf 1777875) (lf 3391773)) (node (node (lf 12282159251) (lf 7084369458605781860368) (lf 12282159251) (lf 12282159251)) (node (lf 4362592315) (lf 116011228725310) (lf 4362592315) (lf 4362592315)) (lf 1135030266232471756) (lf 3359055)) (node (node (lf 123705863954577) (lf 7822320290746845429784) (lf 123705863954577) (lf 123705863954577)) (node (lf 4899528711) (lf 828750301896310798) (lf 4899528711) (lf 4899528711)) (lf 13282128667113555558440) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f626aac68f0d4d354e3ff87a89aa316141d28d4f830607ba6a6c58d1a971ea46a4c7ff1a8f1ff43584d458ae234ba6a1c1c301d607b25cbc51f09962e5a6a0c3b91a7f1ebc3d887529a7b2e943c44d3b8f5234e63ff87fc9a6f0e143584d35873a1ac2699c3a70306331a697c38b16e12eee5dd87049a5b14942c64d298d62348e3fe87ff1a431d2c1dc4d15870a2dc2685c327077133ae3f987f099b70df40df81dc999b1e3c5ddc7b10ff21a9a5dcc0bd00e22e2a5dbc423176b1e245d9c7f30ed11e2e3f1878a975315ac265851909c233e465f4ba78fe22e963f98800972f13840cb8b958f121fcc3794b718d1217d45b7c7f10fe6200435847d989c21e2c3f1870103a11f5e353858d0ebf33ac3f8475982f606b2395c65b0d4d1c463d887108e4733b40e847178fe61bfa38ac7af0f621f9a369c3830d973304315c3b90c4b1c2430cc7ff0e9517d634486a68be7074438485c98ffe1bf22e2c177198d139e2c08d1488c7070c0f7435f8af20f8c27542e9866e14ac0cd42b38bea17cc28a42ad8076035a153c7e705031ec437c40318df61c52014c21d01520a7c140401584e22e94109822104460084018802d005217142e48bb5172e2e445dc8bbd08c6139a007c619055a0ba410f8271054e2ecc18a800f002a0acc1418b9517520af45dd85f106be08f2159c05701b209cc11d42a7975a0acc1538ba886af1c8c38b42b3855a2eb410f82b50566336a156c2e904e22eb410f835717660ab415a82b3174e2eec5ca85f11a620d7e325827281b317ac1af40d581aa001c06c46158c2a09f22eac57309d916a63d3875e86c7101c00f43138792136c1ef42e9975a18641748313043e16a412085f117760aac5d48363056a2eca2d4c057172a0aa45d4836305662eca174c619062616a45d6400f843e169c2d78241001e0ba200ac21f002916a610f85d5002b003400a82410b520ba22eac21f0c4a0904007805705d22e542d782a90ba918962d385f105062eec1558ba88c332eb410f8ba7055e342c15882ad172a2eec5d980ad1a45185e30586248bab0a0c5d4446f8c5616e2230c04309cd117e36987d884e30bfc5de85d504e2096c5d8825f08dd0ece0e481c7003d0d7e02b824084e309c4685429d8d86000a138cbad08be2ec413883b317660d643ac845f17622eb413883b317660d6414e85d50432097c230827c84e30a741af8bad043234b45d98271174e186400680a9015a2e440978b95021225d415b8bbb0c2e17c413e83a1048118661388ba70baa097c14e821904fe118630a86170ca909c622f85d5045e09c43258bad05622eea22fc5d504b62e9c5d68d290baa096c5d383591a5d0d7e1428bad05fa2e5c22f8021004e00bc5c88bb50d962ee41458ba904322dbc5b880a906be035a22fc28505fa2e5c5d686cb17720a5c1458b91175200f405480d705d62ebc17f8bbd05ea2ec4054821916de2dc423084db08bd118622680a904322dbc5b886c50dd2117e5da835f88c2117c66686190ab60d7c13d46cb85fe2ef417a86cb17611ba61e485c709b60f8236ec6e90fb61b7237dc7eb0e551b5636a86fa8d9f1b3c3eb47cf8c161774312859d0f8e1fac3da47599a5e2e9a365c6790c9e2eda1fbc3cf07ed017602e85148bab0bfc5de821905ea2ec42ea803d054234822eac2f517620bac5d782fd172e0bfc5de82191722009c6998d1b176a0f242e384db0d8a0f8422687cf08a62ee42ea8615045a18dc003836d05011b1609c8657042e1d643ae86c50d961cac37582db06620542699c29d0f9d34c602b823e8e471fb43914d2f975a086415882af19b72eec5ca80ad19b51f3e5d48bad1a160aa43e7805717291f3e5d48bad0432342c155823f0be22eea38fc6d30f9d1c763f5871c8d8f1b1c38f45ef8b3a1b4c3de448187a2016424085ef081934b65d68219056a0acc5dd8b950c2e02b414e827e9a5706141914d29855a2eca397c6cb0e5d349e1e780450bb20fca692c3cf008a17641fa4d2386c6336a376c1510d9f1b3c3764d21845a173c2374001842e093c1848000886715e423240018866000416d446f8cf22eda234c46f0aa211a268fc44508d534763e386269a37086402285d904591c663ed87189a33186c05882809a2f185c13f4d158ae614b42cc4d138ffe1c22080c55708cd03fe07f800d020134463418d0f877a1f843f1874e9a1b1f4c3b64d0b974e2eb41528ba89a13160429984c30b31341e2c084d10a5a1452682c581094611042424d038b06337a34ec69d0d3616e2665cccb03ea34060e1801e99ff101420382408867178411a442d8866140c21644e7879e139c2eb83f699fb14dc0d74cfb8a6e06c267cc7ab19ef1fcc3c44cf58ad6137c0e78cf38f161f8c3804cf18aca073c677c58b19db1bfc675c7f30f5533a621b845699cf181c2184ce5869205740d74ce38b06100c22084a1090933862c084a919bf100c2444cdd8882119266dc6170505336638487ff0de1335e0df869503be33563588cd38e221ec44034cd1837a0d42667c61b0ab53336666828106c2156a0d9c1b30a0e06a2666c35f015e0a02665c17d038207d2664c2c9194933060db8cc0998f07140f74cc5812a10ba661c52b066219fa660c383197932fe28c855f0b1932f60b881dc9977158424e84569973158424e85898a4a1622112c2130449) (ReplayFast.packedGroup 6 0x34bc0f781f308c60704685896b017a29b40858a751aaa196c3328a710a6235c2085ca690b0a027c0bd8d9114ce36043d587f30dfe15940de81d30f5e1ec43a98d61028a1ea43ff87fd1a5e07cc23181ef0382342c4b580bd14da155c059810b064e37ae1bf83b88217027c0bd810b035206b40278537013600e46f2c63108d9342e2c2809f02f636445338883110e03bc00f808506f6342c0d94d2f86ee1e2634a86b08217157404f810b1bca15cc2bb8a1514e229d40db851d0cca1f646ab8145137a05ec29a83410359042e534855d013e29cc6c087ab0f5e1eb43f987b10fc61bfc3a986f50f1225ac69789bd066e37c417483bf0772042c1bb81d31a9e06dc50a4d2f8f1229cc5348d810f561fcc37f855d013e05ec6f58a15036e34bc4b5855d0afa29b46b4c0bd03a51e265398a691b021eb43f186f50f5e1ec43a987ab0fe61bfc3d487ff0e12157404f8789137a0cdc6f882e900c20ee41bb8d4f142a06dc6b481da9a9f154c2a68d4e9be3058c0b38deb14291e265398a691b021eac3f986ff0aba027c0bd8deb142a06dc3c48d2f94ea07440a28df1035a14c453886651a5d37c65348a731b02027c0bd8deb142a37be3d787b10ea60c9c1c383b88f13360404f817b1bd628540db87ad0fc61dac3d587f30f12148c2ae88870afa15ec5368a71099637bc0a28341035a06cc29b8061010a29ac1f8849907ae3174211867909b937be3918d809bdb024467d4deb8a9a027c6c88a671b2b06f46ca4de999ee1f7a6f3c08500fa007a6f2c09f030616142a9855d0ae615dc0f78a7114ea0ddc6f1c66516e1378629187d78ac61f5a39bc30f06a21cdc6efc7f30e811cd63ff87349bbb34e43ee4ddb87f61e4e3ff879309f934fe69f83bc9a6b152469a4dd58fc61eb42c647558eae1d52532c8050f071f4c3c142af8c6212fc235409f94ca027c1578ddb142a06dc6ea4b97829a19945cb4ddb83fa08040fc896b14e626f429185650b1a05ac19887ab0f5e1eb46c687f30f621f8c0a2814d0dfe1dd43f386f514e219fc0cd84d10cb601c4535852f06be13bc53683d5017a32ec369c54703a50d36038819a855f027c532834d055e1654539434d94ca29a4195834d0da628521a6ca6514d20cac04f834d14e607ec4de816b0d7229d42ea87e30e9e375a2eac52b0fc21bd433f81970cb619942ea84d114e1375e1c083b8813f299404f8dd71429374e0db8dd29bb305340cb4dd7836e363c5348dd59baa29cc35e8a751b470e746d14dd5836e148c6e9c5651ba316346e7c7a90ffe1c246e6c3991979372e1a381b29b8311042414d8f86561b4a6c0c5231aeb15942c6409f94ca027c28b8d7514e614cc29a852d14d626f4538816b0662132c2b5814d032e1bcc3f9878909be29944de816b0662065c37c87b10fce1bc43ff879309fa10443414d7594ca145c2838565069a367c5338c318d2a0e446a64bff9a7616321a6ca65055f372453441eb86f20ee204fca6503d60abc53986bd013e29d44b58689069a0da63ff87fd1b1d0d3635e8a750ae21bf43f7834d14ce06f40e981d10d4e02f40a2865b0cca35d21a6c6f10fba16146cf83a30b8a058c28689bd0a560cc466181970cb61752157c5230aca16343d487ff0ffa0e6c35886890d2a29d41b48a6683d72994534832b070a36045338dc914e607ac6e0896b05920ef43a587ff0ffa34dc34486b914e907ae5328a690656220c0bb8181069a316c0f5823b17fe30c41578c4a9b930cac1c28dc78a4635062b28d40861b16f42ce87bd0e921ccc158813b861a0c4409d82dc813f1af453a85710d12027c53383910d621ff43ff87ef0d4e19945388dc5898e139a04fc5850d7a29d434481c51b3e0e8c0bb81f1137a036c0798a6f0736190435887fd100a1ffc3e987dd0f06330c04f86650ae629c26e1c15d09d937062c281c503da036c0798a6f0c821ad43fe88050ffe1f4c3f78783013e15742b9857714e229d46dfc6650be9027e2cc8d090916027c5354dbd872e351a6ddc4d50ab536e625984889b6f1a2469a45d5828a05342ea8a709b6b0e7c6a34db389f606526d8c071032936be1eb8c649b5b06dc34483970b9307442e48d469b5717243fe4d9f8b0a367a6d4c585074a369c02781f29b4f16141d28d5108c636960e0801e9b471a246c2cd8519793686290849f0b15367e1d18cc69b3b1ffc3fe8d369b3715946964d958d2a36526acc74b0ea61ffc3d887090f5e35640ee4d9989a217526cac37f1b29365e69681670f660774389c7570e2536563d487af0ffe1ec439f87fd0ea60d4c35982ab0775364e2ba84bd0b3136461d38cc69b1f0e6c35847398fc61ce26c6c5650a4a34b46c5c1971b131eb46c3c7e30de936166698d348c5718ac0ee4d838d12348a6c0c6951a4535fe27e86f10ffe1e4a6bec3891ac535d66ba8a6c9af71d2c3a987ff0f621c243d781dd1af314fc2c64d23870a348c69b46198c321ff26b1c5651ac5354e6a987089aef35740ee4d759ae229c26b9c0f3090935c6268857909d935be26884ec89d30f8c2744d6d8ea61c440ef4d6b8166074a6b4c0db03a602cc0954d6789a213a26b2c7b10f5d358e2928d419a8216326b0c1bd03a1357e38b86f28be706dc0b385f303b9357666c8196813f0fec23d409d813a001404f4d5b85920eea6acc4f50b19355e0a687d98996)) (q (ReplayFast.packedGroup 6 0x165c1cf84cb0d121ac46a388010ffe1fcc3c387ef0f421374351854b07aa113c30e843508ca2b223ecc51d036e06b40a287d89c5b07ec3844cdf9c8a2b442c086890ae239dc56685731cf613d42938ac7098238b42cc897503f628a40db8cdf0fe61bfc3f8872b1c61337e385880103b61abc06d80e10c72337a73dc57309a2391456886890ae20574276865b1ce539e62c081fb0b8939de34485711ceb14743328e738cfe1f7c3f987f10d4d39c63ef867a9cdf3914736c5870d8122161a0815d110937be32d8665159a05746f74e6b82ce0772734c56b029a3582733c37b077539960a28d6e9cc705140d64e618c320eda72fc5fd0d0539763a583ba8ed71f8c3b546f58dea1f8c72cc74f07711c1e3ab87069c8b39141b68e589cb705dc0fb80910355396604f83350d721ebc5618cdb8d2a336a72bc6831a921f723edc5fd1ca91cb63ed872c9cab1c543414e539b0e064a3fec7ff0ffa2e9634a83910d611d066fb8ba50e8139462b28e4c9c9f06f41cb8d4d9a9a13d42aa4e1f9c3e25d25e9c0bd17a539362918695072e35326b9c585080612b46b94e4b865e1a0a724c5fd00e60f5c2114a738a6229ca723c19d0ecd39161b68abb0d7237d45674e438916161445488ad0932124c5648acb0c6203cc22081ed090a11ac0e081c308163906066801e89bf132c26f4dd59baa1f8271fc0bd159137d634a8df49c1b38341df4e3d858e027a71dc073023138e63a787e30fc21a0a71bc7170e9938d631c8d029c670fec21046df833a1b7a718c53509a213b40a284e91c5a2b244ba8e2f8ade37c2716c2051a1138ae2be857b15920f5c5664e298e621b3600187a70d99389e2b281b71b2d29ce3368a729a2f087468b4e25816604ba711c06f0335337e66f8aca9c4325d432886311c3f2b2406a80bd093a2f4a70ec7ab0fe61bfc0e94e1b8a46163270cc537012204d409980a701ae00fc01d842b0f1f14440d5477f8f621e3a372c7570dc906763ff877e8327067427a81929c2f0e6c5334e158e6a1d2a709c5490a7a0742708c4b708d138360cb8dff9b0e1d3a274c4d109d1376605e849102290d7e268835e9b8700fc06843b587020ed269fc51f1bb129ce268857b1b8529c60bb858503ee07b40d881ad01d6054c6f347af866a36043d787b10ea61ef616383be863b0cd418e413b8b3a04ec3de87490e65299e1188310942b34fc6c049bd866a1d2c18ec2c70779027e04f8a73063a081c10089bd142a059c0db8a7114cd29d63478e0494e30d9c18e4a6982ce18aa2eac14d03a10c767068a1514d229cc04f8dff14ea164c53981b7063a17546a289bd0cb619945388e0f89a2370a706ca691bfe29d4539809f03f626f4705c3371c131a241c48d28863719fc18d87f09c0f0b2406f8d6d9ada0eea533ca670d2a38161cb855492d714ac4b54e038a5615c4265814d0cca1384700cde90cfd37fe35c8a73813e0f145394df58a4615942c687a90ffe1ff46fa4d33899605346994dfd8cd619bc2dc4dfb82be055c00f4df98b0a060c0e281f49bef1a546fac3950d6137ce288850f063d37c605e81ce9b7b11042ad4a7394e629a42918df11b7937be6f783049be329cc5348d810f521ffc3fe83890d621a541b68a669bdf346c2774a6f8d2a0dfc5374dbd94ea33561c48a6c94df1ac43fe87ff0f523602536c5630d123532535c5490d6125ae0cb82a70cfd0c76296853514e2355c4de431b8fe61f7a085c31b0a260c7204fc10b0d7e027a443c7050f621fe22aaccd503b9027e53985230aca16343d487ff1bde299c04f8555142922160bd88838a6206b22aac6951b79027e0de810b0a4615942c687ab0fe61fc437f87a90ffe1e7c3bf809f1106221c2c28183074a35440f98d4f0aaa036c4428a750d1e1aa435381d103a6196c332814514e20cf427684f10a0a14bc1918a6b00ae369c1f78a6d017a1264228896b0a9603cc27b847714dd37be1b3810a9b23132c699c66509c134be268866d09d9221635d810a8e131614699410b94d2042c38489bd110a29d46978a150bab06dc6ab8a710a5a059c19b838b0d121ac42ea87e31005355e2b8852b0cca355a697ca69110a29d438489bd066e042c2c0809f03063644533868f19b70dfc694488183ba189631283bc8e13042c04f817b0a6a220450a81b70e12221635c810a9103042c2c08535013e05ec6c88a67037a1ae4384ca750ae20d040d6814502ba29c428e86650fb106a630c83ba821729a45398d810f521ebc3ff87b10e121d4c08589bd066e06a450a86c3836e059c1c381dc8353027c2c281831b2237ac533410b94e629a46c087af0f621d4c3d587f30dfe1ea43ff87090aca042c50a81b70d8606a44b581d306da299c1be86db83be04241dd46c394e6042c50a81b7013e05ec6c087ab0fe61fc437f856514ea07440a286c3035a14c46df8a708d8729a4539810b1bde28520d4c105036e027c0bd8a691b021eb43f1876b0f561fcc37f87a90ffe1c242b285231102221469781d103a602cc0138def035206b403080910a6229ac538814906da299c1be8cdb03be13ec0b780db0142000c09886c309161fac20e86db07ae030a6f7cdef1b0134be6c087ab0fe61bfc2b28d0b828a0742085c09f02f629a46c087af0f621d4c3d587f30fe21bfc3d487ff0ffa15942c28d9114ce06f46b081d3028a) (ReplayFast.packedGroup 6 0x117e3c98b7b099a2e145c485c708bd2e1e56383271ace0f545bd8ccb1a4e3394301827296f71e4c20d867917111f8629786070fc101b64e7818f032213b43d480610a5604141218b7b1c0a30742788ac705a201b439287930e32332c1108d27183503ae2768e8305e22b342bd84d1139e2b3c2c487a9033a0834030852b115222b45c384fb031605ac5588ca7157606f467880b3067e04bc60f80ef01d5329e2c281c50d3237e42ad80db01e610d423b8aca970f13b474182f1159a273c56785890f5a361c3cb87a90aca0184350852b020a090c0cb81451c0a2b1c3948ab1067e2e1c3418c85882a1e4a394c52b19861a0c2de84150f2613345c2845f8cd20b4422f872881d703ac6fd42f1939e2b3c2c487ad1b0e1eac67b87a90aca0184295810509da132c0a684df09c20f54012865f05e2063c3c984130e5b2b1c303842c85e3273c0a684ed048634fc0b5816515620cfc60f8ca705a21c9438c872d0442085c64282f119593a9e3cb852b0d053a0e4e78ad11d061b02749c5711aa939f6295814d1a662e540ca4d2b846e34aa72dc1b70ae21c8a724c1b71c4b059c3448e7c9c0b1eac3ba87a9033a14bc3038ea306be10c42168acb15920fe41ea843708ee115c06d8e248fe713142598ac70fe62b2a6ebc9cf1b7314ac6c387ad0b2136b623a8aca9b5310dc23a4da7882a1a0a2c4c5650b1133d616f810a99cb359c6b7815f07e5335e2fb841a99970fe41fd8acb01e630c622084848fff08ac11483f68fe70fec0748ea68fe3100c21447ed806a00e427547eb8cb6051427747e3957637e455847e1886210b475183f907c62b2c5648437091e190423a47d382fe007a3e8c5311d251f262b187f08f8b060c6d347bb830636a23dcc5711b591ede2c28cca8f6b132c67a46f9837e1be23d8c51b1c911e9e1958dd68f4b148c6184757872e335a30bc5831b7118562b885f489c716ec30b421d843a185216dc53119c9085e10b82da85bb085c16e42d9842e0b621eec3c907b90f7e1e483de87c30f241f042238996138a109c2130445138626584e089bb132c26e4221842608823a3c7570e8d1e663d887988ec71ec43b147058f621c123cdc7ed0f351d6e3f6875a8f471fb43e447798fa61de2390c7d30e411b8e3e986e28ecb1f8c3b247978fc61f823cac7f30f291dd63f987748e931ffc3cb473f8ffe1cfa368c7490da11e863a487c48ec31d243b0443f8f4e10fa200c7a7080105ce3d381728db31e9c36c46eb8fa21baa3cfc7eb0f3d0a763f5829c8b3b1ee42ce479f8f6a16723cec7bb0b391e6e3db859c8a971e942a547998f46152a3cbc79f0a951e563d0854a89fb1e6427e47718f3a13f23b2c79709f91d8e3cd84fc8ddf1e5427e443f8ee210fa200c76308011b463b2840082e71bbc0b940038da2000a364c6c90005364e34a81bf1c0908d62f08215842a08d2274c52f0af213a2698c17703dd33fe2c08d92975f14dc72d44638b0a118a2e2c5850b891ba601786e881b3086c06c4659843634c226bc21b19fd0fd61e783f489ab135432c414389ae050a116c2190459090610d824084f7087413d45998b02166211fc21b047d08f610d823c8477086c11d44f189a213c2275c4d109d513be26884ee88970f4c22543f1879e0fc21f9c3cf07e512162c18484881b0f442064283843a0a0a13ec21d04f909fe10e827e890f160c24344838b06120a244c5830911003e0078bae83e716140f941ed8b0a07b2663c585198d07be2c281ee83e316140f844b58a6612d26fcc3a71bf1346610e8d189c93126c72441f58b0a07d2708c61d07aa02cc2298e1115913a9e0ed8ea58a8e11da751c403095a10c2750c525033636242c44e9f9bba19fa53ac48b096e12ac53a8ac89d3b05ac1884e9b8b06100c28a4e99873629b274bcd4314513a566ef870a9d2706b40d881551bcd350e2c28d429d230f542154e8f8c3a11a225ac5810aea12d42cc4e8d8ae23582745c1b71b453a263fc877b8f621dea743c77f0ff12ece1fd8ce9083a2ecc3ba4dc18a36108421183f907f60f5c3578acb159218e42528dc08edb01d43b64e858a5619946998de90d0139ee0758e7381de007a699c52b0ae234ca737ca291bdf06dc6e64a7599d22b2a3f8c5231ce51f6e197867e8fb31a3c6f044ed9c8a2b4404f87d9139e0ce42958e03159a13b4296852f159e2b1c3ed8d9a89db1f642768e308df3059c53a44ed9c8a2b444e7809f0672380c566857309a214ac2b88e6f12ea01bc3b68ac70df219fc32d84ed09d205145648193017a1bcc37fc7f30dfe075a37cc4d10d1215c43ef87e70fe61ec43f886f9032605146f7476d89a214ac19c85fd1cf61a0c27d87e50fce1f4c3d8876d0df2107c0c983d5028a13aa737c09f1c8a2b4419c8e03159a39bc741c68903fe28a4740c1b71cff059c73ec39f0aa939ee295833900ea17f40cd82a70d0539be27384c70976130432989751592035456380bd0bfa2f52718ce450d811f667228ad10ae2027c3ec85170a6a14c429b8acf159a2b1c33285fd1baa19ea3ecce451cde2b3c3ec83749bdf1cac2764db583f606b266fc575094611923ecce4515a21a242b8809f19be0c9c1978ab105be38b451487d909a237bc35387ef0ffe36d23ecc09f19be0cbc5588e2d145206dc0bd83271c8a2b442b88acd0a3a19943ec85931a8f))) (q (q (ReplayFast.packedGroup 6 0x2994359406d89be33dc016c7ab0b15003e01684c7001e273c56785250b121ea43d68d391b0e01b40c5819500c205020c5c16b02ce2ac411a8a28828301b44e78acf0b121eb46c387ab0e2e1ea46898525001e065c1988ab10aca05045148709002905060db8cf103b602cc06d812a8243273c29287ad1b0e065c1988ab10f561c5c7468abb0e12396c514406d805a003c27689cf115222b4036806100fe021c049812102822b3c29285890f5a1dac5638d870f52066c3938ad109662b2c1fd84210cf21e4c2a18de080db003c27689cf00da06340c5816b099a2e72036c9cf028e052c567802d001e01b42308263145209845ce833106ea1c245584261939e00b40a5814700da12fc13044618b121eb43b5872703221392036cacf0aca273c01685890f5a361c3cb87ab0eea1ea429284ed064e0cfc0cd8ab109ca01b4568435782fa007a131c9cf159e00b42c487a9033a344c3f94261805a003c27689cf032213143298ac718c209cc20c8d2718b9088634486b08283058c0b38a291a8636940f640eb83da07141d4402d801e08842738acd04c600b4193810509da273c60a8331156203ac5cf808701260584563817f02820984190850519fe1f8a130c24304c209746288c69184e17ec1ab821281d713b4007822109ce2b341318c1500c203ac2bb857515a22b243328c6b08c231941eb872c81d7273c016818f001e08842738acd04c60cc4558856b0a3e132c6848ac701d628a43848abb1bee20044018cf705a31d9420984de844308844e78acf0a4a00b40078331156216243d487ad1a2634e46c382351452059c5c28061032908d63848df7157508864e78acf0a4a00b400784ed032206345cf8093158e0cc42c4814b0f520884392810504860b4462842219706090c38c86c70442309c133825d18d230dc11a83ff0f252e261708142970f175c1f94b85836e33c40ed80b301b604b25bdcde909b909a62208482805b09a4007802d09ce317c60a86b9159a2b4433282fb18d51f8e56483f11b5d1f8633285690e5338042704269801e00b42738acd04c705344e742258d2a0e3c2aa402d959e00b439489cf1b72064a016c729001e13b4082824318be2e7c1348263012631a46138c51158e17ec016822506af0d5c1684729801e2b3c39487e1145201844e785250b121ea43d6819d1b0e065c09a813309f602cc06d80f319e23a9456547e1939e14940b38dd7032d1ca63f08acd00c2273c5678525001e04142768243028a062c62f87e314522dec350857b0b121f343d487ad0a5e1e5c19f8ac70e522ac25bdcb83159e2b442b1858b0f5238140998ac701e6376c56547e3801e273c0c58061159e16240db87a91a2604cc06d81da8fc32b3c00789cf029a157c4e7852509da317c2c587ad1b0e065c0b584cd867e2ac2093c55f0cca162c67c84e0824705f40a1400f801e165c4e7812706622ac4266800f0252048c2958acf041a15942c48df90f561eb455d871719ee1dac6c381bd06ea1c9c0ca81cf09f61f84566866d098a2b1c210841d097e19e4564865108a62efa3f0c4fb0aca138433c8421098a2b1a393c52b028a0534566857b0cda1f34278852f07aa2b1c20e83fb09662b2a093c4cd001e049c0948123020a131c2768243139e22ac4538acf0aca162475087ad02d605940b48d871562064c0a5833f17562e3c5c980a10d9a1c9c16844cd801e165c4e784cd06622ac40c8800f02462b3c10685650b1237e43d58abb0e2e3582266c00f0b2e13323e6c1451a5d13360078123139e2b3c10685650b121ea426684e509f205ac5588df9157606f425984bf15962b2421b86950e91139635085890f5a361c3b587ab0eea1ea40ce85650a5622ac4538d3f032e2b340a2814b028e15ec33684c5096612fc2788ac715962b241ea806707f633a421b80b70836115423a86cd0f9a138a266c9cf159e16243d58717041a003c0918ad1099a062c0b58e8d0fc513364e78ad1159e16243d68d870f2e1eac3ba87a90aca083400781230a56065c0a5814700da0bc65588df906e901b60ce852b1156229c66186830cc619742628ac700ce105420c85f90f2612cc25f854115962b2422b845508ea02dc30580318d9a1e72007c9cf0a563a0c036800f03fe15dc51481b702ce0e7c735870d1b0e06540a2814d159a14b4697400f80da3a0c4e7852b09da2b3c10685650b121ea43d587ad033a1c5c67b876b1b0e0bc41988ab1099a065427d8165001e2b34268857b194e00566b08aba801f090c270865f0cf210845638093001e00540188216899b273c56782f106622ac419385890f5a1dac106806d1d0614ac27688a9115a05140a68acd0af619b46b784f10a0614bc1ea8ac7083a108c1fd8ccb0cf22b2c6938bbd01e61214182807f010e112422fc2e1003d0bc64e785890f5a361c3b5856500da3a0c29584ed1d42064c27d816b028a05345588acd067e19b42bd84f117620f54049841d158d01b674186b900d903ae4e78167036e018429584cb0ad605340758ac7073e39ac385871319ee137c209877081d7132c4e781670a5614cc1cf8e6b0e161c3467b876509be0fe4748406d80c23a0c35089cf0a5604142768243159e08342b285890f521eb40ce876b05e22b342bd80eb031e19b403687e1158e2e1c28184e508be105420983fb196a2b2c32580f30911) (ReplayFast.packedGroup 6 0x332a5dbc3d70ace2edc26f4dfd81c21d5a6edc3971cd5375e0b58763100e1aba272c48b001e25d42b1849f093a125c5638ac91596100c22084e50905370e3848aba9b7311d453286ae9b671fb41394da582ce2aec69ac709145134be1bb81ee9a2f0ddc3584ccd8ed61072665c4230842136c6d94c6b8a52196c27883d5084631ac20e4ca780c210ba5fac0db03e92f1e071811280b301642cb8ca6977b0f545cfc66d1acd1e8e06f81da8efb1de43814225837e08923b9c04f01311dbe3c1870e80b3329c35c80588c0b029c6e144738ade1c5c3ba81cf0a8e115a212c60507ed10162328469088a00ec0684369833a34e41b443e98ce60b8c26a436988ea0bc62a286ae831b344c69c8d351b990166653859315a2329c007820b00b22b2406a868912ea02f44e7818d158e01c424d840717222b342ca87ed0132013c178852b199630dc656418d9592003c4ba858109da22a445685330c0e0bcc56684d1080a2ac40c1818d09222b2c2018e9b085219cc33a83e90dee16e20c6c5711592003c4ba80bd139e14ac2768607080a2ac419f836903061a245c88b7517ea2fc433c8bf70cde19ac212818d06022f1a212c4d109da181c0078975139e10942758429028a0fe46bf8194884b22a445683d5084a145433a85b908e62b2c37bc4470c86120a239cce90ee61df469c87930dca1abc239811286d3003c4ba89cf00c210c41b48403031e2b2c2488bf0880b273c295800f12ea02f42b8816b06d201846568bbf0cb61bcc6b78717028a075a1b4c431085a0fe420183d5159612445ba8ce90ef213f2179c4ed0c0e273c34485710cca34cc3c3878b1a721fd435786a30c722e7a02cc5750b02273c2028407159a14b44e78ac7001e25d40388407159a1a2427682f3092a2b2c220836915620cfc37b805907de057c275405988821a242b888a9115a01644008ceb1d261a8c55d861d1bf211ac22fc0f501a1016635786b10c720ddc241848700b237cc07a845e8def1a24295865b1ade359c0a283d50ede06540c984fb0cf2107c3b386f70ed11dbe34486f10de61bde69c87170d5e1ac4746863906ee2aec24182df1be50da62958369177d0bce4e78ac7001e25d40388407159a1a2429584ed115222b43b786f7195a058c27d8ab10f4610741ea84eb1ace0bcc1bb83a70d622aec5b6c80119d63a4a179c33f05e60c7c0858675046e345a3d1c6890ae21d9c3b48d0d1a7233ac3f28bbc8def273c295800f12ea2b1c0388407159a1dbc6568ab10dee13ac1808d668def060c2688689139e003c4ba8ac700e222a445683d507da0fbc37b8195028a35bc33587a307f20fec28a8acb0cea110424186430b711e8e4e7800f12ea2b1c038841d0ece1da43c98ceb16da3a4c04c8abb009e37e23b7c689139e003c4ba80710a56196c6b78d67028a0f5437b8bbf03260654558867909f610843b387690ede34e438b86e50d5e1ac47468abb1bf2036c15a81168def1bc437b8d391a1a1abc20e863907f20fec1348aca880f1a242b88665199a34ca202c9cf0aea11342768243115222b420785330c0e1e8c566835f09d20f8c2148407080a345e337866b1bf616e4222862908c91e8e344852b0ae21994699878719ee1e2c69c87df0fea1abc33d86a30bba182c2dd85ff0c4e1e8c3e04cf98bee1952672c6890d5d33662658431085a0fe41ea86ef19ee1372153cbbf054e309a665c52902d606541b4c3690de12ed636a880897132ed426e417f82fe2e2265ac0ad1a2d32b65df82a71985329e007821098d713ec33c819a98bf136c33d4c518c821ad261bc65b1cc9309e1988682983f100c2424c1d87ae1c9a60dc44508cd2efe0b5833103352e3e1fd847684e309c4139479b8f361f02392c03907e11b1e221855a801f1b1c35c8bbf1592003c276848b0e4a273c36384e7159a2b4460a8ac7091a2b2c69987871a262e3c099813100c2021c73e80d702c6059c74b4c158126181c09a8133085a00fc3e9c0a701ad06160c287d2977f1b1c007848b139e1c942738cff159a145c35c8ad10ad2199469986890f0e33dc3c58d390fbe1fd45dec6af0cf61a8c31c85f7173f187432a47f38e220782392c6c703fe28a439287e38d722b42392c1b71c4a273a363c00f091613b456786c7159212642478ac71596024c3038ea3085a14bc3928135026600fc07883f70b3e17641378273067e0902392c00f159e1b1c5648499158e122c27680930c0e10b42478acb041a35cc0798449025e00fc06b46c7959e003c24589cf0fc62b1c2498acb08821fcc39280610d8e2b44318857d08d6046c24285111c8628a45c9c39f1c4d1b1e2b284410a4a22a445686c70b1a05140a687a9159a344c5c78485090e140c20486431bfa35c25c7c0db01e628a45c2c167036e076a392c5650a4a04cc06d80f31452059c39247f3801e2b3c3f18ac709262b2c22089cf0a4a122c106856501e6121424385110c7216343d48d390d6a0ddc1ca81f5038a2aea3f1c4ed159e003c24589cf0126181c21683d507c62b342af8525197e1eac67b872d829a137a393c55f0cca32fc67c84dc8e4b16340db87a91a26076a363c5630a4a1b1c06d80f31452059c0db819519b2076a363c48709cb18e4344858d099b1ea469c86ae88c3137c131ccf70f561632130ca6508e908d63bc878c831708bc137414188f6)) (q (ReplayFast.packedGroup 6 0x18403b8975178e02cc0b9846c82432b3c56685190abe162c3d6876b0f2e1ea469c8d1307b218c4350806503462b1c00788ab114e199c32f836d157611740d98061024206b428086950d5e37043e7867918c5117600783490682027c55884398bfa392a03bc7cd001d01960d18ac7159e2b3428c8cbf0f521eac3d687b3033a1c5c372807712ea127c1ec8065002a1e5c1ea8e2b07ae2b24318868b15960fec0b9846d01662f1c20c867a82e710d4035c0e308ed0056567855f09b60db400a4065959a2b3c28c855f03462b1c65f87ab19ee1eb43b5807712ea127c1ec87751156229c26f84dd0cce197c0b98423083601ac03283f907f60ff4565845d1592052405e8cbb087610e4018445d8c6215f425284410d16083c242846b007e117a0b9cacd159e14642af81a3158e32fc3d58cf700ee25d424f83d909ba197c33386a10eea003c45588a70bfa19e404f834902e62b2406a80bd08ba2fc43e7864d17e505ce5668acf0a32157c0d18ac7197e1ea43d58cf70f5a1dac03b8975093e0f6426e800f0bfa027c1a486790cbe199c26f84cb0c6215f4107836d157605cc20e83f907f62b2c25284410d162ec4242846b0072117a0b9c1bd03b217e469c800f031222ac4538065082a1e4c09b87a50d2a1d240b986af0c221e72345c4a519b90f6656781a3158e2b3465f87ad0f2e1eac675855f0a3222ac4538ad10cca307439383d90cf617e4345446188c21eda345cde10d5a1a2c34689cf8f3e34721ffc5fd0cf509c6193867e80ef2b34563800f03ee28a4276808f139e2b441a486ff00ee122c249849915962b2422086310afa11ac08e848480ef2b3465f87ab19ee2b442768243036e04143d6876b0f52344c563855f0a32003c0c488ab114e09c45d18ac907ae137c211841b029e052427d83ff03b601dc36b80e505392e8e0db8cbf0f5a1dac3cb87a91a26146431884bf1746106c1ea84690166317c6784ba389f60fec0ed8acb14eb036c6184271801e0d24568808f0f5633dc3d4819d158e2b342fb8273045208ac1fa827115920f5c26e8679195e12cc3268acb0c8232c2138c5f7001e023c31884bf0afa119432a8271086a110431c84151b59273e007808f197e1eb43cb85190692199460e8727159212fc33d87e3882e17dc20c82708f9b023c27647a39aa6162a26ac08f03650b9e17384d48dff140c28881ae88c30ddc11041a3959e2b342af8519001e13b430381a30dfe05142308ac90f46122c262858b12ea03543d580bd17aa33dc270867906922f3a3d1cc151c3d1bfe0078095069206ca0d1c4ed0c0e003c04a8acf159a157c28c875b0f4605140d1846115921f344ba80bd093a162c37f87aa8f9b181c262842d04e6010c3e0c5d907ed1186303800f012a157c28c84b7085a0f5423047a3801e02542728cfc8eb714dc28881770862131410744e58692003a239c513036110160bb81b087cf13ec23b42f382f605dc7378ab08243003c0bd8177156228a402cc38f037e32f2007c1210fc604844e7800f12ea0164276857105e62b34273852d0ae6122c26084bb095e2b1c56480d51596194c0388529017a2ecc5c583d50fda359c275809905f60c0c1efc05304d90bce4e7800f12ea01640a682f3158e01c46998e7d0f2205ac0b38707156228a47468dc285e7048426082f2824f1c5c0e74121801e25d45678127159a048424f8e050a5e2b1a090c127159a04842bd8acf139e1494007897500b213b42c487a90f5a34e43b58d8707ce10145638071177e06540c98ab109f6059c193841d084228a41ea86790e1219b45d18abb1832359c01a86950a0a0f7c04c440587ce273c0078975159e16243d58127159a04842bd852f080a2b245de8472880b14bc2bd8631096e0d7c1f1840487cf273c0078975159e16243d68d870ed61ea469c8d13024e2b34090857b0a4a016427681450f9a1414297866d158e13c40388bbf18d62ac45d1833f07ce00e455d80990d2a0f7e68b8d2a8243273c5678525001e25d402c8ad109ca16243d587ad0e2e361c1ef8ac700e22efc558875b1d1a3694090475b939e2b445678525001e25d427285890f5a361c1ef8ac700e22efc558876b0f561c5c3d48d13024e2b342b2814507ce2aec3ec81bd18d6074c2bc8e3e87cf273c007897500b21c243d143df959e2b444e7800f12ea149427285890f661b943d58775024e159402c84ed0486103c30383e71592387c06a80bd095629d45ea8acb0b7e19345ec85dd0bfe1f043ad83df01c601a40894473817a11ca1f3c9cf159e16243d687970f5633ac0938acd00b214bc274865b06be3a4c0a28abb0242330c0b38d351561049e5678059001e25d40938c690916127c24b8e1f158e2b2c318857d19c611042358465014e0f9c0684c69939e053426585650a4a003c4ba85890f561eb467b876b1b0e138426f8e43156231a456380711996064a634c9cf07aa003c2c487ad1b0e016427686071c4a064c33c8c691c4212dc63680d51c222f52712c4ed0c0e273c00789750b121eac2b2805900c238942168a29095612dc3848acb15922aec21b81bd0d2a1e523d1ca2902ce06dc3d14e4382d60cc469f4e258b121ea4689852502ce06dc0ed810719e1049e4e7814d159e149456884e5024d3816007897509da122c24f849d092e2b1c5648acb0c0e0f8c3f84ccb8cf2) (ReplayFast.packedGroup 6 0x3a62033c4990ac6149475081970046105403384190f261504267845708aa187c05b879c9c4705ac60a4e21812604ca6e7c1b71b9e32fa016c3d70abe33a43ba802c9c3f1a546a54e118a0e1444217471599861c546cd40f1881603c42424c79852a31e20c5c3110bee062a0c3c093030d1b462ef86d082fb07040be81ee80ef157c03b4e05898a04d2091c1c102451b661d181f0800702e400140798bfe01e436c87c29c0310dc23c496b8cb625aa369c5330da5377620884dc86af06041ab4d5d829a147c0db8d5c93ff147429389fe8c1b18343414ddb8a66130c2184dad8cca36b26e8c1b71cd5370e34786a89b8314ac0388bbe9b5b380426e4d5d82e2357465e4d778c461aa20c3c607098a10b209ec13d030d1a061cd839f072a28ca2f4c5230bd1088e26582230f0e1e4467b87930daa1f7c0cc84150d0128a60b38d7688271ad46ee86828447132c111841303321bc436a87930fd228a2209c41308321e4c3ee86809b531ce44018ba49b4b14f42c645e98a3a14ac50745e78bd2179c28a4d4b9a96162a6c5cd8b197135ee0b581969a8f0f5c26f4d359d0e17d2695c6891d3e1ac268ec67f0e2a162a11ac3d704691f8628e87e09a2f05ac4b547fd9bba2e92366c7fd0fdd02de05b86cc99e306f42b881d299bb100c25584309997148c6784cb1870605c46bd83b8995f15946c08ced07b131b604a834502f633ea634c3c5001d1c7e399871f0c4d318e318868a96df1a241cb8b6f1d25317e382874498630ce40378192983b15f431884649833127405e8cf0982b05346c64bf38cca19fa5e8c5eb04812f1e33286a6977b12fc0974bb39d2633ac385476181be1d5a1eec7490df9000e05e80b507ba1d840014ba3872a29b2568c5ef00c6000a567c3391c452b3639a86f0959712942434ac987a6156a563c0e903b528a6208868092eb0e7453648ab8abe162a13fc61b016209fa453c1bf0e7b0e4c0ef46d18da2000a2ebc0e103b513b60df8dda884b007c00ac1c301ea07b2007c00f084a057400a40dd836e077200ac8a7084a00542b9800f0a6a13ac6b785d701ba13b41a481b30fda02541f944a98976139a206c40d0a29109600a86b9084908960b88224884b229c56480dd001e10945148177095213b40078177159a159c00a853506921cf40d88d430386018404a897503da2b1c05e849b01ea146c1eb8bb3159512a6276800f002a14d41a481ac884b2b344538ad1115613b40a28015001e05641a48ba315961094563851b1592159c1eb84df0f0e34e40078349036e2b445678545073e1ac2212c53509520254201842b084a10c25d1c1b7159210dc28e8acf8ace132c5678ac707ae137c3c386890e912b3e06e800f002a14d404a8cfb0a221b4a55dc0e1171d08d62b38ce9046a1372455c8a701ba22aa558c4dd115b37a433d48ab95922b3400784ed069206cc0478095011625d406a8ac707e202f41eb8bd091531a3c3a448a781ba003c00a87cd8a6a1ede2ba84bb0b311cf600780150a6a22a4456815302b2007c2768081069206c2306c7630fcd117e37e8d13033a10fe1f381da81bb005435c80dc8677037c0ef40dd801e00540fd8a29036e14d4568845f0ae613b46d18ab102f60d143db87cd09d635bc0d785d70fda0fcc226800f002a13b40fd8a29036e2b446d18ab1068a14d40bd87cd035e018422f85731ade196c27583d50f6e2b1c2938689048615c41028975031222ac1cf85550d6213e427d88011006201c67587950f2e1dac38886a30c1a19fc20e81df0676125406e843f0e791f3622f815d001d1ede0078747812a0b6a369c607098210c2272c3510e8e1fea22fc0150b26003c00a8acd15a215c40fd8a29036e14743328d4685e706dc6e84015801e0054539845f001e00542988acf15a2158c27686d3158e1484272858d0f52344c179815d03591d6e676858c8da713b422f800f002a0254272868d82ba06ca308cd650b19167e0708c0288bf00540078a7308bd144e05380d088c31e5c33f445f802a2b3c0078ad10ac6117c56385210b1a1ea468982f302ba1182179c2f3001d118656884ed08be2b1c56785210ac616343d684e50f661b943b587ab19d61dd438b87a91a72003c00a8531035e0184047808b010225d4107849f0b0a144c7498abb038a118406d8113017a2b242bc859f07da13aa230c8a9115a11822cfcacf0a42003c00a853109a222a4456857909d60f5420e83f907f6145456584a50882120c2ad85ed0d39144e00785310cb635c42778ac907aa02f4369845688bf13b400780150c0e02543ad82da88bb100c24143d9836e0742138c4370e91098e28285130355068e28981ac82e70fec6d4406d8abe146424c83d700d901de13184e080cb0fd42e9846a802b01940a28acf159a157c28c8cbf0f561c5c67b84df09c201dc00a8ad080ef2b342af81450a323642032c1a3158e2b3c566855f0a32003c0328077159212641eb858b0f561eb467b87970ed6137422e81b300c2108c2fe8679013e022c1f88c5c80ef0f6403281a3158e2b3c00786310afa01dc245849f092625d456584410d1611ac01f83f50b3e17342ec84ed011e06cc1378133068a048602b824080ef0f642be863100ca068c5638acf159a157c28c800f0b161ea43d587ad0f66067467b87970dca048426e83d50d162b2c1fd82710366)))) (q (q (q (ReplayFast.packedGroup 6 0x12c40784f7987aa3dde32d8f009eeb181c32a4f73865619fa7b8c4371e553d2e2b68f4a9edf0e7c1104f6d87161a247b5c6b1100e1c446e84625859218927b4c38707262c5a272c4e51aa93d9e32881349ecb16ac2da867701951a7e2da85b107a61a7a06cc26b01b209ca394c51d0e5138160488e049ec734e435a47c1808a1f027b0c695072e395a7afc67f0fba3cce6898d391e653d7633a832080b708ec11e805b0565109e2968d99170e1ab21f9c4270fda0fca7adc0b105053d6603f823704d53d5e28e8d909eab1414283831e9d07141c28283211e0e3a0a7a9c0e108ed3d1e1368f4704e5175e0b385d68a0314042ad4f259e4a36da7a8c48f1d3d3c9622788008bcb12cc24342dd861e0c4416e85e51e493d3e2fe8a8a85cb17f42b383d705c93a0e11b801e87970f2c74143df87be09ca7a6c3951a953d2e3478d7687bf0f7c04c4f49872e1e2222cc623017e11626c5c16b1b15113e6758cf70ada147433284dd089e3caa351cd390441113e22786a29e8f014c1204f458bfa108a7a1cd391bed10c62fb84309e8309dc1a94e1f872e387a79fc7ed03553cf60b38d929cc33984110462581be0e1c31281e09e770e2c44084f51a2138561de8e15061d34861c58d211e6b344c69c8f349e730e2c31585491a51348619b8d20881319d42048d0691030e2c1de88811e6f1d2c2a48d489e6b0e2c799c6b10a9239aa798c37f1cc23c42535cd131a7229ac0ef4f2f8a560cdc34147ff867e089c13540cb87a2134c28a40c5818a032c00f46858ffe09ca172c51d0d09050e17281428b4f16842d38608828705d40a141a38a0a068a783c21f04360c82782c17b1e0e06c23c7c5030f1d10be0488f05085d3cb6218842b0b9a0fda04dc04f0066026a795c4cb0ace1e525c4cb8908353ca60ae8f209e4f199c32f82dd1e4b1cbc2ce4ec182f63b02700cd391e212dee35a8a651c011a165bd8684915306fc4544f2382f6023c1a281b09e430d2426a4f1f82f2020c0d54f1d86fe3c7260fc4ad183d3c762b38de29b5b15b41eb8dac9e3707cc0f885070aa61662710c4c51c413c6669c87931e2f150c3584f15896216642818507090a155c0f64e078ace351a6b4c56f1ad12b3e2958ace995b14ac65642a78a560a9a5dbc51b176d309e1c38e068e4f14643934bbf8a56309a200c52b177d0f662b283d887970f2c2004f138d1234da754c1771d5104f6028813c93ff14ac4ff40ad815a09ea787c1771e1d1ab629686ac9e231a541bf86b086ab0b4c1aa827505d60a8a5cbc571172d3bde1a1817b1d690d461a88ddf10023bda712c489090e102c7124f0f83f2367a23ac49307f611d23a3c17b0e8d3c360e285850d3215f42ad4f0b838a07b2784c1f702ee06c46a18de69d7310dc75c4f078a0a0c82782c5ab0b463be43044f03897e119a66fc3cf07a6337a780c52d0ae6359a77fc3cf07a615d425e84649dfb0f3c298815d09d51a7e34f855a9df71a5434488fc9df31314777442f879e0f4429b842e9def0e5c3584ef5897e3072662c537079e0f443038cc49de71a642ad4ef19de2123c24c89209de324ac249891e983b0f3c1e98c1c9ddf0f3c1e880910a6e10aa6f2c3cf07a615f46f24eed844e09ca775c90707ae2442774c3371c7d03b6076844909091aae38b8ceb1c261aaa3f8c4ab0fe11ab62b984ea8d4b1a9429e86ac9dcf366c772cd3b17493146389880918a1365e29e85491b2d1ff629587fd184d08b613d827d000e08b2771c64115bd3b861de86190d693b7e00480d6845b168411640a9815209ea2e7c5cf007a08b276ece4506e917ae2f5823c9db7195c16e4ed9913222546f34ed7837e39aa016c527005900de2e78267006e08b276aca4d07ae291a769c39715cd3b461ca8a3a9d9f054c0bf4ecd80ae08ea765c05304753b262f5823e9d8f148459b4ec5867e0c7a519c38b070a0dfc5194ec387560c7a727c5710d1e393a10ac04904293b061a081b09d7f06dc2b281ce9157148c2c8419f8a3222aa09ec19f027932f6347838f0ae206dc65e870b0e2e377c67581d306a60a443554ebd8a6a081467f4ebb8c821aca75cc3fb092611da75bc92f125a007a75ac535040e06b2322c6450812120a759c5790882129431683ed08c93ac629084930b1504fe09f80ab003d39be2908e6e9d5f14842c847cf8b761f3a1b4c52107f6124c320859106d21ea2756c183074a07f40f941298a6202140ad81aa824b04940948466992b08c41cd8c94805b12640164eab8dca1eca754c1f903dd1e8e3d181da9d471c5c0e645f18116020400f41218be204820ebcac30176262a0e6c1cd0a7e075a66ec60719b93a7e2b0858a9d2f15043b24e9181b6058c0f64d898a4a127c03885911b122efa741c7c30bfd1e6e3cd85fe8083010402284ea9cab39542c54d178cb61c523d0c7a10bfd30de3cb8d87186d0d7e29784e906be196c0a28d1692eb148c4ba4e7b8bf2019a737c5630b15399638787830e1a03841fd87651cb7150423b4e3f8a56065a61bc52b198630dc0cb4ce7898a339a715c2b3048135fe05e849b02252dae0b5852b07f601c46e08b6b1afd3896224801e9a03122424385110aae07d23cec52f06bd00ee01d803f09d5098632083fb086e098435b461f82fa39ec0c0c17d03e607c40c08d00899f021c03f801e88ab029c07e40b78a4a) (ReplayFast.packedGroup 6 0x12d459d852b02ce06dc2b5814d073e3ccc73586f10f0e1c3416881948263392414e8e6d169e2d0c0db852b02ce131c2738b4d029a04c469f8195064e0ce40308a990d0a04d459d80b30f6904c62b781b70de21bcc689871703b604c40e74de9819e003a6d5c0e91689365e2b88d9681af089c06b4da5888a11040814d978c463db444386a89a8f373457c4d3d811e04d2670c135025612cc06d8eb91689317624c8b3698b3088469e8f5697e70fbc2334aad8cca1f62342c0930c0e1a140c343e98cd60fa244ec43508d51f3674a83528c1b37a434142e58ace147426581710bfa0b9421c8f610c1a1f743ef83fd0e6a34e467b830f0d62351c3498f268e5f14745f9459d898a10aa21cc52708710b6625f8134853b0ec40ec829d07160b642ce8faf0e5e22741a487cd18b20cac58181b70ade2ab44c280bd15fb0eec71b81d2955b1f34581853506923714790808f161605140d8851d02c614440ee870b19ee351c26f8afd07aa130c215489d9f5a2272397cfaf0b3a0b641c5829d0e5e31741958aad0592261262ec72f07620b641a4859d0716076462cc3ad18b52ab60db85351e42023c2638145026604d42cc80db016615745358aa98dfa073a397c59d053a3eb43978f38913b2204397c16702e2278a2cec2d9053a0cfc2ce88851f9631b47d7853509523c8c0a287cd07e222745548aad0e5d1ed61eb87b4955b0e2c556472f8e5e313a554c2c305920dac4bd489d87161b2c44e8f1110121d541dd889d0eae3c440848ea31001227658f8b2f113a2c9429381b71f711b2e4c689a91e2215ac6d58d608b3b167419b838b053a1b2c554895d155b037c5358e5c95530a742ce83370d963ebc6e28a110ad606dc1c583bb1ada1d3406d8717098e2a966cb81d2953f0e2c53fc1a91e211b2e2ce8337053a29fc36589f094ff0e2c0df87570d2a3c444008ddf1f75167616c833f14fe16746254a7f87620b6419f86c1053a221429a8fcb18da3c8c3db83f118ba3e5c397489d963e3e04592472f9352266c1eb89a08b3b0a742ce8f3902ce1b2e161836b13b116761d882d9067e0e2c7318c5a85b30a7416c8fe305b20e2c14e859d0d9629fa2cecfaf05b20e2c14e82c7077a220479d874b02e217f469c8afd0d6a3df43208b0688e336943584143838e050a16cc38b053a0b641938335066e2724442817b155a14747d78535095205140ac8153036e14d444e889b0f6e2a94238870b1002077c35a80db01be03a431c89711552131c71244718ad61c5c67b8e2f1a8e25c46f68a9e85b33f941c5829d077a3cc44408fa51e761d2c3a984f502ce05b42de8d3914d6359435886b50a7a1a4c348858d05b20d0462542d98bba18e406d8307142627244f8885b10be17f416f859d14061cbc2608ce105b231642388a0c9fcb0e2c14e8faf1fca0cd419b89c90a6a22142548aad028a15ac0db81d10dfa3f9e69c8a6b056e1ad27f2ccdb053a0b0c1638a8d06d6027a7f1c335065629fa032c06508cd3f8604781b104e609ac0bc8bd09f97022c0ac81b28fab12f4273479f8f3e1f527b6c56f0182074a36ec37d1a81030e0a886dd0185398e0ec83aa8eb315a43328d548e6312fc234446188c20ee21e6c13907991bb61648116853b0a747d746db8882129c235429d853a14d47c78801100e1c5c3888689071615c473183271a5112a61a08758879b1bb4398429d9eda3e3c4048755100e1c44400871707163ec414e84a909760f3436d895890a30b341dd46db836e15c436d81d2879b06dc2b881d303be04c605980db02610a767d88f8f100e1c444008689071633ac38b81b70ae2074c7e581dd03be1aa4050802709f205b40b7879502a20f3422886e710a20a72747c71719d6074c35280b31d1d3f7e3fc870519e13f7605d81d29fb70c9419f86589fb300ec069404787d61fb401d8041008d365e059813082e712340b9477d886e1df422b4d798a460e2c0b38f351b2e1ea46bc85549faf059c79a86f11a7d3f562918fc89f9706dc7e54f578ad23d5a7e9c5090ab53f4619b8a289f9f033c09a4fcd828a32ba731c1b703ba07440b18e6287db0fb47804ccd999a1eb27e5c57103a12aee24584bf094a260c55d8b049f93158c2c64d1d8a4634727e3c4f50cfd1186230862a9f8b37143604fc3870e077a7e0c88703a53e161ea8f8488bf038421b845f03a53efe0db8c269f7b0eec7ddc2a906a53ee605e87b49f6f0b1c79d4fb587161a246944fb3818a04d27d8c6651a893ebe1d886c09f5b0cac19b89e29963148c1958cb0966b1d2421b8b349f570e747694f2782723c9a7d4c3d71f4d3e961c58fa49f1b10dc7c64fa78a3a159c26e4afb963a089457d4fa5910213d46874fa3866a0cac53e4fa181be0e7c5354f9f82f60d140d74f9d81d211da6d3c7650f2e369a230c4f508c13e6e1a284d49aef15b46bb4f998bfa2ac220dc5270ace0f5c26e867908351186230874e956314745584f7d9a7229ac7be86b49f2f0e2c16480df077a29ac3a54f9586d62752687cd0f0cfd112e30d844a9f2712446744f918d3a156a7c7c38b04413a26744845a9f1b124423b4f799ef2116a6ccc52d1b3118960b3862486c70f441b14f8b870e3e2616183bc9f0f10543b24f85828a1ab27c1c39f1e653e061eb8b2e9eff1d3c1de4f5f866e14ac1c58f5e9efb036c31c8ce09ef7)) (q (ReplayFast.packedGroup 6 0x5146b0441b81ae0db420d48ff89d62e1c6b7441b81ae1ae40db89c511fe04c45428a8b152229cc555856b1e22364c3ab8801100613ec06d871719ee1dac552848b097e106c5514a9199b62a2a542ce5101ae04c44e286dd1b021eb43b587ab19ee1c5c3d48d130aca06dc47f8a73071629ac54481dd01b613ec5418a85097e2a92541c499083529d67f387a88ea738e41dc46118c221d4a500ce570d0614f46ea48ff81ae1ae447f80d7138a271c728836d137d271609885fd066a3eda47fc131036e0cdc0b385271e6a0e2c2aa87dd0de239ac2a1868305d23e1c386413181ae1ae409840a78a6e02447108e0519ce029c1b1472786da035a0a1c1530285174e1a485d28263035c1b681308dbb36043d4838b14d634e435a82b7142918ae29e8d28826304c439386dd11fe024420f862b1b260c9c0b18dec883f14dc20f4135825604d406d848b08ed18ae6c7837d037e14dc31583b902c61d343a781ab0e2e1e5c0a28d611f8e15ac2b7865b161213a458048ff8a6e024476087b48fab1d3438b8e128f6b363c57546dd82621c9c04885230faa1b7419387b5195d1f563ea8d81036e1ea43d98d130eaa33041c58a6b03ba036c0b18e211bda29dc19387bc8fab024429b817b1f9a06aa393c13101ae29cc3ea83350e4e39441be81bf16a62a742b5808f1e4205146b086fd1a26077c06d80e9026612cc5a84727963a1c9c54147d58262035c0ec83ab070e316c1a087d511fe2bea393c727195d23fe29186dc8fab0e2c5398b1d1636157c0db8d59077104c606b86b9026112b632d8d98826304c43ea8d2101ae06dc1c389c5066a271c47f84ac938b035c1c384c511fe0ef43a58d3914d61ad406d80e90c72340c50548ff898a0b0c16389d7138e18cc11380931c42181c32a827304de0cfc09044ad812635b406d80e9141612b409948ad8a461d2c3a984719a72359423847d59af2148c0988d810f521eb43d98d390f2e1d541c38a6b115a0cd406d84c51c421f5471a86b4915b036c06b84c51c420e1c1de88ad0c661ad4341863919f122b67c58e3c8fab03a44e245d181b6338a25cc4b91f9d076e53586b5056e0eea098c1311a422802098c0d706da39446bc89e681af0a7406b81db15f205c43ea8b4d0a3a04c44fe88ad169e3af42638b430ace0e740db85d11676113c1eb8a99011e04cc06d81e30e1633dc39384de8ba30a7406b813113fa22b45a78535098e1f5475e891b123a02442e881591e5a144417b8dec8ba302440d581750ba1113e2278438915b0a7406b81db15f21f546e78b4c83b7035c14e87d5026227f40ec81db0a6a3c8c54c8b4d1d7a2d0c0bd891b123a131c2cc8551083e2cec2fe83411d8212a4030808500fa05140a9801f176e08fc2468b48883f024476041db853a035c09889fd0faa2d345a78cbf0f5a1dac3d58cf7068205ec6f68b3b115a2d0c3cb87170f52344c2af851d03b613840a28f2107fe2a620edc4bf02f60d046f68b3b036e14741ec814503b63c842fe8a9883b70d040a284db095206cc28180610846107c24984fb169229d40ed48ad8a3a01b424c83d7028a3c840d98a9900c23d123eacdc50fa922260a280b31d7d1f5614e80d7169e1594291858d0f52344c0db8d4701ae0a74098888513f91ed60a281b28e4f051479040d781ae1f543da80d702620a7425f81b70e4e15d4344888910023dba444c51d0cca15a4265871719ee1e5426e843507aa35ac2334727836e12fc28e86650ad227ec7e487270f560f5474747b58f6a035c3eacebd0d81113e3ee832f089d1ed606b8131053a27e43ea86c08f1b0e7c0ef40d782620a743608fc501ae27d459f878d166614d40db87b50fcb368c57847b58a3a19942b48f2309522a440a285fd115a36423c6c6650ad214d4048878d1d822bc23c6c09109861474265853502e2336447f85f70f69174e1138fe0889f1cd42e940d78d82398c29a856d1f8a0a7426385990aa21e343f286650a3a113c44483d71b5a2ac419385f70bfa06dc59a808f026604d413980a71f96035a59ace6d14f1113e28e8665036e23fc3ef8689089d23fe048867f0cf60c9c2fb8ded0a22376a444caef036e39b23f2caf5036e36dc1ce81711006201c3cb871103c6036c3f28b3708722a5404781328fcb036c60f8daa8f1b1b047318535098e16642a88fc5053a2e0c791817b0ada076476084a906820184042807d012205140a988ff0a4e1f946c883d70f1a34347198b35047e2ac42fe888b1112007a719c3fb091a107259acf9915251f962938911121a2a5400f85fd047e19ec5a287e5091a343471948ff8ada076459b890111fe06dc265851d1b22007c3448787047e2cd25c1c6c11cc614d4791817b098e16642a8856d1f8a0a740ec86651222243454a8ec109520d040db868900c2021403e809102a62cdc00f85270bfa08fc5a28437091a38cc3b38b830e9108fe07686450a1e08fc19083231d470b7c1d54e638d823f14098829d13f20a7409881b71cc62774736c6891e49398e263851d0cca0a7409881b71cc63e9c1ea83d713e614cc3448b6f089e27943ef880105be19ec33f82210bee0c9c1bb8df30851398e3c38a679a723dba3dacab10fba0f543c983f90855174e0b8839914cd174626280911e3e3ecc70c42d18ba617446b341319c920a747368b4f026233fc2968b4d0996) (ReplayFast.packedGroup 6 0x98624682608b233e843d4453b9a723d22279c0e1092e2c042c8853f0a7613cc0ef876f1ea52ce61c58d48966b127c7574b01892e163c0f087a895f735243a54af787a60f3c2364acb8d121aa23f9c39f0fe52b2606d87d48fe71a2475d87f3100e13d46b28fc88fe73aec40380e90fe52aee1968e16955301bc196819a83c3067468980e103c2077c27d8ea4954b160c22084a51fa609a2549cd1301d911c629184708d0b0cfc342443f869210fa542c349012a181c29b8e11035d2a0e19f827294f30e1c18e4a7589a62b224b5c2c30775245e31a846a922b3d8c3d449138832044a482c0811f3d240e31884b708c91f5625387878882121a3aec0f1003d1cf60b38ee88e4f1d7c35446eb8dd61d72250c55f09b9113e22084a508d5112616682cf013d10fe04a8cfc886301840d7441f894a098c1e882688837181c214440388822b2a131c4d10b061104252864504c50fc62c18dbc87cb0fbc27541318b06110425286450d1618b4314813087b705144b540ed837e03b2157c4410942117208bc071022d04b624b85610b161ea4689819d0259098e7598f90834f129422086450b06100c37b81310c5a0f9434541318b721a746dd412d886e038421f40ed81be1cf206bc4a504d1029e2be82ae80fb124c6668eb080db04c406b872700da3af409681b714e62d2c2b5807d15ee05c405384bf089e2a5c1ce8d3d1e4203b40598145155104b609883db00fb035c393806d014e103c75e813103b204b41318919122a0d040bd8a730afa12fc0d3807d018e14143c342638e4e04b406b80a70a4e103c131806c834f021403283d30aae11140d34263810a29cc2be84bf0c623074131806508d2155c22283f50b4a069e03e8de7034e05fa131c5650b1a1eac38b81b71ad504b60db8727068206cc0a280d714e6029c293840f00da15f475e813103b204b405980cf001e07741cf836d162e0fc434a8277047f106c40041dd8aca1d6c75f412d897e0d040d98159025a01946d2834108e605ec02b83231d463c12053c727047e14dc048826300da12fc0ee8ebd026229d420f891515ee2d2c1ce81710a3a10c40538a96883f04c41edc0d706da2a92053c0a705cb0d247e54263847e107c393407d9d8212a4042807d02a6007c22280c700c908fe09880d700da1c9c75e8a8283bb035c539872681db149c1ed406d81ae1ae4393813101ae29cc131806d1226245c5a08b4b03ba023c54b80ed15ee0e7419782e481db04c4393808f152e17f403e806101ae29cc5a58915123207640bd834101da05140a98bb71bce122c2468b47089208fa076c727068205ec09880d714e62d2c1eb808f152e17f4030852703b206b40d1850301da108c3b38d3906da0fc2076c34102f6245448c848b091a2d1c07687879bce0b840a18ec287e33da43c48b1683bb04c403681b70e4e035c5398b4b1682098c29381dd15ee05c41ce844f152e3c840a28e070f0e0f6e6898d391e32078c35a83f907f6036c31c8617168d0776098806d04c62d0439380d714e62d2c29383410366051470387871a7237dc3ea406d84c6035c098806d1ca20db4588406d8e4e035c539840f00da02141f8808f00c2149c09884990ac2162c3d6876b07b60f5c0ee43db8a4e108c7198c650bfa12cc54941dd8a4e387c1b68b1480db149c39380d714e604c403681dd1ba62bc20eecb3f0abe240c482852702f60d040d98473028a06dc65f8e510f521eac5888d131a7233dc16f84e109be0c7c333865f07b60ddc0ee8a6b1a9a1ad40b7816d01ca1a4c3f3c63f006101b62938dd30a4e158424c858b0f5a1e5c3d587170f52067439380d714e604c43f3806d028a06cc19383410d0617f47908a788fcf2bd41a081b3028a3afc0598ce088e7141423942638e4e035c5398131150a024429b8ec104c62bdc1ce81711696147404885371d822bdc2628431152e0d243424431865e385c39a87e70fba0fe42188e4a84c706dc29185650b1a1ea46898dcd150a04c439380910a6e3b042b285230b1a1ea468981b701ae29cc0ec84c504c60e7c1d68a6b16fe077407481631d362bca552c5231ba639445734a8581ae04c4541cb391ca20db45874a7582ea054c0d542638a6e143c13181591e59211e0a684e0826b02cc09a472781ae1ae4423813113f6394439389e4908f059c09880d71726364c3eac36d162d1b766b784f10a5e349a364c3ef09e1106e6ef835283b734a43ea83b8826304c420d81db011e0d243648f21028a035c53986dd0d7232bc0db852707162c242b581d10dfa1c040ce8d3914d61e2c35880db1c0e15140998abb16011b760ec836d06922a12364c52702e20cac6608b9d16fa369c38641db81ae1ae409880d703b61b74558838b06da1b2236ec1db070e29a436e8d8f13c11b766c08a751429076e06b86dd066e0e1c0ed884306da27ba421c1b71e221a543ab88011012377c3aa8fbc83b70e1c6c087a90f6634e43aa81da8d9339446c087a914d60cdc4238843036e36043d48d1303ba05b40b784fb01b61eb43b587ab19ee1c5c2b28caf03a62a9401380a1097e1b244f486eb1506054236ec41b0dba0e1c5348cdb13de0cfc62582c306d6275a534c1b714d12ac6195833713c12a4614c8c54950b3c8c282817b09aa0bb476147e78e761ce43b188031e2d11c63ee84710fcd17662ec83f4938b))) (q (q (ReplayFast.packedGroup 6 0x1bc1df874f0f2e361c5678193095a3f1a72fc1b70675397668d84ee81d739cc0754e5583fe1c22725c15d1b3138f60b58b529abb0e2c7b1478990021e22568c06915a10e0e1c183291ab933a60388495022504d61fd8437026a33a271dc08f02551dbe0b8839d0edd11ee1fd849508f50506320814088b310dc22c4e398c820fec21b8cf89a57147423ac6651a550bc675886410f52067469c82f108e938d619583810592285237bc6f71c3538a616183be922b24546cd47fb872a37323bcc167036e0e2c2aa46a58e061c1c3bc87fb0d521a942a28f789c433db42a48d76908f15ac4234e1f866e3f1c7744e119bfe064a635c54903a5011e0af8046975315ac0a681ce910f12545c747e78ade02f47c9418f98d605140c981950cf2063a2e3c6890815137e443861483bb07140bb81f703dd00ae28c85651752077426f802b0142171c3f34e0f82ee07dc78546a3836e0e2c0e986a30df917d67e085f4846b149c33282349c0f0b2c71d4de3811606ba06fc0df0f19376e34a8df7072a20046ef8dcc88bf06dc05e849108bd376619a8e5e86770e1c19d4dd59b0e3dfa6e7c3950c821a5435b4cd982ee33626a9c21f0436042a209c3890c82104a63bc57907c61192536c5691bc5299e3448d52935305146cc49a78656348a4cec5670e511dbe3b781e292bf0a744af4999852231da4c9c535040a3c8a456c8ad077526260798eac930319947498e871ead1b6610086d892ef05dc0fd8f0a92cb1b541a642e385c629b41b3899292b33f5453387a889db0e4c2768e951b990b8e17189a714da1afc4c94741872a1d046de482b8a0a04fa171c9890d2a0b8c4c08391174a20046ef89891b9a373c4bb42e393120b8c4ac88279b361bde7a187a885c726244b2817b14da264c19e89891056209c1d281f9183e3aa40f984631a9e26642ab813f0a061414191831f00ae0b8c3e28159036600e41b8836f135225dc6ea86f71339375629084991e961d7c74f4ba38a462e8a6e7ca6d06de264a6e6c1bd1e81259672889649b7b1a3c7a04cd18d1e3342652c3c307823292186c63f070a148c195867f14020c3450a4a6d94da36f41b689889b7b36f41a88bff134d36f61a88565134d29b61c489a906a2269c414c52314d9184630883ba904b1a246d2437d8f2a1e0c27b847c86a3373c6ea8dcd060e1a3c6de896506fa06fc41288291f1e155440083510eae05b40b7871719d63a346788e93004e028471482169bab262435c89a91b7a25946bc836b058625da6decdcf1b7a26046ea89590a6a07ec3db899d1b9a3c4c3448989100233ac6bb836b12ed37566de89811ba71a246d646c78d8e16e2251c4a30f0d36f66de8dcf8d7226a26dec5711b9e38b44c4868f037a07ec29a837b1e22200438b8ddf19d60d4c56584a904ea09dc30e814512ee075405982fd054533660fd85351b7a33626e7c959066e1ae470489a89b9b26046e5c32b19b536f609f81ee9b770cac0f54db9844e36de13a82a289cb1a3c2724bff8a462ffc788419782d60cc40cb4dad8652348a6d2c3371a5135ee19b8cda99f719046dc4caf87163d8c72e46f781fa129434586f70c8a18b631685b880fb14841fd807c97071fb447f44278ae61fb42134271891e3a7c13887a88efb1bec10b43098c6a11a2075c0eb0759085e32b8216842b0c2410a46eb865235ea0bac20302ea38621a6c52906990d8e29b8363003e020c21546cf81e612cc6d245d3809e11522e7c56f1b323c040a283d50efa0732258c4b1170516760bc81f701de07b21f9c1b307e6139a150c2a10b9d0fde09c84db0cae0544367866887c3054437583e082eb080c29b8175195e174a0bac20307ee10bc2ce817902ea0314702459d840612e61e18dec87ef36b410180910972169400483f7068e024429b8cfb0a2216726d6c20301220d1c3464dab8a4639522c7c5651d7e1c5c3d5858e8f4706dc29185650f45342610180911b9531860ff8d08817f127405f8c258dbe045675581148e571cac6cc459b98c2309210ac71d0df608542cd8216827f06c40d6804f006a04fa236c4670ca211b26d3c53102b63cfa6d2c1771a8607b409981c11bcd368e0df8171071e078a677c56d017a33bc67844219bf636620c7c52909f6063c2104d938a62383a023c52f008d36466ca88aa9af31a241c58d5395f60eea6a6c52b066e19fa6a4c5710e2e33ac74684ad1aa9321e37e87ef1d1a3a4c256c1450959102e69c86410d5d03e62418487081603e2614cc7d190e09346394c259846309412b8c2898c33524129825118c13526629825518951036159840c8dbf158424e858e84e315841384479886e124407184790dbe37626a3c1fb02ee03ac66c4117893e045a6a0c3b100d934361bd8d40970703cc5c181ff0aa2154c2428d038a2207b267cc6b514ca11f2671c64107120b247704ce18f5234e43d987550e6a0cdc0b5838506221ad415883bc99b305dc0fd81f294e329c40e08f08999b05345144caf84063c8a632c0591aa63f5261bc5650f49307e0fc817b068633ec04687ba976f19946f04b87829a17ca279c1bf06fa077a0f0c1e10f5213ca5c1c1ff1e29128628c84a085cf19cc1734b7f8a36381a04dc11b0135186e30d8f5a96a70cc461b42238a52088a1ffc52707fd1aae2b886aa9603023c76c435f86620d7a3b7c4951cc9) (ReplayFast.packedGroup 6 0x3743604073805625ec06e8ae5166a1eac38b80dd15ca00ac4bd824d146201cc04f81a115720fdc71a800e87ff2b7c1ea87e715b90fde0bb80dd15ca15942988f0f03f20d2c56289c503590686039809f068a0934518817701ba2b94015897b0f661b9424f853107ee018404581a1035a07e40078d91158a37e406d86ec834328c406e8ae5118a23040d087090f762b146c8800e87ef0d140bb80dd0a6206c40fc86c080e70374572802b12f61eb43b58797093e148429880730bfa108c1ea83ff0cb60e0e0ae84ee85432e94562424d81ba00ac1c1897a805700ac0078367158a0374572824d1ca228c2126c02b001e3c3c5628177049a350c06e8ae5118a23042b282a1131203cc55c81ed174a155c0e08803100e35cc3cb8d6515b2148421c858b013e0b94245875c8543037457285650056003c7878ac502ee0e5434a824d15be3aec4038d651d6212e456c424d840600ac00740dd81ba09340fd8a31036e25ec35f82a087c314d40fd87b681bb00ac06e424d8d7e003c01586bf001e14d43db8add008625ec24d824d0ca6194432680bd01aa2f5c5ea8bcd17b2138c2dd85fd08921f2c1a48719179e084c33c8bc905fe2f6a1c1cae506cb148c2c88d7481cf28c45728b9313b1037635f800e805703741d8802b15ca081475e80431cca2b7451884b11c1e39e456f80db06ee0fec21b8ee319f1037656286950056336c4d38ae5066a2ae44c9809e805736043d48d1306ca07dc5188cb1157205ec0db87b30eaa1eac67b88c3117e0e1c0ef831d01ba036c07480e7013e05b41a08adf011e0b6c59c8f6315c61a4434986390056185c0a286fe86cb36043d48d39076201b4518817706ca1714785837701e63b8c35a43659b021eac38b8565158a35840a287af1e42027a150cc27001d09364bd85990aea2b7406a8bd280871afc150824d0086003c35c829c808712d41b2800f0a6a1ae426084e70b32154c1c4800f07060f843d383bb089231b404a804315710f863a687170e9634e411086b115ba15246b4438385c629b44bd40438d12269c1c1842b1e5a010c0d5817b02ee28921c1c5110f1e06c40a283270fc2076c6978a2c86cb12d42618e18862729b417142f586fe29fa154c32706ee3362150c6bf001e093429a86b915b20a7451587b715a60a841bb837f0b8a2af2150c56d14da2dc456a82918cb6392a126c24d13a21afc007833719b62af435c8ad9053a374c51587091565099e0d486b284cb0cdc701424d8d7e12d4299800f0d72130427385990aba0934132833704ce28c47eb8ae284cf0cdc14e8e031459099614e89ae849b09344ec89d313aa3c743328d15139a1c244e5424d8a560cdc66d8265117e230c5718ac5029a1c2455c838502d6390c3788d870daa1cd469c8f190e9e1fa418886b10d6a178c1de8f2f049a1a4c133899d15b9099e333865f0f35099619b8cdb1c06374c5608709156904d671980610269098e1cd826084bf03843b7425d8a5236c212dc0bd0469096605e8bc08243327c65482a50552325c0908c0c82eb0cdc0ba42538ad6175202ec05d0819090e28d83d7091a0fec5c4423d99da35a211dcccf06c908562be8c62832b357c0ca41e982d62aea0e5cc9704a6323a0c0c7171ad105d60db851f199905460b58aa881ff15e413140f9898a05d2055c23d1d9a08ec2d58005030101ee00c801d039629d2022c4ab08b900f62b58b86806f15bc22f402f93b22ae4518838315c50096164864108f1008e0f480ab01f203fa000ce7300020a2c611802500020a2c627802f00020a2c14280451a360bf417f824305d6312c62b8c13189204e433c8c5304ce097c5cd8c2f0322008c10a80490dae1b9c03d8151081e13642ec402f80020a2c7398258804b00041458e7304b200041458e73184600bc000828b05fa00942e182ff05d6312c6098c571892064426d813907ee188c1f0402f805e0004145803d17360a1401b8c52807b39cc01e800084b30bd4611403d8516308a017c001051639cc61182ff05ea312c33c8c56800339cc61080011882170c01e840f04b20bf40178c10800300f42078e7318420a1468d824304ca30f412d8b99006e09746218c2d0b7617842ff87bf05fe0bac38e86fb188e30ec32b800084b7099461e8e731842096c17f8c4684cb39cc17a8c2084b739cc61082851a3616a47398c21050a346c121803d081e012412d8c110046064403d86d704ca085609c821484b739cc17e8c2084b30bf417f8c11188e0c4c17f8c4709b60bac17a8c3b0d8a30f201ece6b173239cc610861d050a0a4461c8bcb007a0a8468d8c4318820bf417a841904b2304461e81b30322270a01ece7318420bf41218e73184218741488bcb007a0bfc6238e6b17323044011825b1882176426c82eb05ea30ec61e81390322054437382150b5330b412f8c5484b7008c7398c2105fe311c2e084db0dd216a43e1825b187a1b14132c2eb1875096e121825b04ca30b462185e1083217fa374c0231ce6308417f8c470b820c4c37484190c46310c1328c3d05d606441fb8c3a9cd739cc610828505fe311c01b8c4305ea39aa739c295051e30e2736c1391db539ae33c8c3c98ab19e4621429198aa0a5c1488c3898ab31141448c5497972f345eb828b17953996102806c9cc70e1c7e84425866e358a040c08102a61092167c337059e)) (q (ReplayFast.packedGroup 6 0x147433289811d2605143fc87f51d6a06b46b2877f0f2e24ec29b819f094219ec20b892087fb0ed449f88ed0d1e081c46783cf066205ac701893707fa363449d83ff8d5a0c0478043fd9c0624dc295880d079e0f1c0a2836312761f246cd865b0cc619743d487ab0f5a13c427787750f2e361c2bc852f0d0624ac73d8920876b0ed410388cf186e23b2103c8ed040e37d449d43f9926e0f6632d83838a620e0a103c8ed07b2081c35e8ef7110a24fc0a283eb930224da1ecc85511da0f6449b83eb0d7a24fa1f5c36313010f6647683cf1e02196c336893f1d263d0c3f743b58d7a24ea1d1c48b1dde3bc21b1c3cf028a0534356893686bf1ae449f4115822a162a08bceab022d044e0e98113036a2fd21a6c29918f90cb6317846e861b1bf46b442e987f60f5c21b8e331c8e11da167c33108e90a861a38246849b08843328b6c848f057444141358d2a1ac469d8e1a81d712341fd84cb0ace0f5c377879309fa1dd43b387830269029e05980a6815703ac04f81fd060e08c41e080ab073630ca075c0eb013e20f40b5832d0462091c1bb83a3062236a44504247813e03ac41e832d04360f0c64a41219bbe3342075c0eb02ee3c3c0fe8d4304f6027c18383471bda08c419781210bfa010c56b88af11622af43e8868f0f92199456a4121848e327c6548121055632ca123c5eb191a323c32582ab193103ae0fe80ea841309ac5e8827281d700ac35d8307005e00ac7228209117222f412389d702ee350c1728f210c3e054c0754247801e0ca4104802b005e336c1b68ac2841300ac722800f070a159410487a51c3611c43d48ce10e6a34e441f883b1a6e1ad43488693061908260bb808f001e15947908349028a06c428b858d0f521eac69c87171c2634da0e4c5af0c8d066e402878302e5039e0b580e6831718e406d84a281cf01c429483291baa066a039c2471951018e1648a7e805f1ae4015c02b001e018c039402b8056276419b802f1462059c79c402f80c62b9401589d9066e00bc55c80e7158a1c241d381ff12f6062c19f83891991062e0318ae5005e2ae40738ac50e1207fc4bd802b13b20cdc04f844900de0b3c1df8ae30e9e053472940e7805635ec4ec40638056018c2c380e680c700ac4ec8063001e037619b8d7c80c700bc55c8063158a1c241d88c6880c700ac41389d8805f00ac017800701cd00be01780071462018c35f806c805f001c518802b13b205ac183806301ba0824007802f198214b42b98b530e190376003802b01cd01ce35f8ae4800f00ac4ec8063000e07fc0fe8ae5001e01cc031800703fa0e0400740738652358a034cce11b35001e031802b13b205ac46288c1000e187c1bb806915ca366c3d487b30e6a34e43aa8073001e0ca41de891505620c42034c0631b8a0372003c0dd0056276446288c1000a001c0e4800f0652062c572806908420be45be418b805627640e4800f065205ac2928d9b0f521eb43d987350f2e361c3aa819b00c20e041de82c7013e2efc114818a8393037401589d90d7e2b946cd87a902be00ac4ec8d9b0f5a1e5c6c381c915b214bc1f58d1709dd072601589d90a4a0cc40e483c316f907260b58bbf190a100206ec02b13b205ac57184cb00d22b941988c1480e72314460861f07460a82034c0630962010c56f83fb01b9018e01589d900e62b94292897b02d6230c45f83311b122b640e48ae306be14bc56e8561197212746c587a90f5636ac7508d1d028a1dd403480630cb613bc1ea80bd0fce051c22b854108761b443c941c9805627640398ae50662388a0d0c7c104dd037601589d9066214ac0b587710f261b543ee8d3f1c7e330c2568ae280e725ec35f800f0056276419881a1100614ac0b580dd00e607243b8896515b107260d08777100600ac4ec852b02d614cc26081c90de201cc3c941c980562764198852b02d62b3c69f819b013e2b8c0308cdd0c0e0d7c1ff842c834300ac4ec833102d6361c1a68d3f15b22b8c299857316a503764bd802b13b20cc4295816b07f203744018d87069a2b3c0cd8ad9013e018436940dd87f225ec35f800f005627640d08ad901ba018403786d3013d03764bd86bf001e068456c84c10a660fe401589d90a5605ac46188bf05d20a9c65686f30bee16f42ef8cf708520f5406e41a180562764198852b02d6230c45f834d00e20ff437982a7195a33dc2fd841101bb34dc29e86910d261cb404dc79f0cd101ce2a18d3680570934518802b001e3c3c562809b1572037457280731dca32fa015c02b12f60b240d0807301ba2b9465f87b30eaa026c1da8ab88343026c1958ab88137037404d86c082ab0b24733409b849a28c40bb80dd15ca01cc2af802b12f6231446081f9183e0d0c1d28d5103e6353c56c8557027e368428287ad06461dac02b87c502b20b940d9809f013600e43d8846d15b901ce06e8ae5005625ec0398add0dbe1eac38b8d69034206dc5184073834228c4571807315b21e740a2815507b22b120aac1a114622b8c0398ad901ba2b943ce815502b605142bc83e3118a23040e4840d0b1d0726015897b01ba2b9446288c10916125c1b18adf039204c21ecc0dd15ca00ac4bd83d915261bf20d0cae300e62b640d08f0f158a103c56e815d0f39103e0de80dd15ca00ac4bd823d847a1b7a206c0b3096e306c1b143f7817a1b7c67681cc8343) (ReplayFast.packedGroup 6 0xaac23e442f90ae1994430406b8a6e3c8c217406780d610cc03344498cca1172219c43314de115a21dc3cf00160f4400985330892130421d445788f21ae46bd84b88867331477c8a6f1e22200438b81bd19b60cd444c88171ad2105c4474423844e09ba206c1f702ee37b2035c067033e01ac206800b003a006400984230d72115c21984b91d7a081c49a8eb706fe29b225cc8610ae212e2219c34f0d720f3c0c4843306120dd225cc3cf10c20dfc1268b711eee215a211c00b0032105c06981bd0846115c410869506fe3c4466d8a7f10020cd41668ddf111e22cc6dc835288af1a541bf826088471944211406386fe018a211c4170b62168c21186b90c6d10ce6bd88528847187420b86330d2a002c00c80d3037a10cc2b78457106a108c78844578ade10dc24a8d69017a1bf45ba8748886724d4788857108472e9c5654417879e002c1e98019084510360358067079e0f4c0de8417103e0dfc7888a7f10020b3438b88b11ad2103448f441786fe105c1028d7b109d105e26386b909ce24a4126892280d7019c0358a6f1249055620b883880d7067c033806b09263642035c067079e01ac49881551dea12fc4a5868f037a0c2445e84330fde1cfc1bd8f40886715c434783cf07a63a4c35486650c3a10cc4a04309897e033c184415580ce0554700874a82ab055441642bd8af23bf2035c19f00ce0af40cf882d08ae123421b83fb00d512ae0de8d68857b123421b83fb057a21dc7ce87850e2603a427942bd857a07dc23ccd7b10b10af615e84578f06201478842bd891a10dc1fd834f02e611dc2d8801905060af415b8c388877025c215406780ce067c21d8457123111b625b863518ed115e40e8497093622aa21dc43b109a11b435c891c8877019c40e8457033e002c2da80190b4607ec29a87b70d72241c069891d040e124405e89110ce210ec33284c117ed115e033881d033e37f44364067833e115c48c869500ce11e42178ebd1202241c1fd848d086e33ea23cc457123211e4033888b109a0ce4250c1ff098e1ae4273891d1c06244223cc86d1cca3cf44264457833e115c2b283c688af124c2478901120e3bd448e87d9155a196c2748910878f1a542918f4c80cf067c22b881d00ce21341e38919079e061c2508900878f160429a89931cca21b4121c1771ec9019e22b881d033e0f3c1e981871202090c0338919098e0f1c4838ef50aea3bfc48e84670c3a15c434780b31fbe1aa21fcc14d13010f1e26383cf0b6a168c226848d1e7a21b435c81ff123a139c4888eeb0ce2199465b4067879e061c480849308f2241c1e781871202124c1fc8561079e061c480849300ce15ec0de85890f561c5c3368d0b09e1019e40583c7123a124c73787ab0f5a361c3ba87a90d1e17ec2fc852b037a1f6413886790cba13e40334479879e0f4c77a84bf123a16241fc87ab0af21c5c23380b319e1090e22b881d033e090c23c44a3898e07fc2734243879e061c4808243123212862498eaf09371ea469c8dce84870d3c1e783d30b6216d400c85a3098e1ae40ff84e7123a19c414189110cca15a41218c47120e09dc2ba8de908cd11e679e886c88df161c106446d8d1e0f3c0de85711aae24443568f01028a196c5dd8e8c88bb1a9c6758e7088af067c34a84571232125c29185651e99115e08283cf00160f4c00c84490d7210ec211c57509761194211846688930f3c1e885330982106a21dc907017a124448e83cf120208d41ff8910884718d4068441780e201bc446440f817638721fcc9110abe06f40a687230b110fae00c801303f205dc07e81f284b3038412c4363820a113421b856f1ad202f406986fd16e61d221afc52b1b7637fc375419f881e0d7c42a819f12120fe437883eb10e60d8c39e43eb882e24fc2078577087623b41fc86fd0fba0d7c42a819f12120f3c19b852b0cfe196c78083ea87f3103c20b893f0aee067c4848d39084621cc1fc843b8d320ed2211cd1306be21540cf86c31211105e1af8855033e2424211893708761fd43cb84168877108c49b85691b7d108e1e7840f1e02196c211835f10aa1854295831a88470d7c42a819f066e242220bc3370e5d103e0cf8909081e24fc1af88551276149466a440f86be215449d8d9b0f5234e4207836d11d9103e0cf8f1112110ff6106829c87d739a449b435f86be24fc1f586b912750d7e1f5893b06be081441183fd10e6067c48483cf07a615c46bc86a3059a02f445a892b081b12ec2ba863508c90d7e20688cf07fa21cc1f5893b033e24246f7871310123c4c1af440d833e24241fe887307160fac49d8535110a12a449b814518b20d7a1fec3eb127614d41fe88cf081a24dc0cf890903f61c244768f1110021c5c2b589c5095110361f5893b07fa233c0fd888487fb0fac49d85810a6a05dc1838f6487d7067c4848d810f5234e41f583f99e2223b21f5c19f121236043d687970f5234e429183cf06da24fc1f5887307fa233c1958f730e5e0fe21fec01900261c246fc81f701f90fae49f819f1f1e24221dac585038a29d20cfc367033d081e2b98efc833f23b410388cf076a24fc2b8819f10e60e3c632893b07fa2154206814502ba0faa206c8ed076a24fc10388cf033e21cc632893b079e1ab449b836f0cca32f445a43fd86c617ca0cfc3b5127e23b41fe8855068e05dc0fc8247126e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c06888d110820cdc23a40d186ee0cac23a8dd310ad032e430894911be24a4265816b0c820fec3b288030d6901ae1ee858502ee01ac06585351c5a3d92065c3dd00d63c3c0bb802d0b0a067c1e984d31232032c38485c511b23d941bb832b0a2e14c429b84330c822504492880508ea1e0c4a5817304e1032e01683dd00d63c3c48c819f07a6134c0fb882d057a00b41ee81f700d63c3c48c801900261a244d380d111b101ae1ee802d000e23d400381770b0a14d406581fb033e16d42d586770d721edc47e820711d623c403585990916131c260881b11d20a0c11a406b9a9e0ddc536402d87ba1614003819f079e0f4c2da85ab0a46126c0168f0f02ee07e425588e90a6e032c1218553036a19dc1a1806b035a206c0a284971832332c47580b3096e119a255c369033d00b60038367033e00b41b488e8860705ac3c941e39ace0c0c275402d86ce001c0cf8849095600b447e81e31b3500b64248077005a23c203bc523029a01da255c0070956001c47886650d7623f2255c65b1092148c1e7852f09d213bc6b388eb028a154c6cd87ad0f2e361c21888c71aa207f41fb881a8937001c23688e708ae067a23cc389105111b62c3836d0d81115e6c087a91a7210ce32083890d6910c666187eb032d0f7621983dd10ee001c434819f06da21fc22b83cf0d1210c46f0445788ae11b435d886c88db196c2918d810f5a1e5c33f833510ce33141b4886e88af196c43f86891bc110ce1ee88770a46001c434819f106e0db443f85630866078c2c544538c823392219c3cf07a6122c24b848f09262054438886f030e366c43387ab0672380c43a84e90f3a31dc32d81450c3a1aaa218c665070621d21eec3dd0d7221fa1eec6bf10da0f3c1ee8f01040e196c41b852b066e0fae18d861487bb1afc436887507b30e24536415582aa205a1d1c58107a6134c2bb8ef286c706dc0ef42bd92963c340128930850702f447542719e1a24c212dc09119f907861c381e083c7171c3d44167828a10c2081c0e90f1903b60b381b7158d03ae00c801301a303f46fc40678aca175201bc6651281001e003825b006e019c0cf800b003203ac0768931020603440f186bb1295078e08180b3105a21640de83d31aae33c44a0870308da1b8c49280e319d1040e0de8859079e0f4c6f2894b1aae25042bc84670ca22bda076c03704b603ac41681bd000e2164033819f0016006422684370ade02f424880d3020603b44a5802d12821a5426583dd1751040e41688590016004c04c84c9124a01c45c840ed8d2a06f46cb836f117903ae12d8037037a001c42c8067069e067c0f1894b0d1e15c46ab894101d621dc0b383931dae1c2c38b8cf1016603b44988437020503b61e783d301d903ae0de894b0ae21a3c1e781fd072a0884400871719d603ac67886a91262114c21b8b810f29078e12d8037033e3bd449883950d2a10dc0de81e312823cac4008dce83c700b4130892481db15e478140eb8e2e06f41e783d3097e074c059873108ce18742bc8ceb0e2e06f40e8814d1b86252201bc19f0aca126c70d402d8a5e15ec1e78b9e800f001c016819f006e3be42b28e5105e221ba01bc19f00ce00b400385651df20d3c2d880190b560a0c3238037074a0dbc1ca864105e2328c13b88b0806f05dc2c28f650a62067c0168ef9000e159401b88cd12460e341e3824d09160e8c60e8928806f124c1e3400780ce00b412d819f01da001c43b88d902e20e3c77c89250a4e080c01b893101d625045398877079e252c1ec8b6e806f3bd415e8037129503b612d819f00ce00b4003887704061aec1cb894b049a22144a040078406001c1d28d4f0d76252c77e8395006f09344a0400791b20e340bb85851df224941e78f650d2a373c1308531100224c44a08ddf1dea0c241268dcd000d00b612d802d105a0064009803701fa019c0fc8177069e067c2d880190b56004c0f982830c8e0e94071824104e100de12d802d105a067c6fe8876805b00b4033819f006e078c24b85230aca162c3d48d1301da1aec438887f057a2ab443a41e3806e078c03381f9069e067c2d880190b56004c1d280e304820a0c07e864704e32fe45fd82b9180d078e1f58066806f019c72888150aca1e9422b8818805b096c0cf802d006e15847264037806e20b2016c02d0a6e078c23c881483c700b429b825b03c611e443b41e3833e148c7a887ab0e2e12aa016c44d04b6019c0cf8019002613240f181f901f609c440a886f10ee02f4248852719de00b443f843310e909c60058019089a034c271849101c202f45e141e3889a096c264819f079e0064009836303c6076407d84c3105a207c2478dae83c7067c033825b06c6147426586bb0d2a078c41681bd04e1078e34a84d9089a15fc2b3851d099610dc1a784d30922078c2c2869f036a152c1388707129602f46784363889a096c2648067033e002c00c84b90a6213cc77e86950a9a154c12181bd06c62052279c19f0032004c0ec80fb0986138e728882c898712442cf44b98016006422680d312820b8c2478bd28867096c0cf83cf0a6215ec275814508f22054248843288f3019c2c281771eca115e1d283ea886706f443b80bd1995096e35f80668487354412141e3902a21bc12d887e820707640cf85b10032004c141810301d2078c385870f0f2a1e0c27b8b7716f2) (ReplayFast.packedGroup 6 0x1a3c0b881450386196c32e866302921f7437886fd0fde1aa402c870b0e1a377c39c8cd106a60b4c16a860f014a271c1988401177e052c6788311014608a6024814f8bc200c20a4cd130e7e3b5c66889c705a602961a38531045101362b8838f037e1a3c0b884cb0a3a19944c08e9308ba13940a781490fde1fe416b8d130e7e22a43c9877f1b460d4c30980a5009a177c26e85bf0061112e63283c394fa393c53b4229860a0dbc0834005800a0f0c1148208887702ec703442f869617c40d9428d852a320c64e828d17dd109e16483811c29107e164838914cd0e6620f838d073228ea20fced314690f361bc83cc882f0d246f143ff99e62dfa1fec00117ae31141468c2a87d719bc6b743e7837a15c47e08e9287cb144c002845487bb02cc6db43db84720c8a192c2b306490f3e2e685cb1acd045e08b8b34879b0cac6e341398272009c1e68216879305dc0fd81ee87470d040d743518a16143476242fb866e0cac4e542e786d6003a16ec14d13e10af605e82e2853f13fc2804295852a0a4c14b828918f50a5614a8be1050e2fa214ac28b052a2f72141c3350656285a011c48300460a0a14ec8d700610a0e2c1850908fe156a138cd3919c909963328fa884b3148c50041978a56065a070c56d01c107660ec846e84af080c71d42558a3e1cb2128c52d084d093e28f884684971a8414e40b18162112a124ccdf000d091616482c5001d090e27d82dc846b3c8c7f040038792000a111c579083d07c60498ce683cf0e2c7d541e197fa02b461c41cb94ca11ea0e1cbb300b1067e24e8c2482ab06dc7ee412982ee04a430f40338066144a096c69b05cd041e17f8e5c81f70a7c06a40ed852a0a5c5e440eb8af20f92039c0eb00e630a4125824f190103ae07581cb04a2095464940eb98e631c412b8c7480e70914124807281d316142ad850d03dd01ae056806a81c3124422c40d18a6e02340d5406b83e2070c13d401d94a200663328a4c801707fc25e8f1a800f067c00e806b036e001c0058d810f52344c00c8013123900660cf801d0fe6002a009c0e91f85002e00e806b000e06dc005801300322474430833701a23f5c4a440d190c214ac1e786ad028a398a00cc00700160064426819f003a03b401bc71310123dba00cc01d00d6002c00c8fb51a8a0cdc2174019803a01ac003800b00260f3c780865b1a89004e0ec83fd1231002e00e806b000e0f3c00589191296351432d8383006d002e0cf801d00d6001c0ec85b50032168c00982070ce2399407d800b123a244440e866501c230242cb8c0f0922105c483400b9cca081c00583511f6220d2005ce65040e002c2b8845f01a23ec449740d19cca105a005c41701c2002c00c80d301a224d424880bd0b2e2f0a068c00b0032034c41a82591269001e1b3800681971a246cb4037806e252a035c6b900d600740cf80cb0d763bd448c89070a4610dc2478f510f52067407483e70f45032e00e81b70d7201ac0ec819f079e0f4c00c801301f61aec48c881d041e032c291856501c2125c6008c030afa3794481858b0ca602cc48087b3180a1b9448940cb9232241c40e8523025901ae00e81b7033e0074016c10319a610ca003c02d0d76001c0cf801d005a23f435f87f311e900b600e81d9000e067c473802d00da01ac2c08e650b26212403d86870ef101ae473845711e900b600388e7003a067c40d802d11ea125c0f0402d9036239c0db80e10716077c38986b91012088447e401d800e007401688f50d720074003806b005a23d442488fd01a223c413280ca81a30f3c003802d003a0ffc47a40cb8d7e239a00ec36d003a00b4035885907ba252c06589410cca0534699879119ee1b543ef8e1f123203440fe8e4301d62362068c14d0cca34cc3c886d519ee1f7c70f89190a560f3c1e887091b3e2364283816306623a1411181990bee329c49240cb805a01ac00e80cb11b20d9c42c894b1ba62462065c01d005a252c03588590a560f740cf87091bf2036c06581fd12320cdc08380d10cb60faa083c859066e05141c481da81a30f3c27784f10a5e15e4492893107f6123421b84770f021c5c6758e2106d622f2065c0eb07b900761ee80190026007438482431bf1007600e83dd00d6032c35f884d11960cc425040cb833e0f7403581c501a2141c0f3801d0f6e0064009843b019603f436c40cb8016004c04c801901a62134483881d1772240200ec19f07ba01ac068850703ce07141d1819f079e002c2d885b5003a16ac2d186470196131c273867102c219046338c6f182e136c42b89491ba62342065c5ab0b62191c3db8235033e0f3c0058019002610ec06980fd0132032c3568f010ae6139c0f182fb0ca6166c7a381551739032e14183770016004c04c89ff0c82032c5ec8c0717420af4083880e83cf058c0e283a303fe079c13882838506218442082cf8656360a141c283057b0cdc29583cf1ba609941f58f7711a10a0e0058013106a237c1c2843b01322dac4944271840207141d183cf109a24744658331172e244435683db1e01090e0ff80fc846b0cdc195884081a30f740e283a300d616147b285170a6614b406882351b3e331c426891d119624441bb82ce846b07fc100881d109a24744658911120201c40b58e7c81a30f742c28f650b2a0f742c28f650a5a14cc28b81c5074601ac0cf8cc706ee)) (q (ReplayFast.packedGroup 6 0x564042413f8d7e133203dc44d03b20c6407c807b047a0b8a03dc1f9074a353c6a8855902ee07cc1a18d5300f6187c09f808505da3d52090c121100103e635d80f9148211b435f8b2c81f31afc22681d9078e03e417180bd19e21bf438b853b0f561b7c52f40f981f20f1e2558b6681f30c6422681d90ade10dc72880f914a612641e3443794be3d244008ceb1e9613221aac35519e108d6113823486331afc18c437d81be0b8a065c1b70195067e21b86411d7620041be880481d302f40cf40b1816203a227bc829056a339218cc367063113ce67587171c4113ae0a88acd03d10c6618c84eb0d762cba275c4eb089a07642b086f689df06f47b644eb86321aec5b344e59d322ba218cc4e5089a076418c89ed1b361eac67586891aee0dbc56044e59bea0c6622681d9165a0c6426444e39ad213567a186fc89a7144c03241cb9b9e190407181ca889b1afc22640df836e00de01b80de889b113405b84d306ce2cb2269c6bf089a02dc266cddb09930dbc5704225872e3d2429d822510021bf43f78ddf02711316035800080b309dc02c43dd8c3a0f72261c0bb059a2bf225cc61b054512ae7288a608937349415143c384ee0f0a243c1bd1fb902de6fa80b6842f170434781bd1b7a33441a9821704f21c7a1c6c56517fe27e21bdc38d1b9907960fb870881af18f40b840b781ae02dc0ec8487162a0dec5208dc915d236043d48d3902ee23c44778389044210cc35a86b1165e2c9c31c86870afa12942018269154a0d0428181e5027d121e1bd8a4103f205dc47888ef090e0d0c1d28d5102fa118c0f9813f0a0a0c8c02b87c5093603f46f380cd05b1126e0fc8177074a07cc1a18d51027e141419180570f8a155c252864505ca1962243cae90a461aec74c8b2e86f7121c58a8387036e15946c08d590f521eac18e8d130e2e0dec54444878d7611b64ac8b2e81af035c236447f8c5218b21d0c2c9071222b21bdc33b06c60b8c06d808f036e35ac5de42f3858622b206bc1d9016e0bcc1a183a11e1e0dec35d8a6105be37cc34480d7099a3f521b2c36505c50dee17983a11b0211fc1018d81073e1ea47b18a6b056e3132179cf0f05e628dc29186bb1d322982179c5650d760bcc4ac8b0a85e7148c17942af8712371a05bc37b016e0abc58a84871c162cba243cb15066e0e246c087b30eaa3e241b98ac0855f02dc2364117969a114c5a240b786f602dc0ec86bb06ce121c5978d9b0f5234e467288290c720ad432082bf164e262415782e3022e2c6a243c367090e0dea06bc6390c82035c52e4487972629021bdc9ed06f627e423cc36d08f2284223fc7a91f420b8a1bdc36713d902de1bd8487093602dc23f8ae8816f02dc6cd87b30eaa2bd419b83bf05860dac55a44a1818e390205bc0b700d22d3224dc48706ce2cbc05b8ae8890f28442c385e91d32277a1bdc6bb06f6121c1b68ae8890f0db423fc06916290dee1b689ec84cf02ec0e641d984ce2c840ec8df516b9099e1338367167d099e0ec8b5d06da11e45af420186f604e20ecc6b916be076452b8267040211fc59f4267890e07641338a56891f150467c41d983b2121e35f8b3e890707dc22f41d9876207645028e6505c61ae420f8b5e83b30cdc0c483b109062d740ec848580da189417144838d720e245af8dd10e2620247c7426784ce1ae45af4267883e099c171413999a23a4c746813919e1099e13386390c82117c5ac447f883e0b8c13384b10c822d6223bc0bb0221099e344847716ba11fc50282670a6a07fc1638aa10553023c1a4840484cf1a2423b8b5d03fe11fc50282a90d6620243aa892f125a099a23fc1ff1b5a2bfc3848d7b164111de3448477140a366c3d48d3907121aca23bc1f710520aa61bb837f0b8a2c82133c26705520efa18cc1bd0d1e365a18bc3a50c3d017618b831900b9078e69381e288eb01046d941ab8a6a07ec0bb81aa87e315d41f8446f89e214e2233c3d3099e04ca22fc0f30966121c30b85571a05116629881a517050d2e101834b09a901ee00383d30b0603cc03d40798092178403c4457978a2e340c88bea87a70f4c22b43d187a20f4c241800688af0f4422a8006802f005c76f43cd872a0f3222ac4b30909112e2628e18879b0e7c521428b9aa62624003861e850f0a1c14543c38002311214cc0a901db0a640768c2b05262f5a14ccc2315222f32147c277051d0a5607985e4851b0a5414640af84f602b405781ec847f1a5413b8395047e37da147c395187d0a36146828f05322662147cbdf051e2f9a145c28b18fd0e3e2f3860886ab14ec37e428b99560a3c64d41bf852e322202cc1bf0f9a0162143c28b19160a1c650428b851631e216ac3910499070e1ca824c810b080c04281b28283038c0a041718b82273a0a4c39b105102963668e92809b01345108a19037a158c3478a17029226b455683cd1faa1f6450f8a1b0f521eac32d853102ba1cfc38b8ceb014a35c467886a9143a02cc060861d06aa027a0a4c16b037a158c347886310ca3f543ec83310f521eac3d6865d0cc6363439a873f0e2e33ac3cb8d87028e052c67886a9177e10041c683530622028c3078228809b0f0c0268975151501361e1844b1b1e2a5c2b88893112e0e3c0268aab029217cc4e3815d0386196c02c80a50e160b4c0904149912e224c0268aab1b1e2a5c2b8838f037e) (ReplayFast.packedGroup 6 0x105c6a9443d87520f220f8c14503e110de17682ef1b310fb633783ec833719040cd8432884f2e94212cd39190d108e1028dc4882f0bdc20b40eb82be03aa20bc2f91b310c661f3849106310ffe2b881b707163514344865b1b3205142e443e58ae203043528f6c838f12f42b984d108820fc47bd81c709422fcc1d943dd8ae21c5c675826f0e550ca605e81cd0e2e0ca20c5c64103150f1e25f8d1e871b15bc06082c315f9029e21a80a703a50de60af8d6e86cb06f42b8868f19e20d7e1a983dd0d510d161638a1e84771a7411d85b8847b0b8c11e80b68687188c0608d971aee151c744415b82b603aa199cb25004a2caa194c74d04690c6632d85ce862b3e140e6430f8ae23452184c0bd0dbe08f43d585470eea32ea182c69d0d8d0ba66e68c5f09dd09ae1ea826a85af146c24682e8859f191c11880c10c822f920b3c167022107ae01782cd03d509be0a281cc827315d409c4267866601bc70887bc83e300bc0dd8e3710a1067e0cf808f05ca34f43e98132830f08140bb8d430962001c133401b811e07c40c38607003509ae21a846484cf379c00f81590355098e2be8aa484c30b0c0d442438cb60e245b840d7892a0fec5c7847b1f1a10f406b407d89b601f20f4c38515fa07a41dd42358712356a119c433134906a60d48432845f0ffc0e6421f81661cc210dc0f31c1d08661db86190865085e2a48e2e8427130c01741eb870a00bc1dd84c303d31d2c2a48d9c8377099c01741b99d763dc440041a78436086413541a19a6a13820cfc349046905ce0ac84168147053428f8381014505862b58d3f172a095200dc4d70341002610f8009003608640b0830482a303cc3ea40a386521bd43754079802a03dc00f404380f2010c05189b700f6054450886b9041a283c6a0836482a303e44f6838714ce0b0c7ca40f9870e210a051c04300f201ec051820d01f20e242128a5e81f30cdc24240a3808601e435c83370712382c5348a6080f3028c021807901f211e450740f981f2067a0a5c8510e961d3469c87170d62152429e81d281f30b3c07c89de8127024c36984d704dd01e603c836d014501e602180a300f201ec36040798d7201e41718389059214ac19b83bd0e961d3c69c8797083e250c4a38d110d6a1ac433f809b8b7a18ec31f86910135039e164852b066e0e040b580e7077a109c687874b0e9e1cd43cb8d8706223cbc3758151046616f40f48e6c80f304142588e55034e076403c8e0b161501e62958337070205ac6e98b630c82104c2198803100a1e5c6c387390f0619fc37584010622385c0b985bd029601e20d3ce55096207fc25a87b70a0e331c785837701b6069c4128b0a834f14ac0b58dd316c62d54320843307f633e474b8802827312ec48b40a3808601ec05189ed071a283c09c819f8d72284209cc0a313da1a541c48f111002377c6758717134e04e20cbc0cf061212d424d40a3866e0e240cb8d630145065e35c8389104a07aa021c04300f627e4526839f1c4e37445a587131012088435c8b4c822f038c2958dc1092a0fec378819d1cb60c0a021c07b13f2010c5a58d9b1bea1ea458a8d3906da045a0c8cd9b0f5a361c3cb87a91a721cd4295839b02d60cc438a8bbf032e1ac41878f190cae16f40a386930485045e03d8b4b13f214ac5a681171d322bd43848df901e60842021c07b13f2067c35c81c5069e01ec5a6804305c6084c57a8df901b609841178b370322076417380bd0d120b142798d770c4620043fb8ce50e420aec14d4191969a1a24487890b122224342ba81a7168a045c32088011006201438b8ceb0f2e1e0c37182e70ae214ac1428fdd0176085c35486a7039a151c0dc81bb0b82188432e819108fa2b442ef8682845f0d3c5a6804305c6084c57a8df901b60e9c0c18071045e045c672863904d207646bf82630dc109a625782df088209a4322850f1fb637ca130c07b069e2d34171821315ea37e41d381c5044220041178b3704c20764131c4f305cd0986171807b122224342ba81a705ce0a1416280bb07ca2fb2117c8050dc637e406d807106d6085e007824508ed084e344852b073605ac198822109d6395c40187971b0e1ce433f8dc1032e0c4418786631cda08cc0f4c7a10e65010e5a68689038a14ac0ff84b11caa2d1408b8af50c822004401839b02d60cc467587391c2e395c1888a950bee08bc0f481d904c635dc59b80430126108a0f4c4b50f6e2cdc28383fb03da375c06d848e833f01ec4fc86b9162a1a541ca81bd169a15c43a08221001e200440187171bbe33ac39c83531aaa1aa413a865d0cc618740f483070306067c1718d6903a2051c10b419f89622d140cf8b3704c2076418480cf0935067e0ff8c61096a154c0ec81ed01b6067a0f4cb1504f2003c1ca890f12160ea457a816b066207a43fe8311152a178415282270bde31fc38d821283d735ec597418b81c611ea0a7ccaf031635b202fc1f71e46140c7cd8345011e05ec6a182e502a6187c741801f062a03bc02f413f837a074a051cd7b165901260b58571066e06f434781eb06f20d7c39b874b0e9a1d3c0a5814705ae1cd439f871719d61e5c6c3831106a633c474986a9177e100402480a30cc6183c0a740f99caa107c171407b86ce1aec09f8b2f0d7e2cb429184e5027e0c6407c86bf165a07e46a881b500f504fe6fa813e810b))) (q (q (ReplayFast.packedGroup 6 0x15d4552401b83c6073c10285350ae2008c26385990aa6006c4c980c507920ddc536822110121d5418e859d132622447678186818b0f6450f8389066a0b1c730401b898e14d410285990aa63af41d8801b07520f245198a6d044228dc404832b033e1d54062401b87b2131c1028ebd0a6a1a241c482211002202467587551596187400d8a370656067c062c345076d006e2638535040a16642a9854f1d7a160425889770b3a0e2414b83b702ee3d9416381c90036112c7028891028603120e4c29702ee0e240e48254852f0cd419581df14f509561db82c70caa17dc72b852703be2a6a0e4c4810a2a17b40e4867683c7008c20f83d905c5073e01183d9008505a61b5802e814725740518984800727c447b800282cb278c46d8002829f01840d54003866e05342b5851d1c1a0efc0b281690e9a1d3c394871719ee361c7538667039a056c0c984190005012e1c5814e8093051419440238d72008c02588850091012e0f1802309ce073c02584c712ba35ec4c641e3804601244428e09066e0cd419380230096139c2968573098e1edc32984c1129e11d40f183de825307dc094423387a23892063c0c7078d077e0fb82a8823b0474289410785fa041a042c347010900ce08d803282b715ac12a41378a62056a061c6890ae20e2c110880119d61aa411981b70aaa13e43ca84511af2201c38881df02121c5c0e88027052e02843bc813714da030a0c7c527031d0a0e295843084cf15b435242338ae21a8a10bc52b060506ee1cb878882ab15c40aa40498046139c2638217039e012c011895f1b1e25a44b08811102601240dd8266842f008c2b9821702ee369c273852d0f6e13040ae88fe842f012c01184e7042e0cac19b8232842f008c27384c7039e012c23681cf0096085c2b9852d089a0e0471e8e58842f255423c8952839f008c0e788850046073c384804b09ce085c19b84c704cf2574125894c842f008c0e787091c12085a0e7c04b00460ec40e7832b066e099c4af806d05063ca44d84267866e0cac1938267050305dc123426789ce08ce2638952839f38240e782330846012c23b42339c12073c10bc04b0046139c2638969064a25720e7c04b0046139c29681cf0b8a25dc1bb80db0f6e131c26084af1342266c71c89a4839f012c01184e70ae614b426384af130a257471e8803046506ee011804b09ce15cc263895f061e196c6c9404b8046139c2b9852d0f6e13040258d9302ba0be412881b2820b364c17c82468097008c082841f0a5a1edc27386510ae613040f1804b06d612bc0dd8337039d06ee23d8d7b0665012e01780d501d9008e025842303f6085c0dd89690046081e07c898c8047012c0a1821703f6108c0dd8969036e20c42b98d930cd619bc0ae82070a5a00b44d284af1b1e26140bd83a303e210243f6869d0b72190c22380231c49090e0318a8c83773efc025821703f606ec0318a448377012c0ae86ad0ae6364c32d821703f6090c43d85731b2619ac337815d040e14b4193832b066a28e4511817b07461d1c0b9890503762e0a121c2c9071221f443c83d51a1e0ef4293874b0e9a1d3c52a8d390e2e1dd43cb83e30d621ad433e8a5b0a9214f42a28691017a3db43e7845a842f012c2b885730486364a0f8c5731b2619ac337815d0a5a1604268817b06820b7c20b83a319ea08ec3f68053076506ee16f85730a5a160426883b3047203fc182805d1eb9012e1ff804b037607c419b83251af629120f8c9f101f226ea0ddc04b07fe07fc0e78d7b03e22bb44c6852b066e0e241648d110376343c1de85f70cb61d3c6cc8d87028a099c0c98a8d00c20cfc77641f180960ffc0ff81cf1af6039c4c641cf93e2018c4ae409b8f3a0c04274404b87fe073c0258337064a21f443c84d907120ee43a5874f1a721e5c75386b50d62026c6a6404b839e012c1c483370ae614b46d281db0d0e05141da83eb090906ee19b83bf0e9a1d3c38b8797037612b46a6404b83fe073c295833707fe0ec402588dd130a237c164838919c6343c1de8b070cb61d2c3a681c71b3234e438b8b03028a085c358404b839e15cc2968e3d0e9e200c69b8543070a1ad419b83bd02d614ac18e84330c7e0ac4188873b0e6a0a043b187dd0802012c7978d4d082a16f41e541cf87fe073c4dd838b036e0ec4430885d005a28340e38a0906d60e3401741eb870a0cac31581ea839f0ffc0ff895d10c215cc2968389039e0cac4f1848507d60dac0f841cf87fe0e240ff895d05920714430885d10b6217c67183bd141a1d2c3a6874f01fe34e438b87750f2e282435886b50ade02f42a485450d22073c7ee81450d5a36641ea865b08b61f3c33e43ff9c1611f424c83ff084a26ca24cc47d03fe126218cc0bd0631126634483890d6220044048d490eaa08d44aa448f8592254a1f2c62307c908e616f833f021608e411b83b3060911f6705847c891b02cc1ee4485838a15cc296858109a20b7c0c183a7082e08ec1f4c69b07d111f623e83ff0712299c161836b135d11f60ff841f0712299c161836b12a111ee66d89f0864b14ac0db8f5f0716196c4d48a28838f03fc2ac81c5038e082a11dc23b0cea0c92236c95d130a11b44c6444d92a625f419b844c874705ec1d144799a921d346dd447792d2363c4c24425884a3c42236c5730a5a38f43a78dba889b35243a68dea882f) (ReplayFast.packedGroup 6 0xd040848129071200d40fb8885027e01240fb81771a8604240b2801100bd04fe00380f307a5012600183b11c62000c20681f702ee350c09d8801101233dc3aa831d16022aac54e81b3009205145bf8aa2806b000c01780a3022204a4183897913163c444008ceb1bbe1c5c0018035027d04a60f2836b12f104461d881110752028c0bb814f03ee350c0f9817d01de03cc00381651dba0ec41d48003071205dc0fb81f301e6001c69881b502fa350c09d880110121d5418e889515162c0455381290d2a01245558f711545053e00189831b96262a088c143038a05dc0a781f71a86086c2ce8007022205961a4808f05ca069c00f411180060e2405183b106d6391404f81111379053e051800313060cac4bc8d83027f0dcc4d5413b9e221ad4219863908be2ca2088cd39086608845b2821b1355028e00180a306da018c1b98ac28213054c073c2e10245039616482351e6e2bf2051c0a30006018c1b5841f1661034e1b980248147107c01540938176059c0e6405b8af2364a025c69704f20d4a017c0030762016c017804b041a35044dc89af1b021ecc3aa8081871225aa025c00300960e2404082f31bb627ba040c05b0006275c53789cc809700bc001834f010237e407980930096282c1c482608127016c001804b13ad02061c4808105e60e24017800315620b0c1db874b1a721ad435884330c721524505838d01e6100c50340818712016c00189d7107e20ec4e582fb04b2148c6c084711ee628542de87a90e6a34e435a86b10c7618fc1588691027500be0498d810f661d54017805b010225344a8838b12d502066c087b30eaa028c6c087a91a260202049c02f0006016c4eb895b137202ec16681b707162bf4428853d15f500be02d80930aca36045ff87b30eaa00bc4e6895501470e24428402f805e024e00183b10422016c4eb895b01760b3417a89ef0e122ac44f08d230a7a07a2040c05b1cbe26ba02dc36b00b615945ff838910520dcc4f8405b86d6000c4f78f1106fe336c40083350e2e377c67589c7044e0d941b98a12809736043d48d39071210cc414836d141900be00183b104221c241c48d810f661d542b2802e8093033c16c40358eb20802018c15f0af21b22017c5230c220ee4195848e804b000c7d74023871606dc34a81bb05ea1c5c6ef813f05120d4a010c56b0037006c17a40179e1610d406d8cf880071ae401183b10006030c1c580171cca010c0ba802101f227c2010c003018600c400183b1002e39941c58023008605d406181b7005a28341b5802b071a012c50440178006030c00b8035040d006e01281ba802f006c19a8003071601240ba8017018606dc010895d12e214d40bd8143005a05cc4d2802f0e9625ac0b4402f90620e2c7b18a6b0c72036c25782328043000c1c581b7009215ac061802e8037000c0618cdb00363e5c4c6401b80060e2c0248175018606dc00d895d105e20cc4188143005a2694257802100630b0c0b44021871622047d283bd02da05bc32f86670e963d8c53586390c7e18ec06d80e500620084119404980460b8c01acfbf0005006e7cb8002802f000c1c580c300460ec400d8e65002d00963ab8717021204fa00dc003018606dc00d8c271309006e6c78002802f010c0ba8d8f13c500560e084668007000c00a82051d7a14d400d8023098e166400b8a6114b614740cf8a23066a00940bd8341095237b40a28a550bfa18345bf40258036000c00a82050a6a131c2cc80171d7a067c51182c70a9e0e242c083b1075a28e402d82311921005e2a982051d7a14d4011817709620f242ce81ed000e036c00b83411d8210345388061124e24cc49e82d71289005e2588ebd0a6a0ec41d481df02863b341b58187005616b42d98933127a237444d8017059d005600d8003004a00544b48063148a008c5308389046a15ac3a58d390d621524017c36b0425005629a81fb0f6e07ec716817b0a6a008c00a8327066a06c40d681450d9600d40318333048623e447e8080802b05ec66d898d164a0ccc1a084a9017a00540ac80d3179d0096001801b004a25a451c806303d60dac52240258a6a07ec3db8177071200bc66d83b91a5200943a68549131a0604592402f864e0cac0d6898500922c0a012ce790762351c29a81fb0f6e009428e838900460ee40ed8d290e961d343a781450a9234e438b8797035610cc35a867f009e18e426d802f095e16642a880450c8a1c941208c3506b20ae4620402f934a35a45ad402581b614d42c081771eca07ec1c4802305c62c2c0ec89450592018c19580bd004a0ef45978b630ea2050c3718079022205640a740038006006c0498389098e008c021856b099603144dd8e55096227c450681bd0d2a3c4411f81b9100200bc50487950aea18d4067889c81270e2400180230086147400d80c51376278c25881ff0656283420984330bee20243aa831d076e2724161802f044e024c501819b141218d4067819706d6186c09c40038146006c1c48023008603144ae8003137503160a6833703b5000e0c183890046010c1648063046a06a4001874b0e9a37e41d38d390e2e1ac435a8e130a9218e40a68d69141a09a450440a38046010c00d80a30592018c062816501ce26ea062c023008615ac1c482c900c608d40d4816500061d2c4d380e703d2071469c8687141a02f435a8a090c72)) (q (ReplayFast.packedGroup 6 0x291c5268a490d120312122cb1116662cf41fd83950281090e1228bac848312545a441e9873e07a20cbc19703d108d60678138818b03140e741a18a3a19942b481a0846732d414642318cb6004a115c42d167508964b789570eda263a109c213132d0866340820f0441084e5288b431f4206dc18641df83be2bd2107c6891002201c6758711039e29346f78af4840308045784207932208062b8834283d70c4c4cb41e993fa29b44fc41e394a23cf458c41ab8a6a06ac17b840483631a2433281cf01461fbc0d8827083bf199405141db932e258c1cf80130cb6199472582e2839f15a45e341bb8d1206ec05d83dd10020884229839b15e507264fe89dd01761a241cd8221002620041ee813a8383265c4ab81bf1bf225fc198839b044234ac40182e30a5a15cc71e41bf92ae082c27381bb880e010a0dcc0d3169106a62fe81a9067227ca0d8c641149506a659b8e771675069e28e8174833f265c344857106d62f1c4c38c8705c5046e08d85d2830b0614190419b8cca01ea0cbc39713c9062e05d80c11341060617f82fd0db900a668c846508d600fc1fa85a1005105d6344844882e7060c057416f80da28ea0b6c0030ade15c45a140cb80062d340ec80cb149905a60368a5082cf1f945a141659daa29220b1c16314360cbc51a401b9236247473c897703f605dc1bb807900362d220b1c6891cea29320a7c1bd0ae22e941c888010e2e377c675835f03a9052e265815b04d6152a09dc66513f104be1f38665000608945264121974a0e4409040e58a6a0392094cb150cca2c62052c00314a228ec0528a348223000c5288a3b149a0b5451a41038ae217d207cc6ad0a5a15cc1f940e582ee36d201bcb43006e2642071c293037d03761188be281a70e7c6288102818b3a1c13240c3833a062a031c0bb00c6074a051c4df02a9020600180bb0182264203ac62304cd00f61cf803c80df1a246cc872b0cb60c6a034c39d1b09018e7d086fc80bf14ec643404993ba39944bf4035837a13540e8402f805e25bc03a898e805f01c40378a8e804f05ac1988311054a3292011cf43190d00865d28e3d1005006e320849101c62dea009c57116e1000e0098d210036000c011836d0041000e001802300260cdc7048a628047008c6c087b30eaa004c19b8e29004d00b633a83da804f04446c087b30eaa1ea469c80d3002614ac19b8d0d00d20e2421987bd155e285435a8abf013e0b2431c82ab056e0cfc4b9829501e609fc6054023802604a46bd80230586004c19b800307120ee43a787970e9634e429581891c12012405186b5018a076c33f8b31165218e402181450cb612cc07984890af6140c6b740218026000c010402381a6004c0018d7b158500866bd8a4280370374009c023005e009c1a4802506e600b4047836d003636043d48d13070e0d8c06d87b30eaa25ac0db80130f561c5c2b2802f17fe357455f8639004100b600d81b71b021ea4689838706e61ecc3aa896b06760db47288972804f008c00d8d81070e1ecc3aa896b14f2034c04f4023803636046ca801b1b021ecc3aa8035004602041c48a2710520dcc52240238712006c414836d003636043d9875501020392010c4b30c2e04bc44486fe803704a401780270036023c09d802102f60b6c02f838b036e000c031856b004600b41c682c316522c8c6578d6d014318e45644063800603e4596405f800604a402f813b01f22b0a02fc13b02520dcc061800301f22cc2010c0f900061ed200dc02f027600d400183b1041e018c19580a10036221402f83730042052c4c582e30ad6008a0a5c38b036e000c26182cd0ad62a7c596402180062b0c4bc802115c1017e061800300be2cc40108b668037030c0018b0d15d6260c539801b0ad62c22050c03502760db40a54063806a000c1d8820f004e00bc1a4813b0716316c09483aa804f04ec0018027066a04a407c8a8a804f00bc09d80251b1e0e2c0db803500060ec466d8d2907723ce40ed84610a7a1a4c348874b0e9a1d3c0b184f502da05bc0a28d5d14d61c5c3cb875303a616f42ee80270142053c1a08165041e096c0314165895214dc031c36d00c5053e469829c8297000c7df805e8277000c01a80250252290c0de823f06e628ba094c36d0049034611586030bb5018e58e8dd91515017e1d8820f049626aa01ac02f006a0e8408882af06560cd46c087b30eaa1ea469c856517fe0e2404084330d6a18e4031805f155e2284068405f8aca2ffc08883a11b021ea469c8433055e0cd41c486b50c72018c19588290d620dcc77d898d11f2017c5764111871236043d98755105202041b680e586d600aa068c973114a017a031ca87090625b201ac02f006a018c068813f071207940fb80030586376c47980e5066a017c54540e5876e186409d40d18586028e14280030712028c6ed898b03ae052a031c17707620e2408883a900c607dc6a1813f02fa07cc07780f300060342031c11100060e240a780bb00c60394575853d134d0446001838902ee07140a1811103ee350c10d813f0b3a034606882e5003e235449c832b009103461618fa3076e01243a78aa7160a24e43cb8439003e2d440ac80d082230b0c051c1c50712000c53383bb03521d2c3a68d390e2e1ad435886390a9214f43438f6d0986267c4d58263134501261618218806b00bc00180a30222) (ReplayFast.packedGroup 6 0x3a2c4da407995de109c59b407583063c1c03c81ec8047033c08680e301a2033c00186bf0d7203b425185730302058401181c506d6003c06a802f0b2e12bc328828d06b20d84058402f89460dac007808101aa15cc296868907ba2004672863907a200bc24283cf05a21952017c08107ba1bcc3ef852d005e043c5788075040100be103897f07aa0a0a011c1610d721afc00180d101c603b406784a30046122c2608597095e19343298573030214b434480f501ee2a0c112802f017a2e6c5c58ba101f60aac5cc40f7848a264207ac52b0ae614b4344818d01ea00844bf831915e503d64c38ae7161e2c4c05e816b07f601c41ee8b690ddd008e0d580230ae614b42518689130e238c47380bd07ba200467282210c720ddc0f38b131a0203d407b8fd9056a37ec21082f908ad079e34480bd07ba200422941ab80462c420d4c5730a5a128c0c680230a5615cc2968571130e2b9c05e83311c7a06a20c6cb1100422bc20b0c6b90d7e000c06880e301da033c096c9f50946255c05e85710d120f744008221072a27941b581e7001d03b6344804302c206840e784c1029a1fe44fa89f30efe0992071c0d1019e000c35f86b9168605b408689fd01c6010c25185730302265c05e812d06d6003c06a81550b2e1944076415586d6003c25189970ae614b448e810f15f212146fc83cf05a208cc32a410f8ae614b41988e3d0e0207340a28d990cb60be46568bf1021e2faa096cb19037a13540e9410d83f606aa071c0d10d721afc001816d1686033c4fe80e316320dac00780c1038a053435c86bf123624742c0822f039a2cec38084c10a661e2c0aa815b049e2be41ea865b03061c2416f83a7085a10ac09685930c02142411d40e393fa053401a40d18492033c35c86bf07c215d425d800301a21a240b084a30a5a15c41f6810d06d61214007818d0a56084c1988e3d00de1c043fa814505fa0bdc35481cd0c3a038c1a642138976139c4bf88c9038e06ea0d4c06f0e0209ba0c6c36b001e026c29680eb0976139c42589f312ae071c29380bb13ee0f7424a83fb0fbe1da4370843b1382063432d82f905fe19ec2fb83de831b366478082fd05ee0f5466b83de821b026c1f6852d01d615c425d84d10d1215d42c083750c6a04340c1818d0a5606a43b680c90426321c69c8ce5044218e41bb86550bee0e3c22e833f0ffe196c6a982370841084e4718a810ffe08dc00f8dfb01cd032622280c9027106a60118b0e831b008c4f2410d813615c425d852d094615d40bc852b031a0cc471e802100de1c044c38b0f028a0bdc03881cd176204345d5418d80462b9a0bcc9e5084e27720b0c6890086147433285690342073c0ba87f90fea17dc3bf879709ba1cbc1ea8327085a06a40a689f30fc62702068c3e10aea246c4fe852b01a2010c251852d01d6026c4cb8b3b0eda2a640b08375163218d41138695037a008457c833f0ffe0f7c11b85f7072a37dc40088031bbe1e5c1a9867b04ea196c15180c9084105864fe809b167601c425d84e712360dac0e38241048503464fe816115f200b60c1856b029a14ac48d8575097616040a581c5074e0dac72a82df001e265c05d81cd0e02361c3c58c3109c2056c54c865b07aa0cfc0168351025a0c1423f80d0829715ac0a68375163218d434a81bd03a21c04383878b029505864fe84bb02ab05ac19884cb1c86058437886d507aa085c3f48bbf0bee104411540cf80061afc35c80cf02aa14d40d78689042615cc0bc8a490ae205740c086ad0746053c1ea836b0686003a0bcc5730a6a364c0ae865b074606340bc4213835e14d41098a49003a29342b8861503421fe40a2877f07463e9c0b183d5150a0592109c53504260e8c0a2825b03420dac065800e8427063412d41af94a239941094155826e1a240aa81af149215c40f181e986d6003c06081e7868601d603a831483c7008c51d414f946a1a241ba8a3b014a12b40a741af826e055434481b7035e0dac0078d971cfe27d20d7c05f0d123a044f2418d85ce059e0db86891b2e059a0aac043007a07a44da413793fa29445a181b703c60dac0078f6d1f061bf2067c6b90d7e000c12480cf0a6a3af42ba8155026e1a246c9815d0136196c17c82ff0746063452385710a4e11742fb85fd04e6286a0c6c17906d6003c74580a312fd05e60f38012826f04dc48d8a51132e06dc3b08d9302ba026c58c82f907462cec0d78af90a4e097c0bc8b49076603fa0aac0cf0a6a12ec12c8155003a29342b886150a3a06840ba87f90fea05143bf879707461374397816307aa0c9c54287e3148d055629a8ebd04b60dac007837d0d1214d40c481a1039e05143f787f90746063438281550091096e12d8b151d161ee457a81450745096e34481a1039e05143f783a30a76063457342599d7a29445a68997036e15ac125c76116320dac031800e819f092c2ba84bb007a095402186890a5a139c10580eb013609644358a470ae21db450d80cf038e292c2298801100633ac71e8acb0e5628d430e82fd05ee055c0638f59003d033e29685750136291c3b68a1b06ea18d40678139044e12e212cc24b1c920952124c4bb049219241e84255897600f402184e7123a246c52881e3036e071c0dc403d880e00f4528424b8976212c4fe884d136a06dc0f484e700be27940b4c1c701a627da062c06d02d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2cec380816b098214cc6c3878b15f230c40c9815b074e0b7c54c832707aa37cc20d401793fa05342b5803480171afc00480190086006c35c891b123a008c2ba801f038a0dac007802d03fe12c4630800b0f6e2d2459d837706ba141c14f83fb0c82005a016c01b00121ae435f801913fa24740118061132e02ec01680d10209007e25d8575029627f200dc0090d721afc00c89fd04aa04da00cc6bf00121ae448d8023003204041f08b43003e25dc716836b0286013c0198af9001e061c0c5899700360b140458a991d9a037200fc3e1168605b45a681fb0a6a246c48e8b19037a007c0848341095233640a283771bee201c3828f091be207aa00fcb190d2a07ec29a8af9174a20047b88b49095e16642a9843c80331afc00486b9123a29440db8e65132e007c3b08019163214f42b58069169a2be426881f106ba0d6c1f881b8803f1afc00486b9035d00660db86bf0d72092a008c33f01c6042a004c6bf0032007c008836b001e0024251803d006e00bc028403d8d7e006400f801106d6003c00485730a5a008c3f684a30d4212ec124809b07da02643b9848500aa34140e081bb039100262b880430a3a19940d08175002618540a685f706ee1fe4426877b0efe002426e89f507aa0f5c4f984c10a6610a43f8851113ee331c07081ff12ad00262ba80430cca14740e285710d4239dc0d08615064e05343f787f9001234e43bf84dd07aa04c422989f68023008c35f8019003e1a841ba803d0946004401b84370ae614b43f684d10d1215c42c080490306014429581ab00be01b435782210c720ddc02e406d8d421afc4008d3919d60f7405e819e80bf0c9c17b806e80bb0f44085831f1aa6014c1598673012e02641968f7480a3007c35f812c809306a40bc40378ae6060429680230fda130432980488023008c34484bb049218d404d809d044e008c2b9852d0fda026c04c805100aa341c3b98d0500a6004404e83ed086e00dc19f86730cea042c2dc837708861ac4235848d100100de01185730a5a1fb404e85710d7e01840bc852b00ba2b9c19882a700de17dc01b405d8ae614b426c8021190e01e44bf80c315e500f63448043039e1fbc3fc8d390efe34cc6fb89e4803f1afc01183e10202007c73c836b06ee003c536803d03b1007e1f081fb0a6a15c4344805d121a2c5448881d9037a007c084834109523c240a282e31bee02f40938800803f1a2402e8b15037a0f840ec8911121a14d42b88af5174a048440082d30e2e007c0a281a502a6075478482bc803f2c5457a8ba510061e5c488890d02ee07ec072812306922a5421c8b37011a020c00f83a908c501760e787f90fea1dfc3cb8f57028a0394193872e807b08842798800803315c435086bf0032017c0c4806d0d1200f4021805d149207a403686bf00be0624350803d03c6010a02ec4c709ce15cc29680230fda10dc26886bf10da21ac0c4858101360fb407b876d143601fc04081c70766024419f83e904720c141ae805d0cea156c22281848123008c03f852d09a21afc29580610b0228d419882a700de17dc17b82fd027a38ac1364081804601fc35f886d10d61a841ba82350192089c2ab84cf1bf605fc0a7406d9c92017e00c86a10d7e008c02f89b501223af410280ed0189017e00c86bf004639940db806d109a212c2c9808100be27940b480ce81031a2403681b70ae21a840cb813b00860dac35381030996147400787ef0ff203043a4877f13ea10d426e83d50249006635f86a1004600640c4820b007a010c29685730fda139c3db84c10ca60604024c251013a00de17b83de80331afc01b8963136a00642b98d9302ba196c356801307aa02c476840198d7e00dc3448049136a0d0429a896310da21ac2b8801901f6004c353851d034205d41bb87f9028a17dc382877f095213742cb859307aa02041b582df001e37cc7ee8429036a059409881b081031afc76840378d121afc04a836b001e06dc02486a11b2e020401b85730a5a09243db820b03e2364c1bb823081031afc04a836b001e06dc35080a30102032c332810281471afc04a836b001e1a8425d80a50146076c0df40a58cca0df204ac6bf0d420dd434486bf012a017c06f8986812b06dc04a80a516de040c4c380bd16210296350866502520b8c0ec80bd025d02560db85710aea18d404a8b6f0d4e040c58a87f90166132c09c84350f310256350866502520b8c0978dfd0166113c5a240498d7e1a84011804912c626d405280950ae6364c0ae865b0d5a0f54058c6bf06d6003c05d868910d615c4011806107ba1da4400810319ca06d41a186391492088c04d8a4b01ee12541fd8527083902563448a350ae2006407d816300261a9c265851d1cee05d404a87ef0ff20c2c07a80f6814b044414880a480931afc02480b106d6003c350816681630e64745822115ce017c10740498d7e04341b5800f0aea02c40878d930cb63a2c0518048821f3a2c0ef8048821b15d425d83990432139c10582311b25041628f814d032a0732080c17703f615cc08240ed840a3af4048857308b203b207dc003149903e6001898681ef000c52340f58f261dfc6ee400b99fe141c25e85750962002c30f81ef023600e408040ed8a6a15cc0ae83eb01f1038e1bb8140801316942db8671001103460b58af8819f26d44fa89e5036e0f9417340b193ba) (ReplayFast.packedGroup 6 0x365c00e80bb06aa0f9c0168a58803b267c4b3802d16dd0056000801b06ce005200dc00506ce000400d834703f20a0403d801d0ad205dc0fc800911e623d40d08665034e051400981ad06ee14dc0be8463163a10bc7a7401d8002001400d834703f20a040e1807a80370dbc1b380090036275c5618979116e22ec0de85710d120e546fb80131002200c32e86630e2e377c67587971b0e1ce46b48cf103a2334402586a90c4e02d405c81470f8e00d43be401b86ce00246ed89ef00120d9c4c5836f03ae0b1400d805315d5006e1b383c5030615c402e8d51159606d47e0400d82be03ac1f78f5505de13c2002c36f06ce000400480050406003400d8ac3145e0e5c7a4802f049a200c684834b00f61e5c56b809f110a10e455b401b800200140068367000200241e6801b0336004a00dc00106ce00241e68203068e0dbc298815d110a3ca434681071a120ebc0268ecb00e60202006c203068e0d9c004805b007a0a04006807b0ad2021c6ed8b1d010a2a2a002c36f06ce00040048005003601bc561401b800a0d9c000801580120f3434480091bb627bc7b58a42800b0dbc1b38001001204fc00289d7158622e40de839507f20884009807b1002200c32d8ddf0e72334400582d3002a009c55b401583fa0cf41d280651eaa353c1bc4005827e07f41b38001001200546ed89ef11e62bac1cd8331194a0b040028a8a802b0dbc0fe836700120cf40c183a51d5a350c0578d4f051603bc00a8043051e101c4f740159aa600546fd801a802b1fb4020803b0029006e00485051eaa0c8c17782eb0036022401c846e80370054066811f007e13c429c86851d9210b200acf670519000600f836b06ce0004001800e80032564010801f06ce000434480150ac6006c6f086230039007e00180151746007c0008015174625643448a3b0ac6006c6f08623005a28fa000c003006200545d18001003f011c4ac8a3a80032e8c00a80010ac6007c51d89e5130e1644696401f8d1201dc03d80230a4a366c3eb87ab0f5a13cc3b58d8712b2258451f809b0af2007c51e402392aa26cc0db80228003002401b8015174600240008047009308340b7404786de25645134001974600541428375008e366c3d584f30002256451f40019b361eac279871719ee158c6758acb0c3a012403d8579018e0a1413d83c500010126024808d147d011e4ac89b280630d9c04540218712019a00ac025001200dc0458031002a07e402a401597460dbc00a85630042366c3d58ceb159620a4023839b155d011e1bb83c500f100860a489da802b2e8c00a836f0d12158c01085251b361f5c3d487ab1a7233ac56580471146227c4b988290cba339427b860b057e18fc0748170808f158c6cd87ab19d62b2c0c1807c8043060c5d1836f0d12158c4e6807d003500560188ba3027e0052002c0050782187a00ac36f03fa00546cd87a91a7220a467284f705760afc0f0401586de07f43448563108a2734291804713b60e6c11080131a962004401848b19d61e5c5658d770c3a27a4010809b0af2279c063849308720d5c4f589bf01e600540f64047908a07f41d2898900ca353c4f5804705e2279a018c009006200de1b386c08063013c3448ba3011e00c401b8986809f1a242b1809106ce020c01e81dd00a20ddc1108801100e33ac6b2858b039e013a041c6890012010c2f4808281231a245d1808f02523782047c07b00ef1a245db4031801208442b189e511ca238458a8375130e01dc0a68d9b050a19841fb87a90f561eb4588819d0e2e33dc6758d870c6a094c0e6815b159606d405983d508d2129425b8b13161e00c474880d6811b05340ad81cd07aa087a045c0090d81021e1a3828100f60dbc01e805b001a02ac04f8ab3010b17f40d34005810e001202fc17b00bd01ce13e822d0b4e01ca041c6650fad0206143864f00e501b625286450cb20b9463684d280af042c19182ed0345001e00380fd00ae01b2035c06b187d01fe1428c39043a0a6203ec3c500b901e614284c480cf0b0c533405d850a019a000c5631b36000402e406f93ae1be4517406d9aa620ac1914069872a08fc29f813480cf02bc000406583fa0c5a02fcd43027e379a02ec75f1595016e1d28341010a0a2a01bc5230fae196c01b812880ab05dc150405387360cc465240518a323b1a027cc5d016d01260db8066807b2ebc17b840c806f057429883831ae20f541848b10806b2efc200833104523a72019c003169d00c6038807d04b90076524865b00b60072016c65b0cca00b2017c14502ba260403d400d84060d1c1b7834b011e0bf406c8209026604ac00684bf055900b602d807a804715c42078fd48043196c332803100f5007e038849f031d006e3938fd48033000c5a44017823a0192008cba515e1002e34a83528013000c35f80090d7200644fe801b001615cc251899700222d0c0c08037017a005c1b580d502a9005e35f80090d720064005801b094600445a18997163206f427140118d7e265c21b85730a5a008c3f689fd123a026c1f68b3b013a02643b9805300aa34145a4849507f6004458c8485022e2be2008c6950042004457c400b80361afc00486b9003227f4295802300c2010c0a6800b1686005c58c836b001e030400f84b11caa2d2457c8641066205ac1cd8199176a1ad200fc9fd029a265c11781cd020a)) (q (ReplayFast.packedGroup 5 0x1282000c009000a00040198001001200141b38b310d2a0dbc015839504ee1fec3a187451bbe1c843828801002626ac05d82c505361874174848716c215742b5807b01362d5c0e586b716ca18e422784a50d1618143c3401380020024002836716621a541b7802b0ff6377c40087450e2209dc1ca801514c613b44538a1300260adc35b401583fa0004004800506ce2cc434a836f00561fec6ef8801072a1a5435b8dcf0c72117c5b24013840630e403f80ad0152095c1164005804a0014000801306d60d9c0158a510aca06dc00a8063132d0056000801306ce001452881b7073e15941b5802b1c36003406987a9018200647b18a6b01422d0a009c0050002004c58c8e5114a1004e000836f0056004c2b28069148a263470d839f01760032009c00106de00ac2b285230b1a1ea43d5873f0e2e001c522839f036e034c7b18a6b1eda2cac31c80db0faa2c92003c6950ff500160028001000e0dac1b3802b0aca004c57c839b002a006c4cb40158002001c1b38565000a00f410d8b3b05e20062009c56502ee0d046fc83a705be079406d8f55132e386c16287ab0f661c5c3728092800f00040038013163230dc57c4013800a05dc000836f03f20d1c015824700f6157c00a8aed0736004c4c6801b8176003470d4013800223f447c800503f200f43678b1f05e22caa003c001000e37d458c4007800a0d040bb800106de07e41d28d510056221402d80571a9e118c0f981b50aae001c06d806d047e263459282c5017d00363d487ab1a721c5c63586b0800b000c0028001001a27f40098b9314a1004e0008005001a2be41cd89fd00262c641b581c50056246c48e8d9b0f521eac69c87170d621ad42a4864104a63db400c8b4d01fe2d0a009c001000a003457c8ee713f90036000836706de00ac0068681002600547138a44802b00041b780690055004e34089f11376278c34a8058801b00041b7802b06ce003403488fb11ee0644576400d93e2278c1ca869506f615943a28ddf0e0a20046e786b7141a18e42778487141205444ae400580121b04000836706de00ac0028069148a2e4c4f8400580020dbc015836703060e94002806913e22c946cd87ab0e2e3db40da83c503dd0016000836706de00ac002807b067a0e946a981830af2026c006806911fa27c458f85651b3601943d587b3131a1c5c37280bb093e01c40894005874a060c2af806913e20b746cd87ab0e2e07440e681b5017607bc0fe898c8003022c1b7836700020024002801b002a2b0c4bc8a2f00de0d541cb80bd002600b456d4015803600141b380010012005452180df1315005600d80050002005400481bd0d12) (ReplayFast.packedGroup 4 0x1f6c573401380020dc41b680f9000218c42be8a7306da0dc458a8cbf0f5234e40ce817706e61ac435783770c7234c40fa80db00262c4c25282150882113c022803f002d004e0008a7306da0dc458a851906e6003c24b8887022a2c3c165843f15010046000836d001a0dc40028373001e00f40fb88e700250036006800106e20dcc00781bd000a29cc11e8cbf0f52001e39f8006801b00041b8800514e600f402881f7037a15941b9800f06da16343d487ab1a721c5c27781d303a202cc0a28f21001a00041b8890703ee0054008400d8afa18c425f87310052346c1fe400580020dc41b6801b13ca366c3d587170aca0dcc0078009000a084407c80bb03a6073400681b5028a05341bb8b15003207ba002c00106e20db400d800513c90066336857b0a0e35ba002c00106e20db46cd87ab0e2e1ea447088e50aca0dcc007819115ce060c0028b1101823db400681b50a920ddc205801903e90016000837106da2384472819115ce366c3d58cf70e2e239c471857d0c62023458a809b161e0da4589800502ae039a00dc00106e20dcc6ed800e803303cc58940158aca00f4000834102120dc41b9800f06da376c4718b0f00be3c2417881b308e6140c589815901e601d42ab8454802715946ed88e3161e0bc43678b12800b110425386db01e2))) (q (q (ReplayFast.packedGroup 3 0x1ac1e1817307510016001800106e20dcc007836d0aca001400d8a3b036e003407c80bb03a61bf438b8d130f5600444f28a73197e2c52008cb35161e06dc65c85d7170a2c442e88b12801b006c000836d06e200345398b150a32001451d81b70aca0dcc007801116221d6c7b6401180020db41b8801b000a28ec0db85650afa18c46c087ab0e2e074c059844f01a62c4a006c01b000a00041b8836d00120122002c00106e20dcc007800d06da004407c80bb000a29cc58a851902ee159465f87ab0f5a1ecc38b87970dca074c0e681b50a8e15240a280131622127418483d709b62c3c29b843f15020b2c08c80610746) (ReplayFast.packedGroup 2 0x42be8631018e0dcc1b6827b000218c41b88003000a00240068a73169615ac265836d162e0dcc0078277078607dc5278393037a1a5400587450e0a029c3cc400d801200140008371000627ec1b68b1706e6003c34a83950ff613b41748ddf149e2d044008631001a084435b8dcf0c7205445a3400d84ee)) (q (ReplayFast.packedGroup 1 0xdcc001800f000a00240068a73169615ac1b68b17001626540038486801700041b883730006003c1b6800500122c5c0058b4109de001e00386fc8017) (ReplayFast.packedGroup 0 0x106e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28140 : (runProg 6 (evenMask 217) (s28140,get4 s28140 0) p28140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h78 h87 h88 h90 h94 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s28140 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,Z5024,Z813,Z813⟩,⟨Z1807,(R Z7061 u16 16),Z1807,Z1807⟩,(R u120 Z2666 120)⟩,⟨⟨Z175,Z4253,Z175,Z175⟩,⟨Z1093,Z5363,Z1093,Z1093⟩,⟨Z2041,(R Z7429 u88 88),Z2041,Z2041⟩,(R u60 (R Z3076 u59 59) 60)⟩,⟨⟨(R Z351 u87 87),Z4556,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5682,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u107 Z2227 107),Z3454⟩,⟨⟨(R u107 Z556 107),Z4843,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1577 23),(R Z6265 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3682⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,⟨(R Z904 u26 26),Z5203,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1862,(R Z7294 u16 16),Z1862,Z1862⟩,Z2743⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1138 94),Z5391,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2076,Z7608,Z2076,Z2076⟩,Z3158⟩,⟨⟨Z386,Z4596,Z386,Z386⟩,⟨Z1410,Z5726,Z1410,Z1410⟩,(R u43 Z2247 43),Z3531⟩,⟨⟨Z602,Z4881,Z602,Z602⟩,⟨Z1599,(R Z6776 u16 16),Z1599,Z1599⟩,(R u113 Z2507 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u87 87),Z5262,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),(R Z7325 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u63 (R u23 Z2807 23) 63)⟩,⟨⟨(R u14 Z267 14),Z4362,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u23 Z1202 23),Z5458,(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u120 Z2092 120),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1442 90),Z5763,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u45 Z2306 45),Z3591⟩,⟨⟨(R u109 Z657 109),Z4942,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z6885 u16 16),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u49 Z2527 49),Z3794⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨Z1987,(R Z7357 u16 16),Z1987,Z1987⟩,Z2952⟩,⟨⟨Z309,Z4513,Z309,Z309⟩,⟨(R u90 Z1283 90),Z5494,(R u90 Z1283 90),(R u90 Z1283 90)⟩,Z2178,Z3393⟩,⟨⟨(R Z507 u78 78),Z4773,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1501 94),Z5830,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u45 Z2331 45),Z3641⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4997,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1756,Z6942,Z1756,Z1756⟩,(R u49 Z2579 49),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,Z5034,Z823,Z823⟩,⟨(R u107 Z1827 107),(R Z7066 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2678 u124 124)⟩,⟨⟨Z180,Z4274,Z180,Z180⟩,⟨Z1098,Z5367,Z1098,Z1098⟩,⟨Z2047,Z7449,Z2047,Z2047⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z356,Z4564,Z356,Z356⟩,⟨Z1362,Z5693,Z1362,Z1362⟩,(R u107 Z2232 107),Z3460⟩,⟨⟨Z565,Z4853,Z565,Z565⟩,⟨(R u63 (R u23 Z1581 23) 63),Z6665,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,(R (R Z2456 u47 47) u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4027,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z923 90),Z5212,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,(R Z7302 u16 16),Z1884,Z1884⟩,(R u120 Z2763 120)⟩,⟨⟨(R u65 Z226 65),Z4330,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1151 23),Z5401,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2080,(R Z7647 u88 88),Z2080,Z2080⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z397,Z4616,Z397,Z397⟩,⟨Z1419,Z5733,Z1419,Z1419⟩,(R u43 Z2251 43),Z3551⟩,⟨⟨Z612,Z4892,Z612,Z612⟩,⟨(R (R Z1620 u87 87) u127 127),Z6812,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2512 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,Z5269,Z993,Z993⟩,⟨(R u109 Z1931 109),(R (R Z7332 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z283,Z4474,Z283,Z283⟩,⟨(R u23 Z1209 23),Z5465,(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2097,Z3323⟩,⟨⟨(R u14 Z466 14),Z4688,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u90 Z1453 90),Z5772,(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u45 Z2311 45),Z3613⟩,⟨⟨(R u109 Z664 109),Z4950,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6917 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2531 49),Z3811⟩⟩,⟨⟨⟨Z152,Z4212,Z152,Z152⟩,⟨Z1035,Z5317,Z1035,Z1035⟩,⟨Z1992,(R Z7383 u16 16),Z1992,Z1992⟩,(R Z2971 u26 26)⟩,⟨⟨(R u23 Z320 23),Z4520,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1306,Z5657,Z1306,Z1306⟩,Z2202,Z3415⟩,⟨⟨(R u43 Z521 43),Z4782,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 Z1549 94),(R Z5965 u16 16),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u45 Z2335 45),Z3653⟩,⟨⟨Z764,Z5004,Z764,Z764⟩,⟨Z1771,Z6967,Z1771,Z1771⟩,(R u113 Z2604 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),Z5045,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1840,(R Z7175 u16 16),Z1840,Z1840⟩,(R u49 Z2693 49)⟩,⟨⟨Z185,Z4290,Z185,Z185⟩,⟨Z1105,Z5374,Z1105,Z1105⟩,⟨Z2053,(R Z7504 u88 88),Z2053,Z2053⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R Z374 u16 16),Z4568,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1385 u59 59),Z5709,(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u107 Z2239 107),Z3465⟩,⟨⟨Z579,Z4860,Z579,Z579⟩,⟨(R u63 Z1585 63),Z6725,(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z941 23),Z5220,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1888,(R Z7310 u16 16),Z1888,Z1888⟩,(R u120 Z2774 120)⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1155 23),Z5444,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2084,Z7751,Z2084,Z2084⟩,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z403 u88 88),Z4632,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u60 Z1423 60),Z5745,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u107 Z2272 107),Z3560⟩,⟨⟨Z616,Z4925,Z616,Z616⟩,⟨Z1625,Z6842,Z1625,Z1625⟩,(R u113 Z2516 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4089,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,Z5275,Z1000,Z1000⟩,⟨Z1953,(R (R Z7337 u16 16) u88 88),Z1953,Z1953⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R Z294 u78 78),Z4492,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1227 u56 56),Z5471,(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u109 (R u107 Z2129 107) 109),Z3327⟩,⟨⟨(R Z483 u26 26),Z4736,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1489 u30 30),Z5797,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2315 109),Z3617⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4957,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6925 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),Z3823⟩⟩,⟨⟨⟨Z159,Z4224,Z159,Z159⟩,⟨(R Z1040 u88 88),Z5321,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2006,(R Z7399 u88 88),Z2006,Z2006⟩,(R Z2993 u124 124)⟩,⟨⟨Z333,Z4532,Z333,Z333⟩,⟨(R u90 Z1341 90),Z5664,(R u90 Z1341 90),(R u90 Z1341 90)⟩,Z2206,Z3432⟩,⟨⟨(R u43 Z531 43),Z4797,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 (R u90 Z1558 90) 94),Z6008,(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,(R u45 (R u14 Z2339 14) 45),Z3668⟩,⟨⟨Z774,Z5010,Z774,Z774⟩,⟨Z1779,Z6995,Z1779,Z1779⟩,(R u113 Z2614 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4004,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5197,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R Z7186 u16 16),Z1853,Z1853⟩,(R u113 Z2725 113)⟩,⟨⟨Z189,Z4296,Z189,Z189⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨Z2060,Z7528,Z2060,Z2060⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z379 u16 16),Z4572,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1404,Z5715,Z1404,Z1404⟩,(R u43 Z2243 43),Z3491⟩,⟨⟨Z589,Z4870,Z589,Z589⟩,⟨(R u23 Z1589 23),(R Z6766 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2483,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5256,Z971,Z971⟩,⟨(R u45 Z1898 45),(R (R Z7320 u16 16) u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2787⟩,⟨⟨(R u14 Z258 14),Z4350,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1161 23),Z5452,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2088,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u1 Z414 1),Z4654,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1433 60),Z5756,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R Z2294 u124 124),Z3575⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4932,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6870,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z5287,Z1008,Z1008⟩,⟨Z1967,(R Z7347 u16 16),Z1967,Z1967⟩,Z2942⟩,⟨⟨(R Z299 u78 78),Z4496,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1275 u26 26),Z5479,(R Z1275 u26 26),(R Z1275 u26 26)⟩,Z2155,Z3357⟩,⟨⟨(R u90 Z499 90),Z4745,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 Z1494 94),Z5817,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 Z2327 109),Z3632⟩,⟨⟨Z724,Z4964,Z724,Z724⟩,⟨Z1745,(R Z6929 u16 16),Z1745,Z1745⟩,(R u113 Z2558 113),Z3849⟩⟩,⟨⟨⟨Z164,Z4245,Z164,Z164⟩,⟨(R u23 Z1057 23),Z5353,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R Z2020 u47 47),Z7415,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z347 u87 87),Z4546,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5670,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u43 Z2218 43),Z3437⟩,⟨⟨(R u107 Z547 107),Z4808,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,(R Z6121 u88 88),Z1573,Z1573⟩,(R u109 Z2360 109),Z3675⟩,⟨⟨Z809,Z5015,Z809,Z809⟩,⟨Z1784,(R Z7054 u16 16),Z1784,Z1784⟩,(R u60 Z2636 60),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,Z5027,Z820,Z820⟩,⟨(R u107 Z1815 107),(R Z7062 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2667 120)⟩,⟨⟨Z176,Z4254,Z176,Z176⟩,⟨(R Z1094 u87 87),Z5364,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2043,(R Z7430 u88 88),Z2043,Z2043⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R Z352 u87 87),Z4557,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1353 90),Z5685,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u107 Z2228 107),Z3455⟩,⟨⟨(R u107 Z557 107),Z4844,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,(R Z6269 u16 16),Z1578,Z1578⟩,(R u109 (R u107 Z2419 107) 109),Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z905 u26 26),Z5206,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1863,(R (R Z7295 u16 16) u88 88),Z1863,Z1863⟩,Z2754⟩,⟨⟨(R u1 Z200 1),Z4327,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),Z5392,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2077,Z7609,Z2077,Z2077⟩,(R Z3179 u64 64)⟩,⟨⟨Z388,Z4600,Z388,Z388⟩,⟨Z1411,Z5727,Z1411,Z1411⟩,(R u60 (R u43 Z2248 43) 60),Z3546⟩,⟨⟨Z603,Z4884,Z603,Z603⟩,⟨Z1601,(R Z6777 u16 16),Z1601,Z1601⟩,(R u113 Z2509 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4077,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z5263,Z989,Z989⟩,⟨(R u109 Z1924 109),(R Z7327 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2816 120)⟩,⟨⟨Z270,Z4363,Z270,Z270⟩,⟨(R u23 Z1203 23),Z5459,(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2093,Z3317⟩,⟨⟨Z455,Z4685,Z455,Z455⟩,⟨Z1445,Z5766,Z1445,Z1445⟩,(R u45 Z2307 45),Z3594⟩,⟨⟨(R u109 Z659 109),Z4943,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 (R u94 Z1664 94) 128),Z6895,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R u49 Z2528 49),Z3799⟩⟩,⟨⟨⟨Z146,Z4189,Z146,Z146⟩,⟨Z1029,Z5305,Z1029,Z1029⟩,⟨Z1988,(R Z7358 u16 16),Z1988,Z1988⟩,(R u60 Z2957 60)⟩,⟨⟨(R u23 Z310 23),Z4514,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1284 90),Z5497,(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2179,Z3395⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨Z1503,Z5841,Z1503,Z1503⟩,(R u45 Z2332 45),Z3649⟩,⟨⟨(R Z750 u47 47),Z5000,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1768,(R Z6947 u88 88),Z1768,Z1768⟩,(R u49 Z2587 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),Z5037,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1828 107),Z7097,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z181,Z4276,Z181,Z181⟩,⟨Z1099,Z5368,Z1099,Z1099⟩,⟨Z2049,Z7464,Z2049,Z2049⟩,(R u45 Z3111 45)⟩,⟨⟨Z365,Z4565,Z365,Z365⟩,⟨Z1366,Z5696,Z1366,Z1366⟩,(R u107 Z2233 107),Z3462⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨(R u63 Z1582 63),(R Z6715 u16 16),(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R (R Z2457 u16 16) u47 47),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z924 90),Z5213,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,(R Z7303 u16 16),Z1885,Z1885⟩,(R u120 Z2764 120)⟩,⟨⟨(R u65 Z231 65),Z4331,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1152 23),Z5403,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u120 Z2081 120),(R Z7663 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z400 u88 88),Z4624,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u60 Z1420 60),Z5736,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u60 (R u43 Z2252 43) 60),Z3553⟩,⟨⟨Z613,Z4896,Z613,Z613⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6819 u88 88),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2513 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z994,Z5270,Z994,Z994⟩,⟨Z1939,(R (R Z7333 u16 16) u88 88),Z1939,Z1939⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z285,Z4476,Z285,Z285⟩,⟨Z1213,Z5466,Z1213,Z1213⟩,(R u45 (R u43 Z2103 43) 45),Z3324⟩,⟨⟨(R u14 Z470 14),Z4704,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1456,Z5774,Z1456,Z1456⟩,(R (R u45 Z2312 45) u47 47),Z3614⟩,⟨⟨(R Z665 u78 78),Z4954,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6919 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2550 113),Z3813⟩⟩,⟨⟨⟨Z154,Z4214,Z154,Z154⟩,⟨(R Z1036 u88 88),Z5318,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1993,(R Z7386 u16 16),Z1993,Z1993⟩,(R u90 Z2982 90)⟩,⟨⟨Z328,Z4524,Z328,Z328⟩,⟨(R u94 (R u90 Z1338 90) 94),Z5658,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,Z2203,Z3417⟩,⟨⟨(R u43 Z522 43),Z4784,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 (R u90 Z1550 90) 94),Z5997,(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,(R u45 (R u14 Z2336 14) 45),Z3654⟩,⟨⟨Z767,Z5005,Z767,Z767⟩,⟨Z1772,(R Z6972 u88 88),Z1772,Z1772⟩,(R u113 Z2605 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5049,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1841,(R (R Z7176 u16 16) u88 88),Z1841,Z1841⟩,(R u49 Z2700 49)⟩,⟨⟨Z186,Z4293,Z186,Z186⟩,⟨Z1107,Z5375,Z1107,Z1107⟩,⟨Z2054,(R Z7507 u88 88),Z2054,Z2054⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R Z375 u16 16),Z4569,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1388,Z5710,Z1388,Z1388⟩,(R u107 Z2240 107),Z3467⟩,⟨⟨(R Z586 u16 16),Z4862,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u23 Z1586 23),Z6738,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u128 Z2477 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z954 23),Z5247,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1889,(R Z7312 u16 16),Z1889,Z1889⟩,(R u120 Z2775 120)⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨(R u23 Z1156 23),Z5445,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u120 Z2085 120),Z7760,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R Z404 u88 88),Z4642,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1430,Z5753,Z1430,Z1430⟩,(R u107 Z2273 107),Z3561⟩,⟨⟨Z617,Z4926,Z617,Z617⟩,⟨Z1630,Z6857,Z1630,Z1630⟩,(R u113 Z2517 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z5279,Z1002,Z1002⟩,⟨Z1962,(R (R Z7338 u16 16) u88 88),Z1962,Z1962⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R Z295 u78 78),Z4493,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,Z5473,Z1254,Z1254⟩,(R u109 (R u107 Z2139 107) 109),Z3328⟩,⟨⟨(R u90 Z488 90),Z4739,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1490 u30 30),Z5802,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2317 109),Z3618⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4958,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6926 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),Z3830⟩⟩,⟨⟨⟨Z160,Z4228,Z160,Z160⟩,⟨(R Z1041 u88 88),Z5322,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2015,Z7401,Z2015,Z2015⟩,(R u107 Z3041 107)⟩,⟨⟨Z335,Z4534,Z335,Z335⟩,⟨(R u90 Z1343 90),Z5665,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u43 Z2212 43),Z3433⟩,⟨⟨Z533,Z4802,Z533,Z533⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z6037 u16 16),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,(R u109 Z2356 109),Z3671⟩,⟨⟨Z775,Z5012,Z775,Z775⟩,⟨Z1780,Z6998,Z1780,Z1780⟩,(R u113 Z2616 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5198,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,Z7196,Z1858,Z1858⟩,(R u113 Z2726 113)⟩,⟨⟨Z190,Z4306,Z190,Z190⟩,⟨(R Z1119 u30 30),Z5384,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2062,(R Z7570 u88 88),Z2062,Z2062⟩,(R u109 Z3150 109)⟩,⟨⟨Z380,Z4582,Z380,Z380⟩,⟨Z1407,Z5719,Z1407,Z1407⟩,(R u43 Z2244 43),Z3496⟩,⟨⟨(R Z590 u16 16),Z4874,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u23 Z1590 23) 63),(R (R Z6767 u16 16) u88 88),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,(R u49 Z2496 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4061,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z983 u87 87),Z5258,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1899 45),(R Z7321 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u63 (R u23 Z2802 23) 63)⟩,⟨⟨(R u14 Z261 14),Z4351,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1163 23),Z5454,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u120 Z2089 120),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u1 Z420 1),Z4656,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1434 u26 26),Z5759,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u45 Z2299 45),Z3578⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4935,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6871,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2523 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1017,Z5290,Z1017,Z1017⟩,⟨Z1968,(R Z7354 u16 16),Z1968,Z1968⟩,Z2946⟩,⟨⟨Z300,Z4505,Z300,Z300⟩,⟨(R Z1278 u26 26),Z5483,(R Z1278 u26 26),(R Z1278 u26 26)⟩,Z2175,Z3372⟩,⟨⟨Z500,Z4746,Z500,Z500⟩,⟨(R u94 Z1495 94),Z5821,(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u109 Z2328 109),Z3633⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4991,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1746,(R Z6930 u16 16),Z1746,Z1746⟩,Z2574,Z3854⟩⟩,⟨⟨⟨Z165,Z4246,Z165,Z165⟩,⟨(R Z1089 u87 87),Z5357,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2021 u47 47),Z7419,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z348,Z4547,Z348,Z348⟩,⟨(R u90 Z1349 90),Z5675,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u43 Z2223 43),Z3439⟩,⟨⟨(R u107 Z548 107),Z4811,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u23 Z1574 23),Z6209,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 Z2361 109),Z3677⟩,⟨⟨Z810,Z5016,Z810,Z810⟩,⟨(R u43 Z1789 43),(R Z7055 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2642 60),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,Z5030,Z821,Z821⟩,⟨(R u107 Z1818 107),(R Z7063 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2670⟩,⟨⟨Z178,Z4255,Z178,Z178⟩,⟨Z1095,Z5365,Z1095,Z1095⟩,⟨Z2044,Z7447,Z2044,Z2044⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z353,Z4559,Z353,Z353⟩,⟨(R u90 Z1357 90),Z5688,(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u107 Z2229 107),Z3456⟩,⟨⟨(R u107 Z558 107),Z4847,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1579 63),(R Z6469 u88 88),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u109 (R u107 Z2421 107) 109),Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z5210,Z906,Z906⟩,⟨Z1867,(R Z7297 u16 16),Z1867,Z1867⟩,(R Z2756 u56 56)⟩,⟨⟨(R u1 Z207 1),Z4328,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1149 23),Z5395,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u120 Z2078 120),(R Z7644 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z390,Z4604,Z390,Z390⟩,⟨Z1412,Z5730,Z1412,Z1412⟩,(R u43 Z2249 43),Z3547⟩,⟨⟨Z605,Z4887,Z605,Z605⟩,⟨Z1604,Z6787,Z1604,Z1604⟩,(R u113 Z2510 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,Z5266,Z990,Z990⟩,⟨(R u109 Z1925 109),(R Z7328 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2819 120)⟩,⟨⟨Z276,Z4364,Z276,Z276⟩,⟨(R u23 Z1204 23),Z5462,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u120 Z2094 120),Z3318⟩,⟨⟨Z459,Z4686,Z459,Z459⟩,⟨Z1447,Z5768,Z1447,Z1447⟩,(R u45 Z2309 45),Z3595⟩,⟨⟨(R u109 Z660 109),Z4945,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z6905 u88 88),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,(R u49 Z2529 49),Z3800⟩⟩,⟨⟨⟨Z148,Z4191,Z148,Z148⟩,⟨Z1030,Z5315,Z1030,Z1030⟩,⟨Z1990,(R Z7377 u16 16),Z1990,Z1990⟩,(R u60 Z2958 60)⟩,⟨⟨(R u23 Z314 23),Z4515,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1286 90),Z5501,(R u90 Z1286 90),(R u90 Z1286 90)⟩,Z2196,Z3399⟩,⟨⟨(R u43 Z516 43),Z4778,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1518,Z5845,Z1518,Z1518⟩,(R u45 (R u14 Z2333 14) 45),Z3651⟩,⟨⟨Z752,Z5002,Z752,Z752⟩,⟨Z1769,Z6956,Z1769,Z1769⟩,(R u49 Z2591 49),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3946,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),Z5040,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1833,Z7132,Z1833,Z1833⟩,(R u49 Z2687 49)⟩,⟨⟨Z182,Z4280,Z182,Z182⟩,⟨Z1101,Z5371,Z1101,Z1101⟩,⟨Z2050,Z7491,Z2050,Z2050⟩,(R u45 Z3113 45)⟩,⟨⟨Z369,Z4566,Z369,Z369⟩,⟨(R Z1382 u59 59),Z5700,(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R u107 Z2234 107),Z3463⟩,⟨⟨Z568,Z4857,Z568,Z568⟩,⟨(R u23 Z1583 23),(R Z6719 u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5216,Z932,Z932⟩,⟨Z1886,(R Z7307 u16 16),Z1886,Z1886⟩,(R u120 Z2772 120)⟩,⟨⟨(R u65 Z232 65),Z4332,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1153 23),Z5406,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2082,Z7691,Z2082,Z2082⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z401,Z4626,Z401,Z401⟩,⟨Z1421,Z5738,Z1421,Z1421⟩,(R u107 Z2269 107),Z3557⟩,⟨⟨Z614,Z4921,Z614,Z614⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6823 u88 88),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2514 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z996,Z5271,Z996,Z996⟩,⟨Z1943,(R (R Z7335 u16 16) u88 88),Z1943,Z1943⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z286,Z4480,Z286,Z286⟩,⟨Z1215,Z5467,Z1215,Z1215⟩,(R u45 (R u43 Z2114 43) 45),Z3325⟩,⟨⟨(R u14 Z472 14),Z4734,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1464 u124 124),Z5777,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4955,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6920 u16 16) u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2551 113),Z3816⟩⟩,⟨⟨⟨Z156,Z4216,Z156,Z156⟩,⟨(R Z1037 u88 88),Z5319,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1994,(R Z7388 u16 16),Z1994,Z1994⟩,(R u90 Z2991 90)⟩,⟨⟨Z330,Z4528,Z330,Z330⟩,⟨(R u94 (R u90 Z1339 90) 94),Z5661,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,Z2204,Z3418⟩,⟨⟨(R u43 Z525 43),Z4788,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 (R u90 Z1552 90) 94),Z6005,(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,(R u45 Z2337 45),Z3656⟩,⟨⟨Z772,Z5006,Z772,Z772⟩,⟨Z1774,(R Z6974 u88 88),Z1774,Z1774⟩,(R u113 Z2612 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5193,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1847,(R Z7182 u16 16),Z1847,Z1847⟩,(R u113 Z2714 113)⟩,⟨⟨Z187,Z4294,Z187,Z187⟩,⟨Z1108,Z5376,Z1108,Z1108⟩,⟨Z2056,Z7523,Z2056,Z2056⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z377 u16 16),Z4570,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1397,Z5711,Z1397,Z1397⟩,(R u107 Z2241 107),Z3488⟩,⟨⟨(R Z587 u16 16),Z4863,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z6742,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,(R u128 Z2480 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,Z5248,Z960,Z960⟩,⟨Z1890,(R Z7313 u16 16),Z1890,Z1890⟩,(R u120 Z2776 120)⟩,⟨⟨(R u14 Z249 14),Z4344,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1157 23),Z5448,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2086,Z7818,Z2086,Z2086⟩,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z405 u88 88),Z4644,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u60 Z1431 60),Z5754,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u107 Z2275 107),Z3572⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨(R (R Z1646 u16 16) u30 30),Z6863,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2518 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,Z5283,Z1004,Z1004⟩,⟨Z1964,(R (R Z7339 u16 16) u88 88),Z1964,Z1964⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z297 u78 78),Z4494,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1266,Z5475,Z1266,Z1266⟩,(R u109 (R u107 Z2140 107) 109),Z3339⟩,⟨⟨Z489,Z4740,Z489,Z489⟩,⟨(R Z1491 u30 30),Z5805,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2324 109),Z3619⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4960,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1731,(R Z6927 u16 16),Z1731,Z1731⟩,(R u113 Z2555 113),Z3842⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨Z1042,Z5325,Z1042,Z1042⟩,⟨(R Z2017 u47 47),Z7406,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u107 Z3045 107)⟩,⟨⟨Z341,Z4536,Z341,Z341⟩,⟨(R u94 (R u90 Z1344 90) 94),Z5666,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u43 Z2214 43),Z3434⟩,⟨⟨(R u107 Z542 107),Z4803,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z6077,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u109 Z2357 109),Z3672⟩,⟨⟨Z776,Z5013,Z776,Z776⟩,⟨Z1781,Z7022,Z1781,Z1781⟩,(R u113 Z2617 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5200,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z7232 u88 88),Z1859,Z1859⟩,Z2734⟩,⟨⟨Z192,Z4308,Z192,Z192⟩,⟨(R u94 Z1126 94),Z5385,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2064,(R Z7574 u88 88),Z2064,Z2064⟩,(R u109 Z3151 109)⟩,⟨⟨Z381,Z4584,Z381,Z381⟩,⟨Z1408,Z5720,Z1408,Z1408⟩,(R u60 (R u43 Z2245 43) 60),Z3498⟩,⟨⟨(R Z591 u16 16),Z4877,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 Z1591 63),(R Z6769 u16 16),(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u49 Z2505 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u87 87),Z5259,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1904 45),(R Z7322 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u63 Z2804 63)⟩,⟨⟨(R u14 Z262 14),Z4352,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1164 23),Z5455,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2090,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z434 65),Z4666,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1440 90),Z5761,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u45 Z2300 45),Z3586⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4937,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6872,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2524 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5292,Z1018,Z1018⟩,⟨Z1969,(R Z7355 u16 16),Z1969,Z1969⟩,(R u60 Z2947 60)⟩,⟨⟨Z302,Z4506,Z302,Z302⟩,⟨(R Z1279 u26 26),Z5486,(R Z1279 u26 26),(R Z1279 u26 26)⟩,Z2176,Z3375⟩,⟨⟨(R u90 Z501 90),Z4749,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 Z1496 94),Z5823,(R u94 Z1496 94),(R u94 Z1496 94)⟩,Z2329,Z3637⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4992,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1754,Z6933,Z1754,Z1754⟩,(R u49 Z2576 49),Z3858⟩⟩,⟨⟨⟨Z172,Z4247,Z172,Z172⟩,⟨(R Z1090 u87 87),Z5358,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2022 u47 47),(R Z7424 u88 88),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R Z349 u87 87),Z4548,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5678,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R (R (R u43 Z2225 43) u47 47) u59 59),Z3451⟩,⟨⟨(R u107 Z551 107),Z4838,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R Z6253 u16 16),Z1575,Z1575⟩,(R u109 Z2363 109),Z3679⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨(R u43 Z1792 43),(R (R Z7056 u16 16) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u60 Z2648 60),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,Z5031,Z822,Z822⟩,⟨(R u107 Z1819 107),(R Z7065 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2673 120)⟩,⟨⟨Z179,Z4256,Z179,Z179⟩,⟨Z1096,Z5366,Z1096,Z1096⟩,⟨Z2046,Z7448,Z2046,Z2046⟩,Z3105⟩,⟨⟨Z354,Z4560,Z354,Z354⟩,⟨Z1360,Z5691,Z1360,Z1360⟩,(R u107 Z2230 107),Z3458⟩,⟨⟨Z559,Z4849,Z559,Z559⟩,⟨(R u23 Z1580 23),Z6545,(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2435,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z920 90),Z5211,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1876,(R Z7301 u16 16),Z1876,Z1876⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z221 65),Z4329,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1150 23),Z5398,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2079,(R Z7646 u88 88),Z2079,Z2079⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z394,Z4614,Z394,Z394⟩,⟨Z1413,Z5732,Z1413,Z1413⟩,(R u60 (R u43 Z2250 43) 60),Z3550⟩,⟨⟨Z606,Z4889,Z606,Z606⟩,⟨Z1610,Z6800,Z1610,Z1610⟩,(R u113 Z2511 113),Z3756⟩⟩,⟨⟨⟨Z87,Z4079,Z87,Z87⟩,⟨Z991,Z5268,Z991,Z991⟩,⟨(R u109 Z1930 109),(R Z7330 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z277,Z4472,Z277,Z277⟩,⟨(R u23 Z1206 23),Z5464,(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u120 Z2095 120),Z3322⟩,⟨⟨(R u14 Z460 14),Z4687,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u90 Z1451 90),Z5769,(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u45 Z2310 45),Z3596⟩,⟨⟨(R u109 Z663 109),Z4947,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1678,Z6911,Z1678,Z1678⟩,(R u49 Z2530 49),Z3810⟩⟩,⟨⟨⟨Z150,Z4192,Z150,Z150⟩,⟨Z1031,Z5316,Z1031,Z1031⟩,⟨Z1991,(R Z7380 u16 16),Z1991,Z1991⟩,(R u60 Z2960 60)⟩,⟨⟨(R u23 Z317 23),Z4516,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1293,Z5653,Z1293,Z1293⟩,Z2201,Z3412⟩,⟨⟨(R u43 Z519 43),Z4779,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 (R u90 Z1546 90) 94),Z5855,(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,(R u45 Z2334 45),Z3652⟩,⟨⟨Z756,Z5003,Z756,Z756⟩,⟨Z1770,(R Z6959 u88 88),Z1770,Z1770⟩,(R u113 Z2603 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),Z5042,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1837,Z7161,Z1837,Z1837⟩,(R u49 Z2688 49)⟩,⟨⟨Z184,Z4284,Z184,Z184⟩,⟨Z1102,Z5373,Z1102,Z1102⟩,⟨Z2051,(R Z7502 u88 88),Z2051,Z2051⟩,(R u45 Z3115 45)⟩,⟨⟨Z372,Z4567,Z372,Z372⟩,⟨(R Z1383 u59 59),Z5708,(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u107 Z2238 107),Z3464⟩,⟨⟨Z573,Z4859,Z573,Z573⟩,⟨Z1584,Z6721,Z1584,Z1584⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4041,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z5217,Z936,Z936⟩,⟨Z1887,(R (R Z7308 u16 16) u88 88),Z1887,Z1887⟩,(R u120 Z2773 120)⟩,⟨⟨(R u65 Z237 65),Z4334,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1154 23),Z5443,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u120 Z2083 120),Z7748,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z402 u88 88),Z4628,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u60 Z1422 60),Z5741,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u107 Z2270 107),Z3559⟩,⟨⟨Z615,Z4922,Z615,Z615⟩,⟨(R (R Z1624 u87 87) u127 127),Z6833,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u113 Z2515 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,Z5272,Z998,Z998⟩,⟨Z1949,(R (R Z7336 u16 16) u88 88),Z1949,Z1949⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z289,Z4488,Z289,Z289⟩,⟨Z1218,Z5468,Z1218,Z1218⟩,(R u45 (R u43 Z2115 43) 45),Z3326⟩,⟨⟨(R u14 Z477 14),Z4735,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1466,Z5781,Z1466,Z1466⟩,(R u109 Z2314 109),Z3616⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4956,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6922 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z3817⟩⟩,⟨⟨⟨Z158,Z4220,Z158,Z158⟩,⟨(R Z1038 u88 88),Z5320,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,(R Z7395 u16 16),Z1995,Z1995⟩,(R u90 Z2992 90)⟩,⟨⟨Z331,Z4530,Z331,Z331⟩,⟨(R u94 (R u90 Z1340 90) 94),Z5663,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,Z2205,Z3428⟩,⟨⟨(R u43 Z530 43),Z4789,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R u90 Z1556 90) 94),Z6006,(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,(R u45 (R u14 Z2338 14) 45),Z3660⟩,⟨⟨Z773,Z5007,Z773,Z773⟩,⟨Z1775,(R Z6978 u88 88),Z1775,Z1775⟩,(R u113 Z2613 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3988,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5196,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R Z7185 u16 16),Z1849,Z1849⟩,(R u113 Z2720 113)⟩,⟨⟨Z188,Z4295,Z188,Z188⟩,⟨Z1111,Z5377,Z1111,Z1111⟩,⟨Z2058,Z7526,Z2058,Z2058⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z378 u16 16),Z4571,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1403,Z5712,Z1403,Z1403⟩,Z2242,Z3489⟩,⟨⟨(R Z588 u16 16),Z4866,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 Z1588 63),Z6758,(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u128 Z2481 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5252,Z970,Z970⟩,⟨(R u45 Z1892 45),(R Z7314 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2785⟩,⟨⟨(R u14 Z256 14),Z4349,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1158 23),Z5449,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u120 Z2087 120),Z7821,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4652,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1432 60),Z5755,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u107 Z2277 107),Z3574⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4931,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6869,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2519 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,Z5286,Z1007,Z1007⟩,⟨Z1965,(R (R Z7341 u16 16) u88 88),Z1965,Z1965⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z298 u78 78),Z4495,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1267,Z5476,Z1267,Z1267⟩,(R u109 (R u107 Z2141 107) 109),Z3351⟩,⟨⟨(R u90 Z495 90),Z4741,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u94 Z1493 94),Z5809,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u109 Z2326 109),Z3620⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4961,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1742,(R Z6928 u16 16),Z1742,Z1742⟩,(R u113 Z2556 113),Z3848⟩⟩,⟨⟨⟨Z162,Z4236,Z162,Z162⟩,⟨(R u23 Z1044 23),Z5352,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z2018 u47 47),(R Z7411 u88 88),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z344,Z4545,Z344,Z344⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5667,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u43 Z2216 43),Z3436⟩,⟨⟨(R u107 Z545 107),Z4807,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,Z6117,Z1572,Z1572⟩,(R u109 Z2358 109),Z3674⟩,⟨⟨Z808,Z5014,Z808,Z808⟩,⟨Z1782,Z7025,Z1782,Z1782⟩,Z2628,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4016,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5202,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,Z7251,Z1861,Z1861⟩,Z2742⟩,⟨⟨Z193,Z4325,Z193,Z193⟩,⟨(R u94 Z1129 94),Z5388,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2067,Z7592,Z2067,Z2067⟩,(R Z3153 u127 127)⟩,⟨⟨Z383,Z4592,Z383,Z383⟩,⟨Z1409,Z5723,Z1409,Z1409⟩,(R u43 Z2246 43),Z3501⟩,⟨⟨Z593,Z4878,Z593,Z593⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z6773 u16 16),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u113 Z2506 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z985 u87 87),Z5260,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1913,(R Z7324 u16 16),Z1913,Z1913⟩,(R u63 (R u23 Z2805 23) 63)⟩,⟨⟨Z263,Z4361,Z263,Z263⟩,⟨(R u23 Z1168 23),Z5457,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u120 Z2091 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u65 Z437 65),Z4668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1441 90),Z5762,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u45 Z2301 45),Z3589⟩,⟨⟨(R u45 Z634 45),Z4941,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6879,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3793⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,⟨Z1019,Z5298,Z1019,Z1019⟩,⟨Z1976,(R Z7356 u16 16),Z1976,Z1976⟩,(R u60 Z2949 60)⟩,⟨⟨(R u23 Z308 23),Z4508,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 Z1281 90),Z5492,(R u90 Z1281 90),(R u90 Z1281 90)⟩,Z2177,Z3392⟩,⟨⟨(R u90 Z505 90),Z4772,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 Z1500 94),Z5826,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u45 Z2330 45),Z3639⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4996,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1755,(R Z6934 u88 88),Z1755,Z1755⟩,(R u49 Z2578 49),Z3859⟩⟩,⟨⟨⟨Z173,Z4248,Z173,Z173⟩,⟨(R Z1091 u87 87),Z5361,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2035,(R Z7426 u88 88),Z2035,Z2035⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R Z350 u87 87),Z4554,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5681,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u107 Z2226 107),Z3452⟩,⟨⟨(R u107 Z554 107),Z4839,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1576 63),(R Z6262 u16 16),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R Z2381 u78 78),Z3680⟩,⟨⟨Z812,Z5023,Z812,Z812⟩,⟨(R u43 Z1793 43),(R Z7058 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2651 u56 56),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28140 ok28140)
