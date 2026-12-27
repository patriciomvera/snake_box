import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s37408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 8707709976289488486564) (lf 918839882200645662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634004080183119200394) (lf 116012436914236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792429645) (lf 129754720993336) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 954873083708735560) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 104463000387596) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 14295408773) (lf 837769590141796387) (lf 14295408773) (lf 14295408773)) (node (lf 106115557187757) (lf 9298239977124063477814) (lf 106115557187757) (lf 106115557187757)) (node (lf 1663131) (lf 801737501433020464) (lf 1663131) (lf 1663131)) (lf 1121530463204868280)) (node (node (lf 160531180961796) (lf 1117002671837872200) (lf 160531180961796) (lf 160531180961796)) (node (lf 97926681115941660810297348) (lf 9298276011418640646208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 13960003622) (lf 7449944167) (lf 7449944167)) (lf 3424537))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 4228210703) (lf 1008918473160097822) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871693) (lf 936826796945555464) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 107764890763326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 105557613084702) (lf 13758472331) (lf 13758472331)) (node (lf 105015642742935) (lf 1117009267364134996) (lf 105015642742935) (lf 105015642742935)) (node (lf 679959) (lf 6936714440123032567822) (lf 679959) (lf 679959)) (lf 13724936101522781798484)) (node (node (lf 1261038683465875464) (lf 864793387331960867) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091053) (lf 9298059835337991585850) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818520) (lf 855787294031331388) (lf 193520556818520) (lf 193520556818520)) (lf 68727732084797)) (node (node (lf 1035927981061849222) (lf 1135020366734786638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528711) (lf 9298239987019668127816) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 107763548586026) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 1117024657037197342) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858300559) (lf 936845488643506184) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 1099008065410072684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5301854223) (lf 136352529055774) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184567) (lf 9297996782744185028662) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 104463134605326) (lf 6510288981) (lf 6510288981)) (lf 16443547861)) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 105565935583414) (lf 9150593969139103825978) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876163) (lf 15973220462) (lf 1876163) (lf 1876163)) (lf 139104597409980)) (node (node (lf 12416589961) (lf 1135043458626453624) (lf 12416589961) (lf 12416589961)) (node (lf 12101532535098123534404) (lf 9298113889528636407886) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789388489) (lf 1062963873080770608) (lf 132506789388489) (lf 132506789388489)) (lf 3244349))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (node (lf 16443187379) (lf 927843789363068986) (lf 16443187379) (lf 16443187379)) (node (lf 132505178579145) (lf 738678309214519308) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107217)) (node (node (lf 149536802701320) (lf 116559776604244) (lf 149536802701320) (lf 149536802701320)) (node (lf 105015911276715) (lf 8265060179407863906358) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 1062963871201722388) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2039929)) (node (node (lf 10551960982613777399830) (lf 1008911880586788928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305118384) (lf 9150503900445091135552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1044949473765949476) (lf 7047258149) (lf 7047258149)) (lf 3514795)) (node (node (lf 837764100167843978) (lf 927841584031383582) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560226109437932765320) (lf 14161117196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 104465550524466) (lf 7181262891) (lf 7181262891)) (lf 3375433)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288686631) (lf 1080969471201902622) (lf 3288686631) (lf 3288686631)) (node (lf 59928551710733) (lf 116012436930622) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 8707718990081450033212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 1135017068803883080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 1062963870664851468) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577880243)) (node (node (lf 188423) (lf 864791194952532022) (lf 188423) (lf 188423)) (node (lf 16980091067) (lf 7600923351756606799930) (lf 16980091067) (lf 16980091067)) (node (lf 6510321741) (lf 114361021759536) (lf 6510321741) (lf 6510321741)) (lf 8389615675)) (node (node (lf 1417381) (lf 954875282128011340) (lf 1417381) (lf 1417381)) (node (lf 112713432342661) (lf 9298077857433082495048) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 96768432144426) (lf 7449927751) (lf 7449927751)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 7449403407) (lf 954876376337989662) (lf 7449403407) (lf 7449403407)) (node (lf 130305886822541) (lf 738678308946083848) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 8781695118660283990078) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 112161125400606) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 1135030262943416416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 936842190511226894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664576213)) (node (node (lf 1261056277933637640) (lf 900822190994817082) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 35738356244511) (lf 8855355991966666555450) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101264032) (lf 1071960076145508412) (lf 15101264032) (lf 15101264032)) (lf 14020088513050675347548)) (node (node (lf 12416589991) (lf 1080980471888609364) (lf 12416589991) (lf 12416589991)) (node (lf 13893181639) (lf 8265096220299510841420) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 130853293113386) (lf 62129454227529) (lf 62129454227529)) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 63225878470707) (lf 864791195556511798) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717199) (lf 936852085713371144) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 129757942218856) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13825597578) (lf 100067102187574) (lf 13825597578) (lf 13825597578)) (node (lf 2039993) (lf 7822284278442500816950) (lf 2039993) (lf 2039993)) (node (lf 6510288969) (lf 1062963870799069198) (lf 6510288969) (lf 6510288969)) (lf 8121147495)) (node (node (lf 10403094669) (lf 1135009371618508858) (lf 10403094669) (lf 10403094669)) (node (lf 11806208975238779568176) (lf 9298276008120105762874) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 93469494558756) (lf 1892547) (lf 1892547)) (lf 16779231470)) (node (node (lf 828759099600830600) (lf 109962706092062) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614661) (lf 9298276019115222040654) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 9003074054247129382960) (lf 15638241481) (lf 15638241481)) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443138197) (lf 1116994973712973882) (lf 16443138197) (lf 16443138197)) (node (lf 1080978823360118984) (lf 10738565132) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507191877809)) (node (node (lf 10134659219) (lf 123156845822019) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 8265069186607118663734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 792723705108496420) (lf 761883) (lf 761883)) (lf 13872496543863466164312)) (node (node (lf 15101075617) (lf 1080969474624847936) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 8855365002464456196160) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 127554355527716) (lf 6778560549) (lf 6778560549)) (lf 3293453)) (node (node (lf 97318390292645) (lf 1116992771199516702) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 129756533358700) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 134152364916786) (lf 15906726059) (lf 15906726059)) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 3288653839) (lf 927851479636181022) (lf 3288653839) (lf 3288653839)) (node (lf 12249124496039062568972) (lf 15570985064) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823949) (lf 1044949475376562236) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 11543273502) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 1080976072298594380) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070630109332) (lf 134149814779916) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 68727597867123)) (node (node (lf 12282159251) (lf 954870335600754742) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 9150449853951027707962) (lf 1581245) (lf 1581245)) (node (lf 8389369933) (lf 846774597218435122) (lf 8389369933) (lf 8389369933)) (lf 16980599019)) (node (node (lf 11611185285) (lf 1080976073842098252) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 9150512912042392404040) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 101166478721066) (lf 16577798375) (lf 16577798375)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567661928462) (lf 1135020364117164062) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1062962225558880396) (lf 882793497022201864) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929871) (lf 130854635290686) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2080497675) (lf 116561319460894) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023607) (lf 7084387493895012302902) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777815) (lf 96766553096206) (lf 1777815) (lf 1777815)) (lf 139104933028053)) (node (node (lf 2080595979) (lf 918841538850160698) (lf 2080595979) (lf 2080595979)) (node (lf 4228341815) (lf 8855364999165921312826) (lf 4228341815) (lf 4228341815)) (node (lf 876645) (lf 1062957274937262148) (lf 876645) (lf 876645)) (lf 114852565098911132447113276)) (node (node (lf 15637880999) (lf 1080987068958376032) (lf 15637880999) (lf 15637880999)) (node (lf 13893165191) (lf 8855446073854818779212) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044872) (lf 101166881374256) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 12550856883) (lf 954863188104085558) (lf 12550856883) (lf 12550856883)) (node (lf 1071970524325265550) (lf 107761266884616) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913457) (lf 134156257230956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288457229) (lf 107214867365946) (lf 3288457229) (lf 3288457229)) (node (lf 34638710399019) (lf 9298023804341949300790) (lf 34638710399019) (lf 34638710399019)) (node (lf 729161) (lf 127552879132686) (lf 729161) (lf 729161)) (lf 2040055)) (node (node (lf 12684894357) (lf 918839882200645667) (lf 12684894357) (lf 12684894357)) (node (lf 1441187619047669808) (lf 8265042170506912530496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 97867541135396) (lf 1925283) (lf 1925283)) (lf 137455464202430)) (node (node (lf 1044936280432230536) (lf 123156845821982) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035269) (lf 9298239993616737894484) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 101167015591986) (lf 16712016073) (lf 16712016073)) (lf 3522881))) (node (node (node (lf 4899020805) (lf 3473785) (lf 4899020805) (lf 4899020805)) (node (lf 16443187365) (lf 927847087897952320) (lf 16443187365) (lf 16443187365)) (node (lf 696403) (lf 91268860657676) (lf 696403) (lf 696403)) (lf 132506789224625)) (node (node (lf 5704425491) (lf 131952938975299) (lf 5704425491) (lf 5704425491)) (node (lf 9224218816401005428890) (lf 8265096208204882935862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 114360350670886) (lf 1007691) (lf 1007691)) (lf 13872496543862660726840)) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8855392024062220468288) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 6936741474914936373286) (lf 15638241445) (lf 15638241445)) (lf 3457297)) (node (node (lf 130303739125925) (lf 918836583665713182) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 14161313828) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 103366441533496) (lf 16846250155) (lf 16846250155)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 7449485327) (lf 1117002666804314142) (lf 7449485327) (lf 7449485327)) (node (lf 130306155323595) (lf 720652915320127496) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 129754989428796) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 102265520603166) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 1117005968829251662) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 846764700405825550) (lf 974937) (lf 974937)) (lf 68727597867093)) (node (node (lf 3825393685) (lf 1080971125167358006) (lf 3825393685) (lf 3825393685)) (node (lf 16980123837) (lf 7822320309438543102010) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 114361558630456) (lf 1843297) (lf 1843297)) (lf 2056379)) (node (node (lf 10847144912192639614982) (lf 1135019269370642508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 9298113886230101524552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 103365502009386) (lf 16040911015) (lf 16040911015)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 925745) (lf 1135023662652096542) (lf 925745) (lf 925745)) (node (lf 12322848423038629232654) (lf 1098966279136378888) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13503521126143666995278) (lf 129755526299716) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 253967) (lf 123158389325854) (lf 253967) (lf 253967)) (node (lf 12953526455) (lf 7822257256844736544822) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 101164599672846) (lf 2023623) (lf 2023623)) (lf 16712114389)) (node (node (lf 10404224882845061103626) (lf 927848738104918074) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691405495) (lf 8855392020763685584954) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 1062977066146562152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105000128748)) (node (node (lf 15637815461) (lf 1135030264486920288) (lf 15637815461) (lf 15637815461)) (node (lf 40136939708425) (lf 9298239989218691383372) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 8781505959779352690736) (lf 136904835915977) (lf 136904835915977)) (lf 3178809))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 16308986035) (lf 1135007173199233078) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573321) (lf 134149546344456) (lf 123709085573321) (lf 123709085573321)) (lf 1657386792662171696)) (node (node (lf 149534520999944) (lf 107215270019136) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638576115755) (lf 8855337975369133785142) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1062937482922655764) (lf 16711885013) (lf 16711885013)) (lf 16577880247)) (node (node (lf 103364831690892) (lf 927847087293972544) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115691389105) (lf 7600977398250670227520) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 8560145024297365651492) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 7181131819) (lf 837769590141796382) (lf 7181131819) (lf 7181131819)) (node (lf 119311039013001) (lf 9298276029010826690656) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 103366038880306) (lf 7315742795) (lf 7315742795)) (lf 3293509))) (node (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 1098981675520901284) (lf 1116998272247857216) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1728707) (lf 7010564465713276665868) (lf 1728707) (lf 1728707)) (lf 1085497268139327664)) (node (node (lf 14295408787) (lf 136350985551939) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656265465914) (lf 8855446061760190873654) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728715) (lf 846770199171924010) (lf 1728715) (lf 1728715)) (lf 1121531563521933496)) (node (node (lf 1368227) (lf 954873085252239432) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 96768163708966) (lf 16443547845) (lf 16443547845)) (lf 3178773)) (node (node (lf 130304812916909) (lf 1080966172666970142) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 116012436815920) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1062963873617641528) (lf 68727060930667) (lf 68727060930667)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 927847081589604382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 12617146428) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 130854232637496) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 31339772796967) (lf 1008916279237279816) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 936856484028383244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332147)) (node (node (lf 1237015) (lf 837769597188259894) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 9298276005921082507318) (lf 12953559227) (lf 12953559227)) (node (lf 2056347) (lf 828759099197292592) (lf 2056347) (lf 2056347)) (lf 2056315)) (node (node (lf 160535408844834) (lf 1135017068199903304) (lf 160535408844834) (lf 160535408844834)) (node (lf 97926681115943859833552900) (lf 7822338331533634011208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 127554489745446) (lf 7986815079) (lf 7986815079)) (lf 3473689))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 7449600043) (lf 1080976068271767582) (lf 7449600043) (lf 7449600043)) (node (lf 130306155323589) (lf 8559928836122088685576) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 1062963874020294718) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835723) (lf 107215269134366) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010591510958326464662) (lf 1135023665873649748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 90169483231246) (lf 974919) (lf 974919)) (lf 139104933028083)) (node (node (lf 1261056275651919880) (lf 864793393975787578) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 7600977394952135344186) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 882808891795603516) (lf 123709622460577) (lf 123709622460577)) (lf 68727732019261)) (node (node (lf 11879637157) (lf 1135020368882270286) (lf 11879637157) (lf 11879637157)) (node (lf 6912860231) (lf 9298276015816687157320) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642343) (lf 13960036394) (lf 66528037642343) (lf 66528037642343)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 16174817457) (lf 1135039055815114782) (lf 16174817457) (lf 16174817457)) (node (lf 131405666967751) (lf 96766150443016) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 15839395948) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597698182) (lf 138549404860446) (lf 9597698182) (lf 9597698182)) (node (lf 16711622839) (lf 7379562420672666271798) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 936856484162600974) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618513108)) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 9298167921729048674362) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 16375873652) (lf 1876131) (lf 1876131)) (lf 16846348479)) (node (node (lf 15637881009) (lf 100067101294622) (lf 15637881009) (lf 15637881009)) (node (lf 12101460469257547055112) (lf 9150593980134220103758) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175145189) (lf 1071971072335527984) (lf 16175145189) (lf 16175145189)) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 16443220147) (lf 954865387127341114) (lf 16443220147) (lf 16443220147)) (node (lf 132506252353741) (lf 792721504743063564) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107185)) (node (node (lf 3422724115) (lf 116561320181844) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 8855355989767643299894) (lf 105015911211163) (lf 105015911211163)) (node (lf 778333) (lf 127553281785876) (lf 778333) (lf 778333)) (lf 66528440393785)) (node (node (lf 10551960982613777399822) (lf 1008911876090257472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305118368) (lf 9298077853035035983936) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 1062963872275464228) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 1053944578930204834) (lf 954863182198259742) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262138234951729288) (lf 14161133582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 107764085456946) (lf 16040960235) (lf 16040960235)) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 3288686607) (lf 1116998268757737502) (lf 3288686607) (lf 3288686607)) (node (lf 59928551661581) (lf 14161576004) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 104466221613116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 107215269134371) (lf 11476770955) (lf 11476770955)) (node (lf 93696104703966975552176150) (lf 927853684967718988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 1071971069919608844) (lf 134704470204565) (lf 134704470204565)) (lf 16846315699)) (node (node (lf 450583) (lf 878307492667850806) (lf 450583) (lf 450583)) (node (lf 12685107373) (lf 7822284280641524072506) (lf 12685107373) (lf 12685107373)) (node (lf 8389402717) (lf 1071953479075741744) (lf 8389402717) (lf 8389402717)) (lf 8255266875)) (node (node (lf 15369347237) (lf 954875284275494988) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 7822347338732888768584) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 8560090984400371990570) (lf 7449927719) (lf 7449927719)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 7449600015) (lf 1008919572671741982) (lf 7449600015) (lf 7449600015)) (node (lf 1062963875027697860) (lf 792721504474628104) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298226494919463764140) (lf 127556100358206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758734477) (lf 112163272884254) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651826838) (lf 1117024660526923888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 93468018163726) (lf 1777875) (lf 1777875)) (lf 16980549875)) (node (node (lf 1261056277933621256) (lf 900827140340645946) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592311) (lf 9150503897146556252218) (lf 4362592311) (lf 4362592311)) (node (lf 15101198496) (lf 1098981673909780540) (lf 15101198496) (lf 15101198496)) (lf 14020088513050675347516)) (node (node (lf 11879637129) (lf 1117009268907638868) (lf 11879637129) (lf 11879637129)) (node (lf 15503794375) (lf 8855392030659290234956) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 134151828045866) (lf 66528037642313) (lf 66528037642313)) (lf 3522863))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357227327522) (lf 900819992575541302) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1071971074416656582) (lf 103363220307976) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1974385) (lf 130857453863016) (lf 1974385) (lf 1974385))) (node (node (lf 13825597574) (lf 100067101401142) (lf 13825597574) (lf 13825597574)) (node (lf 16711688377) (lf 8265006136212335362102) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 1071971070053826574) (lf 8120967257) (lf 8120967257)) (lf 8121147447)) (node (node (lf 12684845205) (lf 1135014320964337722) (lf 12684845205) (lf 12684845205)) (node (lf 11806208975238779568176) (lf 7527172407557188288576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 9002803831672416895012) (lf 1892515) (lf 1892515)) (lf 16779231422)) (node (node (lf 1044936280432230564) (lf 112161729380382) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035271) (lf 8855446078252865290324) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 129754184122416) (lf 136905372803273) (lf 136905372803273)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 12685090981) (lf 1135009372222488634) (lf 12685090981) (lf 12685090981)) (node (lf 1080987069898670284) (lf 936838891842076684) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 123158389948512) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 8855364996966898057270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778315) (lf 846766900637040676) (lf 778315) (lf 778315)) (lf 13872496543863466164280)) (node (node (lf 15033958561) (lf 1080971125838446656) (lf 15033958561) (lf 15033958561)) (node (lf 565315) (lf 9150512907644345892928) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 129753378816036) (lf 15906709733) (lf 15906709733)) (lf 3375377)) (node (node (lf 97318390292621) (lf 1135007169977434142) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1310803) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 936852088934596664) (lf 16846282987) (lf 16846282987)) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 7449485351) (lf 954873077803057182) (lf 7449485351) (lf 7449485351)) (node (lf 12249124504285601153036) (lf 15838576723) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823917) (lf 1098992670905106492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 13087637534) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 1117004869317623884) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 738678309348737038) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528306159701)) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 9298023806540972556346) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 855781796473192498) (lf 794719) (lf 794719)) (lf 16980598971)) (node (node (lf 15369347237) (lf 1117004868713644108) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 9298086864632337252424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 936852087995072554) (lf 15638257863) (lf 15638257863)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 1008922871206674462) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 114359947821064) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211051) (lf 1062963874422947908) (lf 7584211051) (lf 7584211051))) (node (node (lf 122891) (lf 123151745048606) (lf 122891) (lf 122891)) (node (lf 8120639543) (lf 7379535399074901999670) (lf 8120639543) (lf 8120639543)) (node (lf 1728711) (lf 97866064740366) (lf 1728711) (lf 1728711)) (lf 16980582645)) (node (node (lf 3959676955) (lf 927843783054671907) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 9150512904345811009594) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 13154648132) (lf 876647) (lf 876647)) (lf 14020088509751603462204)) (node (node (lf 15637733513) (lf 1117015863829921888) (lf 15637733513) (lf 15637733513)) (node (lf 8486430125394151096454) (lf 9150593979034708475980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 103365904662576) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3326259))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 1008906383632629814) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 13959757832) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 134156391448686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288457225) (lf 105564659515427) (lf 3288457225) (lf 3288457225)) (node (lf 33539064487979) (lf 7600959378354602573878) (lf 33539064487979) (lf 33539064487979)) (node (lf 991321) (lf 129751902421006) (lf 991321) (lf 991321)) (lf 16712130791)) (node (node (lf 12684894349) (lf 918839888039215168) (lf 12684894349) (lf 12684894349)) (node (lf 1441187618913452080) (lf 8855337980866691924032) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990851) (lf 6936804524210208047140) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 1044936280432214152) (lf 131952938975262) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912455598217) (lf 9298276022413756923988) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 7010609522600271380530) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3547567))) (node (node (node (lf 598025) (lf 3506553) (lf 598025) (lf 598025)) (node (lf 16443187349) (lf 954868685662224448) (lf 16443187349) (lf 16443187349)) (node (lf 942163) (lf 936842190377009164) (lf 942163) (lf 942163)) (lf 1085498367919587504)) (node (node (lf 5704425477) (lf 131954482970736) (lf 5704425477) (lf 5704425477)) (node (lf 1548349) (lf 8855392018564662329398) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 792727003643379754) (lf 614427) (lf 614427)) (lf 13872496542763149099064)) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9150539929242110165056) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7010528451209908797478) (lf 16443613413) (lf 16443613413)) (lf 3490065)) (node (node (lf 130303739125901) (lf 927843783054671902) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 11409186858) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 936853188446240824) (lf 15772246187) (lf 15772246187)) (lf 3375437)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 4228210727) (lf 1135017065582231582) (lf 4228210727) (lf 4228210727)) (node (lf 114912724082829) (lf 936825697433911304) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 130854501072956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167489035) (lf 107214866432030) (lf 5167489035) (lf 5167489035)) (node (lf 105015642841255) (lf 1135020367338766414) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 855771899660582926) (lf 729111) (lf 729111)) (lf 66528306045013)) (node (node (lf 3825393673) (lf 1135007169977434147) (lf 3825393673) (lf 3825393673)) (node (lf 1548461) (lf 8265042167208377647162) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348696) (lf 1062950677867495480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846315707)) (node (node (lf 12282290311) (lf 954876383787122766) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 9150593976835685220424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 8560145027595900534826) (lf 16577781927) (lf 16577781927)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 1080987063388209182) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339945998) (lf 10738532360) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 130855037943876) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301854223) (lf 131952334995486) (lf 5301854223) (lf 5301854223)) (node (lf 1515703) (lf 8264979114614571089974) (lf 1515703) (lf 1515703)) (node (lf 2023575) (lf 936852086116024334) (lf 2023575) (lf 2023575)) (lf 139104664461525)) (node (node (lf 1269907) (lf 954870335869190202) (lf 1269907) (lf 1269907)) (node (lf 12953575611) (lf 9150539925943575281722) (lf 12953575611) (lf 12953575611)) (node (lf 1892581) (lf 15570567272) (lf 1892581) (lf 1892581)) (lf 139105000128700)) (node (node (lf 12416491657) (lf 1117024659922944112) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 9298276018015710412876) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016103) (lf 936856486444302384) (lf 16712016103) (lf 16712016103)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 864793394579767354) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 720654015100207116) (lf 132505178595529) (lf 132505178595529)) (lf 1657386792662138928)) (node (node (lf 1225005487863463944) (lf 109962706837576) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 94905178124558541550665754) (lf 9150485880549023481910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 96766955749396) (lf 15101272265) (lf 15101272265)) (lf 2023655)) (node (node (lf 103364428988556) (lf 927848738507571264) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691389089) (lf 7822338327135587500096) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315726437) (lf 104464611000356) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 10994736881380117200906) (lf 864791188308672542) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 9298276037806919712880) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 7231979458684443410482) (lf 7315742763) (lf 7315742763)) (lf 3342661))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 1098981675520901268) (lf 1135012670757371968) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1990867) (lf 97865930522636) (lf 1990867) (lf 1990867)) (lf 7986913395)) (node (node (lf 1220741) (lf 136352529481848) (lf 1220741) (lf 1220741)) (node (lf 173731159187514) (lf 9150593966940080570422) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056403) (lf 855777398426681386) (lf 2056403) (lf 2056403)) (lf 1121531563521802424)) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 46734143692805) (lf 9298167925027583557696) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 7010609516003201613862) (lf 16443547813) (lf 16443547813)) (lf 3293461)) (node (node (lf 130304007577741) (lf 1116994970222805022) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 14161412144) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1098992670636671032) (lf 68726792478797) (lf 68726792478797)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 954868679756480542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 14161510460) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 134152767569976) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (node (lf 31339772698647) (lf 1080973873275338824) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 107761535320076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 188435) (lf 837769590745808950) (lf 188435) (lf 188435)) (node (lf 12685107373) (lf 7379562422871689527354) (lf 12685107373) (lf 12685107373)) (node (lf 137453047988378) (lf 846773497706807344) (lf 137453047988378) (lf 137453047988378)) (lf 8389615731)) (node (node (lf 1315106069256880132) (lf 1135017070347386952) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111747322053) (lf 8855355999663247949896) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 129753513033766) (lf 7047274567) (lf 7047274567)) (lf 3490073))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449436175) (lf 1117004865827602462) (lf 7449436175) (lf 7449436175)) (node (lf 114912724033677) (lf 8707502788712033533960) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 13960200254) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 109962102112286) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 1080987067414872160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 936839991487938574) (lf 581655) (lf 581655)) (lf 136905641320661)) (node (node (lf 1261056277933637652) (lf 864793387533336634) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35738356244535) (lf 7822338323837052616762) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264080) (lf 114361827065916) (lf 15101264080) (lf 15101264080)) (lf 68727329366077)) (node (node (lf 11208532105) (lf 1008922875703066708) (lf 11208532105) (lf 11208532105)) (node (lf 5302181895) (lf 7822347340931912024140) (lf 5302181895) (lf 5302181895)) (node (lf 62129454243913) (lf 127554758180906) (lf 62129454243913) (lf 62129454243913)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 131954281685164) (lf 1135043453861691422) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858267791) (lf 97865662087176) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 15973613678) (lf 16040943823) (lf 16040943823))) (node (node (lf 113259295359110) (lf 138551552344094) (lf 113259295359110) (lf 113259295359110)) (node (lf 1581241) (lf 7527136373262611120182) (lf 1581241) (lf 1581241)) (node (lf 8120901717) (lf 107761669537806) (lf 8120901717) (lf 8120901717)) (lf 2023543)) (node (node (lf 10805797013) (lf 1116994973108994106) (lf 10805797013) (lf 10805797013)) (node (lf 35738356260913) (lf 9150666026733141884986) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 7010528450110397169700) (lf 1925351) (lf 1925351)) (lf 16846282943)) (node (node (lf 15637815433) (lf 102266124582942) (lf 15637815433) (lf 15637815433)) (node (lf 12101532535098123534344) (lf 9150666037728258162766) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835899593) (lf 13960085552) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 12013838485) (lf 1008908582655885370) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353737) (lf 855771899526365196) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 1812127763) (lf 123156845821987) (lf 1812127763) (lf 1812127763)) (node (lf 138001528610987) (lf 9150503894947532996662) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 129752305074196) (lf 761931) (lf 761931)) (lf 66528440295481)) (node (node (lf 10551960982613777367054) (lf 1008913531800387648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194305052832) (lf 7822347334334842257472) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 1098992669294493732) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 1053936882281627786) (lf 1008906378532012062) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 116011631378500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 13960101938) (lf 16846266603) (lf 16846266603)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 7449485355) (lf 1135012667535654942) (lf 7449485355) (lf 7449485355)) (node (lf 12249124504285601153092) (lf 129756331606111) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 130307900154029) (lf 936856487249608764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 11543011358) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 954875282731991116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 13959790604) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9224480056519836713138)) (node (node (lf 2080563219) (lf 918841538581725238) (lf 2080563219) (lf 2080563219)) (node (lf 16980091067) (lf 8265006138411358617658) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 1098975076840013872) (lf 6241820749) (lf 6241820749)) (lf 2072827)) (node (node (lf 1351813) (lf 1008918477656555596) (lf 1351813) (lf 1351813)) (node (lf 117111478853765) (lf 8265069196502723313736) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 8707664936990316838954) (lf 6912794663) (lf 6912794663)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 11142328842870677880846) (lf 1080977167783411742) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 936861435992506508) (lf 846764700003172360) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9298240007367613317292) (lf 8781713133058793504830) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 113260637044766) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 1135039059036438640) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 7010555459613533536270) (lf 1777863) (lf 1777863)) (lf 16443662549)) (node (node (lf 1269787) (lf 918836583665713187) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 9298077849736501100602) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709555343520) (lf 12617777212) (lf 123709555343520) (lf 123709555343520)) (lf 14020088513050675216444)) (node (node (lf 15637815463) (lf 1135023667417153620) (lf 15637815463) (lf 15637815463)) (node (lf 13490512007) (lf 9150539935839179931724) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040712) (lf 97868346441776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162419))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11289920813158002606098) (lf 918834391085056054) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 936862535504150670) (lf 104462731952136) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946281) (lf 134155988795496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 107214598930486) (lf 113259295359110) (lf 113259295359110)) (node (lf 1531963) (lf 8855301946572114755638) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 1098992667818098702) (lf 794713) (lf 794713)) (lf 7986798647)) (node (node (lf 12684845197) (lf 900825489529700416) (lf 12684845197) (lf 12684845197)) (node (lf 1441187619047702584) (lf 7600959383852160712768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 96768029491236) (lf 1990891) (lf 1990891)) (lf 16779165886)) (node (node (lf 1044931881714614408) (lf 113261241024542) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455614601) (lf 9150593983432754987092) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081641) (lf 130853695766576) (lf 16712081641) (lf 16712081641)) (lf 3473729))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 12685090965) (lf 900825490133680192) (lf 12685090965) (lf 12685090965)) (node (lf 1080987069898670280) (lf 90169349013516) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 131952938975267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 9150512902146787754038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 680011) (lf 11007164452) (lf 680011) (lf 680011)) (lf 13872496543863466033208)) (node (node (lf 1335331) (lf 1116999922857476160) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9298086860234290741312) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 130852890460196) (lf 16443580645) (lf 16443580645)) (lf 3408145)) (node (node (lf 130304007577771) (lf 864793387331960862) (lf 130304007577771) (lf 130304007577771)) (node (lf 7181279307) (lf 1728672) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 8781496956978144444472) (lf 16040943819) (lf 16040943819)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 4228259855) (lf 1008916274136809502) (lf 4228259855) (lf 4228259855)) (node (lf 12249124504285601103884) (lf 15839420524) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091597) (lf 13960183868) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476885643) (lf 100066497314846) (lf 11476885643) (lf 11476885643)) (node (lf 105015777091751) (lf 954876382243618894) (lf 105015777091751) (lf 105015777091751)) (node (lf 778329) (lf 792721504877281294) (lf 778329) (lf 778329)) (lf 68727329415253)) (node (node (lf 100065692762246) (lf 1008913531129298998) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559213) (lf 7527172404258653405242) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 846777895753318456) (lf 778319) (lf 778319)) (lf 2056435)) (node (node (lf 1368103) (lf 1117004870861127756) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8265096218100487585864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 8560136020396645777450) (lf 15638257831) (lf 15638257831)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 532529) (lf 1080980466318344222) (lf 532529) (lf 532529)) (node (lf 1695823) (lf 1062937482117349384) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 13960249412) (lf 7584211047) (lf 7584211047))) (node (node (lf 2080497671) (lf 123156241842206) (lf 2080497671) (lf 2080497671)) (node (lf 8120705081) (lf 7527109351664846848054) (lf 8120705081) (lf 8120705081)) (node (lf 2023635) (lf 7010591488410552565774) (lf 2023635) (lf 2023635)) (lf 136905641205973)) (node (node (lf 3959644179) (lf 927843788759089210) (lf 3959644179) (lf 3959644179)) (node (lf 4228341791) (lf 9298086856935755857978) (lf 4228341791) (lf 4228341791)) (node (lf 942183) (lf 129756332032108) (lf 942183) (lf 942183)) (lf 139105067245805)) (node (node (lf 12416589989) (lf 1117015865977405536) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 9298167931624653324364) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 8560145030894435418160) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 1080963977670688822) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573325) (lf 127552476479496) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792662171752)) (node (node (lf 3288440841) (lf 105564660326464) (lf 3288440841) (lf 3288440841)) (node (lf 33539064487963) (lf 7822320307239519846454) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272277) (lf 130851414065166) (lf 15101272277) (lf 15101272277)) (lf 16712130743)) (node (node (lf 87971266199692) (lf 918839882200670272) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691421873) (lf 9150485886046581620800) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990819) (lf 936852087592419364) (lf 1990819) (lf 1990819)) (lf 3227907)) (node (node (lf 1400875) (lf 136350985551902) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 9150666047623862812768) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 8560136024794692288562) (lf 1925227) (lf 1925227)) (lf 3178821))) (node (node (node (lf 13490004103) (lf 3539321) (lf 13490004103) (lf 13490004103)) (node (lf 16443023509) (lf 1008911881190768704) (lf 16443023509) (lf 16443023509)) (node (lf 679955) (lf 93467883945996) (lf 679955) (lf 679955)) (lf 1085498367919390896)) (node (node (lf 1243039678052057092) (lf 136350985551907) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 9150539923744552026166) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 801734202898137130) (lf 1007643) (lf 1007643)) (lf 136905641107641)) (node (node (lf 417827) (lf 927851485340483656) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9298113881832055013440) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 93469628776486) (lf 15906676933) (lf 15906676933)) (lf 3522833)) (node (node (lf 97318390243469) (lf 954865381221548062) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 14161362986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 104465953177656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 1204363) (lf 1204363)) (node (lf 2886000655) (lf 927853678659469342) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871749) (lf 76974940848136) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 134153036005436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1207006482449645572) (lf 105557411520542) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642841239) (lf 1008922876307046484) (lf 105015642841239) (lf 105015642841239)) (node (lf 680007) (lf 1098966279539032078) (lf 680007) (lf 680007)) (lf 68727329300565)) (node (node (lf 3825377289) (lf 1135007169977540662) (lf 3825377289) (lf 3825377289)) (node (lf 16980091053) (lf 8855337977568157040698) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1071957877122252856) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846250171)) (node (node (lf 15503646887) (lf 1008919579315667022) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8707718980185845383210) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1117015860944044062) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879339913230) (lf 90169080578056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192090831) (lf 134153572876356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647183) (lf 131954482479134) (lf 647183) (lf 647183)) (node (lf 16711622839) (lf 8855274924974350483510) (lf 16711622839) (lf 16711622839)) (node (lf 1108004269683425430) (lf 103363622961166) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16980549861)) (node (node (lf 1269899) (lf 1008908582051905594) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 9298113878533520130106) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1099008062188847212) (lf 1925349) (lf 1925349)) (lf 139105000063164)) (node (node (lf 15637880997) (lf 1117024662070427760) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745221) (lf 8855392031758801862734) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 107763951239216) (lf 15638257865) (lf 15638257865)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 12685090995) (lf 900822191598796858) (lf 12685090995) (lf 12685090995)) (node (lf 132506252353743) (lf 936826797213990924) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792527921200)) (node (node (lf 149536802717708) (lf 112161730093132) (lf 149536802717708) (lf 149536802717708)) (node (lf 94905178124558541550600218) (lf 9298059833138968330294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711950553) (lf 103364025614356) (lf 16711950553) (lf 16711950553)) (lf 2023607)) (node (node (lf 103364831641740) (lf 954870336271843392) (lf 103364831641740) (lf 103364831641740)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852597349) (lf 936856485638996004) (lf 7852597349) (lf 7852597349)) (lf 3326211)) (node (node (lf 102815948431499) (lf 900819985864507422) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 14161084424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 8560145031993947045938) (lf 7449960491) (lf 7449960491)) (lf 3293511))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675118133396) (lf 918844286689706056) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728659) (lf 936852085981806604) (lf 1728659) (lf 1728659)) (lf 7852679219)) (node (node (lf 14295408773) (lf 138550008840227) (lf 14295408773) (lf 14295408773)) (node (lf 173731159212093) (lf 9298167919530025418806) (lf 173731159212093) (lf 173731159212093)) (node (lf 1728667) (lf 1062942981286101034) (lf 1728667) (lf 1728667)) (lf 9187586568371679461560)) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 9150666030031676768320) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 103365233573926) (lf 15369543845) (lf 15369543845)) (lf 3375385)) (node (node (lf 130303739076749) (lf 1135009369000722462) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 12348710968) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 13960151096) (lf 68727060930661) (lf 68727060930661)) (lf 3539277))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 8707709976289488437388) (lf 1008911876090232862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 12617244732) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 8560145037491505184828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 1117002670294368328) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1044949472155336716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846348531)) (node (node (lf 253975) (lf 878304194132918326) (lf 253975) (lf 253975)) (node (lf 1548475) (lf 7527136375461634375738) (lf 1548475) (lf 1548475)) (node (lf 6510321749) (lf 855780696961564720) (lf 6510321749) (lf 6510321749)) (lf 8389615723)) (node (node (lf 1315106069256880132) (lf 927853686511222860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125907840344261) (lf 9150503904843137646664) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 130853024677926) (lf 7047274535) (lf 7047274535)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 7449600039) (lf 1135019264605519902) (lf 7449600039) (lf 7449600039)) (node (lf 130306155323533) (lf 78074452492296) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 8707908142365311565886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 109964249595934) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 1117015864433901664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 91268994875406) (lf 974871) (lf 974871)) (lf 16712114419)) (node (node (lf 10330573028832359645192) (lf 878307492936286266) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362592315) (lf 8265060181606887161914) (lf 4362592315) (lf 4362592315)) (node (lf 123709555343520) (lf 1044938478381236284) (lf 123709555343520) (lf 123709555343520)) (lf 68726792364093)) (node (node (lf 15637733541) (lf 1008922877850550356) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 9298086866831360507980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 129753781469226) (lf 66528037642341) (lf 66528037642341)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 837769597792239670) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 101164197019656) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 16376266868) (lf 16040911055) (lf 16040911055))) (node (node (lf 113259295359110) (lf 100067101294627) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711688377) (lf 7600923349557583544374) (lf 16711688377) (lf 16711688377)) (node (lf 729173) (lf 1044949472289554446) (lf 729173) (lf 729173)) (lf 8121147507)) (node (node (lf 10805797005) (lf 1116999922454822970) (lf 10805797005) (lf 10805797005)) (node (lf 35738356228145) (lf 9298239979323086733370) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 936842191987621924) (lf 1990887) (lf 1990887)) (lf 16577847487)) (node (node (lf 15637880969) (lf 105564659515422) (lf 15637880969) (lf 15637880969)) (node (lf 12101532535098123517960) (lf 9298239990318203011150) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712016101) (lf 127555160834096) (lf 16712016101) (lf 16712016101)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 16443138213) (lf 1080966176693944378) (lf 16443138213) (lf 16443138213)) (node (lf 1008921229322191048) (lf 1071944681640542220) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192074417)) (node (node (lf 82814444134824463330082835) (lf 123156846370912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001260109995) (lf 9298077847537477845046) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 130851816718356) (lf 1007709) (lf 1007709)) (lf 66528306077753)) (node (node (lf 86441664369572064459407374) (lf 1080969471201902627) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869298094524989600) (lf 8265069192104676802624) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7852564517) (lf 13959987236) (lf 7852564517) (lf 7852564517)) (lf 3244301)) (node (node (lf 1053944578863022218) (lf 1080963973643681822) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443753096) (lf 14161674400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 129754318340146) (lf 15906726091) (lf 15906726091)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 4228259879) (lf 918844280247222302) (lf 4228259879) (lf 4228259879)) (node (lf 12249052438445024641036) (lf 134154378182751) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091621) (lf 107764756545596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403045515) (lf 11544059934) (lf 10403045515) (lf 10403045515)) (node (lf 105015777091763) (lf 1008918478260535372) (lf 105015777091763) (lf 105015777091763)) (node (lf 972894631594852500) (lf 129751768203276) (lf 972894631594852500) (lf 972894631594852500)) (lf 2007157)) (node (node (lf 3691241495) (lf 927848737836482614) (lf 3691241495) (lf 3691241495)) (node (lf 12953559213) (lf 8855301948771138011194) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 11812470832) (lf 8389369941) (lf 8389369941)) (lf 16980599027)) (node (node (lf 1876133) (lf 1008918479804039244) (lf 1876133) (lf 1876133)) (node (lf 125908377247941) (lf 8855365006862502707272) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 97867943788586) (lf 16040927463) (lf 16040927463)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567661961230) (lf 1117005965339246622) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1062963875027697804) (lf 855771899257929736) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 129755123646526) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 113262784528414) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 1135043457082949752) (lf 4362543159) (lf 4362543159)) (node (lf 2023641) (lf 936845489046159374) (lf 2023641) (lf 2023641)) (lf 139104933028069)) (node (node (lf 2080595987) (lf 918836589504331834) (lf 2080595987) (lf 2080595987)) (node (lf 4362592287) (lf 7822347331036307374138) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 12751994942) (lf 843877) (lf 843877)) (lf 14020088513050138345532)) (node (node (lf 12416508041) (lf 1080987066810892384) (lf 12416508041) (lf 12416508041)) (node (lf 15503843527) (lf 9298113888429124780108) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004680) (lf 8707691961886615994416) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 11289920815357025861650) (lf 927841590339813430) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1071971074416656526) (lf 936856483759947784) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856946225) (lf 130857722298476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739465) (lf 102266125443130) (lf 1006739465) (lf 1006739465)) (node (lf 34638710399027) (lf 9150449851752004452406) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 13959806990) (lf 8120901705) (lf 8120901705)) (lf 16712130803)) (node (node (lf 10805747853) (lf 900827140743299136) (lf 10805747853) (lf 10805747853)) (node (lf 1441187619047702576) (lf 7822320312737077985344) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 7010564478907416199204) (lf 1925315) (lf 1925315)) (lf 16510730430)) (node (node (lf 1044936279761125512) (lf 116559775957022) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013061) (lf 9298167936022699835476) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145161) (lf 134152230699056) (lf 16175145161) (lf 16175145161)) (lf 3506497))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 16443220153) (lf 918839888643194944) (lf 16443220153) (lf 16443220153)) (node (lf 1080987069898653896) (lf 936839991353720844) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057660081)) (node (node (lf 1220629) (lf 131952939393136) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 9298086854736732602422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 679963) (lf 792724804620124198) (lf 679963) (lf 679963)) (lf 113643491687329514818043960)) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 614467) (lf 8265096213702441074752) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 134151425392676) (lf 15638241477) (lf 15638241477)) (lf 3440913)) (node (node (lf 95119232770189) (lf 900822184887795742) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 1310815) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 9002857885863061717048) (lf 16040943787) (lf 16040943787)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 7449600049) (lf 1080973869248479262) (lf 7449600049) (lf 7449600049)) (node (lf 114912724082885) (lf 15973638254) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 127555966140476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624500363) (lf 107214597963806) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091735) (lf 1008919577772163150) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 828750301896310798) (lf 729159) (lf 729159)) (lf 68727597867109)) (node (node (lf 1543675913) (lf 1080963977066709046) (lf 1543675913) (lf 1543675913)) (node (lf 139101174472877) (lf 7600959380553625829434) (lf 139101174472877) (lf 139101174472877)) (node (lf 778271) (lf 855785095008075832) (lf 778271) (lf 778271)) (lf 2056427)) (node (node (lf 6912663591) (lf 1135019267223158860) (lf 6912663591) (lf 6912663591)) (node (lf 8412634141899923931268) (lf 8855392028460266979400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 8707709972986590625834) (lf 16040911047) (lf 16040911047)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 7583834161) (lf 1117009263874179102) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339946054) (lf 1071944681372106760) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211023) (lf 9003056050843736145988) (lf 7584211023) (lf 7584211023))) (node (node (lf 122887) (lf 123151745310750) (lf 122887) (lf 122887)) (node (lf 1405189058732695606) (lf 7600896327959819272246) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728663) (lf 936849887092736014) (lf 1728663) (lf 1728663)) (lf 16712114405)) (node (node (lf 3959644171) (lf 927843783054745658) (lf 3959644171) (lf 3959644171)) (node (lf 4228309023) (lf 8265096210403906191418) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 1704096) (lf 942187) (lf 942187)) (lf 139105067245757)) (node (node (lf 11879620745) (lf 1135030262339436640) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 9150666036628746534988) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 8707718983484380266544) (lf 16175145191) (lf 16175145191)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 12550824083) (lf 1116992774689718326) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 129751499767816) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510992432)) (node (node (lf 1225005487863463944) (lf 105564659540032) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 67624059232307) (lf 8265042165009354391606) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 134149948997646) (lf 14564368585) (lf 14564368585)) (lf 2023667)) (node (node (lf 103364831690900) (lf 918841539252813888) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115691421857) (lf 9298059838636526469184) (lf 106115691421857) (lf 106115691421857)) (node (lf 8929278100447367282850) (lf 103365099356196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260675)) (node (node (lf 3959775243) (lf 138550008840222) (lf 3959775243) (lf 3959775243)) (node (lf 128107668971721) (lf 9298240000213807661152) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 8707709977384637136946) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 846777896962130068) (lf 1080969475228827712) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1745107) (lf 96766418878476) (lf 1745107) (lf 1745107)) (lf 1085498367650955440)) (node (node (lf 1220755) (lf 136350985904248) (lf 1220755) (lf 1220755)) (node (lf 173727132655674) (lf 9298113876334496874550) (lf 173727132655674) (lf 173727132655674)) (node (lf 104576584825608356753915930) (lf 828755800662409258) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531563521933528)) (node (node (lf 1351843) (lf 927851487487967304) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 936845490656772134) (lf 15906676901) (lf 15906676901)) (lf 3522835)) (node (node (lf 130304007577765) (lf 1008908577555300382) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 11409285162) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 107764488110136) (lf 1941613) (lf 1941613)) (lf 3440973)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 7449436199) (lf 954875276826345502) (lf 7449436199) (lf 7449436199)) (node (lf 112713566560397) (lf 720654014831771656) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 8560172060188781084734) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988683) (lf 105564055535646) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322675) (lf 1080980470345105492) (lf 135802505322675) (lf 135802505322675)) (node (lf 974931) (lf 10738581518) (lf 974931) (lf 974931)) (lf 13724918087124272316500)) (node (node (lf 5973155849) (lf 1135014320695902262) (lf 5973155849) (lf 5973155849)) (node (lf 2072765) (lf 9150485882748046737466) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 12349341752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072701)) (node (node (lf 15503515783) (lf 1117005970372755534) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 9150666034429723279432) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 104465013653546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 1135030259721961502) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967755) (lf 93467615510536) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 15570960488) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080497675) (lf 136350381572126) (lf 2080497675) (lf 2080497675)) (node (lf 12953526455) (lf 9150422830154240180278) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 9002866869972572291086) (lf 1777753) (lf 1777753)) (lf 16980549845)) (node (node (lf 1532059) (lf 1008913531397734458) (lf 1532059) (lf 1532059)) (node (lf 12819325111) (lf 8855446063959214129210) (lf 12819325111) (lf 12819325111)) (node (lf 1990885) (lf 15839002732) (lf 1990885) (lf 1990885)) (lf 1139548161054703804)) (node (node (lf 15637717129) (lf 1135039060579942512) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 9150539936938691559502) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1044949474571255856) (lf 136905372803301) (lf 136905372803301)) (lf 3178813))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (node (lf 12416606357) (lf 918836590108311610) (lf 12416606357) (lf 12416606357)) (node (lf 123709085556937) (lf 78074720927756) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107241)) (node (node (lf 149536802717704) (lf 112163273670732) (lf 149536802717704) (lf 149536802717704)) (node (lf 94905178124557991190806554) (lf 7822338321638029361206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 936853186030321684) (lf 16711885001) (lf 16711885001)) (lf 16577781943)) (node (node (lf 10551960965571011592206) (lf 1008911876090232867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7121298999747529801888) (lf 8855355995265201438784) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258181) (lf 107763145932836) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 129205167038635) (lf 918834384642424862) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 116012436520972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266859) (lf 8707718984583891894322) (lf 8255266859) (lf 8255266859)) (lf 3342663))) (node (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675520786580) (lf 927851485944463432) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1744981) (lf 103363488743436) (lf 1744981) (lf 1744981)) (lf 111830139851395719213236274)) (node (node (lf 1745045) (lf 138550008840259) (lf 1745045) (lf 1745045)) (node (lf 12953559227) (lf 9150666024534118629430) (lf 12953559227) (lf 12953559227)) (node (lf 2056395) (lf 11409817642) (lf 2056395) (lf 2056395)) (lf 1121531562716496056)) (node (node (lf 1351717) (lf 1117002669690388552) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9298239982621621616704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 104464745218086) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153)) (node (node (lf 6936768500368374268044) (lf 900825483422728222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 12348809272) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 127555697705016) (lf 68727060930637) (lf 68727060930637)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p37408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c1a68f051e493c2e28b823501723c2c1a74fd79e4e1f227e1c4d31fad3dfe7e186ec820304047bf4fe187ee14127efc50108613f7638c8f43827e3d0a7edc7131e853f6615c83629faf049477c86ec9df70ce477d42a590fe21aa151c2a309760a927ccc5ab1f321ba27eac6dd1f593f4e2388699090d3f4635f84909f9f0bd41a64fcd867e3bea7e5c1611f933c141a84fc7888e03227e2ce8502a93f0e2d9886a9e27144c265850b1e253b0e23b8ec28f7b21fc3de4fc188e20de424147b591121ed27dfc86b0dd93ef6289886d10de20b42904fbb827e3eba40bc889102e12a27b2c6d70db6155a3c5c32d0f163d927dcc24705113ede72d8fb59e720d427d9c68f0dd93dee2328f2b89b614923c5c78b05ea3caa3e8c7d30fa120c641882f51ef53ec611a83509f5f0c7c0ab480590b620127d6c70d0e953eae03981289f531afc39d4fa780e6311a7d2c3f708953e8e2678fa18b561bc27cfc09901b93e7619c830306bd3e6e23d85049f1f16d47c7870f0e753e6625183c49f2f1b5437d4f9588c614927c7c5bf1f1e155a7c9c4a502453e4603981229f1f181c38887388a3b132428e4f518f8e1f3c44488330f1620c47a881608f2b1f4c3ca4f8d8a061cea7c5c78f05121ede43787b69f1304947c3c82d1f0b21bc3c04f838bfe39427c0c6d30d9e155a7bfc0f900493df6389830d0e753dee79b834c9ef31f1c3e7888910661e2c418816109d2147a7bbc10702c23cf428d4f7587ee3dce321844a9ee3042c1998f709e77144c099851d1052222408383351e753cf679e878a9ee3133428981331eb605827b7c7170e2a155a431c47b10c53db63c98f37069d3dae183815a9ed311dc2484f67870a12327b2c10f1e493c2e3e78f0b02c53d8e23b848c9ec320cc4184f5f857a1bea7aec31f0e753d6e73481249eb3041c7924f57875a12f2788c5bf1e213d5615783509ea718bc32d4f518936147a7a7c5a11e9b0ab437f4f4b8d4e1adc2ab4f49846e0d427a3c78b111220a472d4f458e120bd43964f4384a20bb27a0c7491e7f18ec31f85569e7b22244144f3b8f16058278dc4c708e23c6a79cc8311e6f20cc3e74f3589be172c37f4f3389ba3cb2798c7131e5f185439e4f2d82d214a2795c8890f8e0d32794c3a907c93c9e43f887c9e4b145c194813302c13c8e1e3880d901a3c8643f87e2901f21bc4074f1f88e213042438f1d9d06398278dc487024a3c66406887f0efd3c5e38c86d106761d2a78ac58f0e913c4e396851f1d033a0443e4f118da216d42ab87170c761d22787c251054d3c3605d80de8d6b11dc35a8e870aad1abe35186af0aad3c2e41987929e1301ac06f4f07906220cc4394f058f1622243e34f038da21ae426c86fa830b00dc0c24f0189ae123a77fc385091d3bf615a84d3025139e61ff8e788b3b022c75b459b8b3a166c25e4efb8e321b743a54ef990e61e1641987849def15ac3134ed58b1e073a3ccced50f313bd62f481e29de71b4437e4ef1859a0bda74cc05f0979214625684af1d311f0e42887c29ddf1c3439d4eed8daa3bae26f85d10df9025604a85049dd302440f247d9904e1f62773c7a10f2d3b963cc88670f820bea210c4210a093b8e20f85049dc30dac24083809dbf05bc2b381829dbb1e6443387c105ed3b6e32586229db3135c25e4ed7805e06060b781809d1300bc0c3c16f0ac2061a380c0491d111be637c84af0e01210643388408283050c0a080248ea71d4c0044ed590ce1f02432c5f10a090e6e1b8842907351eb620e85048f0f21dc3d6476382521d6e3b187868d431a8407a875b10c93b4e1b8839a90c71c54346484b90a2218a3afc75f10951e8643b87a0907b14e43af883c9da3188c767c5e50bce1412766c11305553b2e2f481e49d9304fc176457d86e2012c2be83969d8f0dc4025857d07311dee1a182448eb71d6c3bd47a390ee1e8a762ce8502b51da641387689d87135c2484ec18ece1f5e43387d69d7f01fc04e4ebd908e3aee43387989d73018406147658eca027275bc5ef03c918b626a85268c5318a429e862c9d6b0de46274eb38ed6032e444878a8193032400a80ca9d63290405d8bc49ca73934728864d1ca53abe2e981b90ad60812756c31b032203ec13f4eab89563aa609e8ea7812e1412752c6850ada1b0a751c16906223a8616283669d3f12ac04780930a093a7604885e903cd3a6e1a8886d10de1f2a74cc5230e9213fc2254e9790b61f9a74ac23914ed3a4e23b84d509793a4626e85289d1f11541fb844c9d1b17bc3244687897a141434387170aad3a2e17883e78e3a1c6c2ab43e187ce12b41f04e8986e2122c2bc839a9d0f17b42f585049d0b04ec09e80249d0720ac2d9c87f101916c62d9852f0b613a0643f882a9cff0fac2074e7d82ee05e40e74807897a1d0c28247618ec2201a73dc3a907ee114c2264e79875211642264e778e321d3273ac45f0a4939ce389873e9ce317bc0f34e6f86420572736c51709a6041c15a81651cd704a4734c78b11121df2175c1e103ca04fc2f885f30a090ba6175850305d1399e0c585c9039539962b685d28c37186c2ab4e638c1618742ab44e389a60acc376449588e2125427184869cc3144c26085070a3d397e08781609cbb14242074e5b8a2613342904e598a12395e289851b899a146a044c089011a141272ac16f0309) (ReplayFast.packedGroup 6 0x2042860c749087e141285fc195039942f624285b31056147a3b0c76110b942ee07f86c2a0b329ec5378a770c52416285cc5ff0cb130d65378a7b14ee18a42ff8c34a16f04fc8388a5aa16b04b409f8a5b138e0ccc0b0506194de29dc8308a7aa16701ac09140ed84a603b2858c579072d42be1cf843c9f7f131c34c850f090e3c6c2d984a71f7d42b636584c708e21a6428784e310d221ac40b85b30772120a855c3eb087142a62798438a14f02bc0af50a58a0e1a6428f8e83090d428e40683c2a14316640d0509f9d0e192284ec4930afa09fa84dc40d0bee1d0284cc2d70f89425e386874c8eb31d6440d5095874e206a849ca4921230c8c7ea508f8ade0e5a846cf1902453b360cd8ecca10b42143744ff18fea3fc4841837721171a3c24947798ea61de2844c69909c5421e0948f8520b5421625183c0a10716ac379505b905a1482813c0cb105214827f8c7930fea16ac1e084a30de13de638687489ea31aec3a4443787d610da78fc5a103a53bd625c86fc9d2b0ab41619026911317dc217487f82463c6424248798ea61ee243bc4190a0921be2e883e090db063c0c68ed290cf1b5437e4861807600fc247485b80ba12f2426c38f1ec52116347883b8bee1ca23f9c11100491ad620684370ffe1fca352c6a50d6920e628a905a891b11dc24648378a263de2419c5131ea10bae0bd82ea904f133479d48258a0e3c7a411c45b1fe106162b48184904305ec77a47d3846a3a520b1c51702c514862898520849b05d4126424b82ea092a127c175049d076e0b981da86ff0dac1bf438186d60e021c1c36b070512262388488830705bc0c144398a2a10e2243c471090d120e238848282cf145c0b3415f8a2e057a0b2c51702c910f628a843c886f145421b443b8a2a10ea073c7d301cd1fc641987f08fbb20cc3ee477390661dca3f4c8330fd11d564338754903321e440c47f990b61fe23b8c85b0ee11f7e43787de8feb21bc43647ed90fe1fb23f7c87f0fe919fe444867e8f8b22243f747bb91121eea3d3c8890f4d1dde3e287768ebb1f143ae481f8f8a21123edc7c50fb50fd641383f4874f209c1d3453990ee14e209cc87702711d4e43b8752903b21dc426467f90c219fa29cc8370a71206e41d8538903320e429c44f7904a13da3f8c82309ed1fbe40f84f68fdb208427b44a9903a12a23efc81909511f7640d84a887eb1fbc1fa47898fda0fd23bbc7f107e90e9e3ee83a68ebb1f7c1d341398f1204e2073c77701cd00263ae80088eaf1d5c00447558eaa0022840c587033305c40cc451d8a26147283fc10f02c3145c0b04f6789ae3d9a271c6cb09c53c0623b8f009dd305ec7744eed85863bb22cec17b0b393a760bd8e9ca0fb16647464e7182f639c21c9c37107250e661b883988d1b11ec34640ed88fa03b20d0c179034107860bd81e0892711dc249448f88ee123a200c37508010e561b88394872f0dc41cb43b386e60eca0f3c17b03cd078e0bd81e283cb05ec0f2425b82fa096a818c4db206141ee3868fe4a0f30cf47ea48638dae218a73ac4db1ce941de8358128a0eb003406250738b421be2838c4cd1e76271a837c09901c141b605c89c69f1f1acc18f8f8f0df141ae08389c6a0d329cc248c4d90921409e8138124a0cf235446c8fcd1ede296c3a590658266418e191901e892311dc07f8490a0c318a42ff8d1aa0bf0de41e1505d8bfe390a803c5ff200d416e0af84f3087141662ff8d3ea0af0fac20644918d72124282aca490216414e266851b8a26146c0945051899a1d8c730504f87ee10ba826c5070f03144c090851b8f0221bc416851a8ec71d8c41a504b8d66412618f8eee9fcf1acc18f8fe70e7640e480c50478d3229cc23b9042a08b055c7fec2f3060e3ff439650438d1e03fc248504182160a3278ac6db1e291aee35d86a91e7d40fe81c903b0e7940f63558f3e9fa311dc07f8fd0a077181c7b250398c1e1af43a050378d1e1bf281ac7bd0f1940ce1bb83dea063117c293452d89be11942965027821629227fec70914b534c620185ff06f218a469c90271a611f967fe87e4a05f22143fdc8330ff540b64098884a0571a3c37c4f21873e39fc1e18f210fe940a637d86ff0d4e3c423f3c85b09461f9c1e250278ade0e4a28fc5130a3d40960948ef90de1408e22a842aa04321ac374501f8a2e041c0b0501d9f0a04a280dc0ef1ed14066388870f0aad3cde281873e8f2721bc3f243498f263cdc1a447af90ce1eba7afc6d50d663d7a80bc47d0979405636e8340a0271b2c378501185e617dc39e500f8b421bba806c7ff0fc112162388484a0171854537500987d629c2803c3eb082512362468f670716189a7e5c5171f9540162f18f64a0071f94437876ea0031ffc3b54fff90da3ff6437885690fb136443e465f8cbe189a7fdc6d10df53fe673d8a708eb3002441387589eef145c7bb4ff785d2050c75bc17b1d6d3fd608381249fe711c407784869cbf145c19b8e5e9fe30ea47b94fef9d2e1e0a409c83310251dd63e987748fff22243ff4ecb8e260c24359873a825705ec76541218256126c0904fed8f6a1f1a7f5cf850f9521f623b887c9ecf11dc7b34eff88ee3bfa7f4c39f0789216642d88589fcf1b4c2da86f69fcb1b443a54fe39a5e0d14696487d8d6212423d5c7d30f551ea642d87a8854b0a9443e4f058652)) (q (ReplayFast.packedGroup 6 0xb2436882450dfa1f4c681868f023a121a43fc2f70eaf1f0c3ab40939aba21fc0498a732256411c53a501da03a43fa049d12514da1344039809310fe44ac53a846308ba29bc53889c706f20e7c05d8107225b0f0c3c990fe9abb29ec8928a6d09a201cc049887f1aba29cc8958a750a46117453889c7073e02ec08390ff0f263e141e1812306ee03bc24750f989a21a3c2498377078e43e41e15101894a04a26aec50f1aba29e434c9101224a29b4268809310fe118c22e8a6f14e2271c1bc839f0176041c241880f21fd35766ae9101a25629d26aec0930b9a11c48928a6d09a221fc291845d1aba29c44e386c50a2a0e7c05d8107220144ae28c816aa24f13fc21846df833a1b7c2cf5125812621fc232816aa12717dc3395091807e01e283bc3770fc301ac1f140938fc229cc049887f02d6411e2918fd09f6702e40af47eb9f663da23f0d091096a411c537907714f2134c049887f02d629dc4e3810721b2296c099912514e21164536807306f216ac1e387e10fd6032c3ad816121ba424a892c9c70126411c84884b521b2296c099810714de29dc88fc3eb0176057c3c88805222f18dc21d5091a08e29bc286907714f2134c049887f02d629dc4e38107222e29c422c8a6d00e60de42d583c7220e1f843f5868f01961d6c7be90dd14b62924099909102c1445e537850d08e20fac05d911514b61c4c88d51158a2e04cc0af878d0fda40ae381911a9d2b131c7c2880f1d2a40ac2435077a08e024c43f816b0a4641dc539887d0d6205447b191150e7541de8238a6f02d6143488f8a6d06f21b4483b50d9827e0c343899116a0ef01cc263887f0a4635742d083c7220e1fac347875b0df60ab483b504790fe05ac53b845f08aa29b4538807309a20e7c8238a790b564492823c87f02d6117c536845514e20e7c26880730126271c08380bb21fe1e4c7c283c520ee168415686b30df1024e43f816b0a4629dc53d809314da01cc8238a790b56449c538845514de18a42ff8e4918ae071487890d91b96323c53980d110c2334c894c05700f1449e0498a6d00e613448238a7914ee16ac1cf9125878a1f8406587ff138e448e0838839817620e287dc7190e9541a605e8cb0a08f024c53d887f02d629dc4e3904714e2115453786290bfe41a2860c13f0e324302834ca6f14da01cc62b906921b311fc1bc90d91c71411e083809314da1344039887f02d6148c609c39f017643fc36887931f0a0f147a78128812729ec43f816b08be18a488f8a7914ee21fc0b5845f14de17fc609845914e20fac28885150a46271c08380bb208e43ec2718a492242024c381872910f61f140998fcd14b54486096813f02be296c3c687090fd9024e53889c70176334c60a85050126031436e8f56a23f174443f816b0a4644763688d5ca2371d2c3a483230c5e059421d9119900a1e427abc05f1ead445e39e873b0a0a15cc2f38626a22b1c443a085750c4d3fce3478ff2a22708e432d511185921bf2887c4a70dd943562e886f8a0bb17448704e0d8b420f8a6aec2c90dfd21fe0b5905d21aa442c539910f14de14347bd8a6d06f201cc8668a7909a6271c083887f14da29cc537837900e61c7c46b88d301e203cc18f90390726313c70690f105fa320c3e0809b1d761d540c0804f1aba063403c510f82d6417486a910b1ef6185418f8f2f207213fc217842b008a0e6236cc6d904aa1a32882c0890159419e26a8fd09ff302bc05d8ff8a0bb443c536905d00e605ac5378a6d0a4a314c26a8a7306f2436471a505da21e29b40b589c720ba43347ca84af09aa29e4269807314f629cc34c90fd14920aec6fe84d300e61a6487e8a490a1e11c408385171f9a296c09990670172333c0af91050f1e120c3fa87df076e1ba2833c07309a6128c37283c51c7e1f842e185b70196419a887c16b1ef64172886d0dd1df2404a82ed05d14e605ac885c4d50a4943ee434886b01963c9c869c15f09ea1ca282eca7b02d629dc87d8ccd14de18a482e4ccd94f629e434c850f098e11fc4e38a771cea29b403985ab21a6441c1bb90df199a015c062807907ee00e42164ccd94ee29e453685ab01723334663856d1cca44262a386c2a20f0f1c406c80d0905044601280ed822203b286fc0a121bd441636e80af1016203c065888102ca057c191812d09ea04cc3968a5b05e61c6417787512207024475b51018fbe43fe3c78803107143f686e8ef909c540ce2638471020e145c36584e310d221ac40b85b3073a40cc24150fba19a05aa87cc4a50dce04a287bcf650e913e3e28388d511b241547c7508b8b56422a87ac4d910fa1ac40778f6302460ddc879c4a5078543c601c80ad002a01e2845c3c7078a0ddc25284a302461ba4077908aa1df13342d583c7078a1294251812309021ba2876c5f70cb1406e347901aa0270acc80950eb855a0aaa874c4d71fa1439e3178750a1cb0c7c39f50e386f2431a870c6d10dfd436e1ce83a921b5437e1fd842ca1bb042c1598128a0ab0ab41619054a06f0e7c21c483f903220fa437c4df10de0f941bb84b9206e120a86dd0ab14e1436601f8394a1af1a647cc50d5848a1f4c6e250d3848a1f4c62050d186ee120a853c0cb214d1fce08987f2a19f431440550cd89ba1492865c0cb1052147a864c30d0e7d431e28386991d0739847418482a18b032c0af50c38ff2) (q (ReplayFast.packedGroup 6 0x29b605780d31ea6114252dc7930fea435a524c2771d4a09fa46cc8d90909271e402882e91b30ddc1f148d5866604cc83f47e3847219723f0c43d087612943e9c4f302bd1aee1d4846a8a5b016c0e5415586ee1a3c7b1409380e643ba041c093010605543e986bb1ef629b4294852b00e61354231845d14e629bc538850d06f20e7c1f5852d07861a3c3f187ef063e426a35dc08302aa1f4c46a88d914ea1f8452484af14ee140c09f89c714b61d2441386bb0a12402c39c4a778fc203fc04180931f5d292652487e194ea29cc3f08a7709c2141c0aa851f105616cc85b87e10956141c04181550fa6024c8218487090a1a3c1bb831f1d2a40b253bc7e1010605543e984df14da01cc7c747e18a0e42dc821850708e2055428f8829105620b42d98f85090e12141bb8a7714f23ff453687e1094e1b8c0924ffd8a0e055428f882d14ee29e441585b3090e3e143c98073209a1b9c46947e18a2605543e985cf20d6205c091839d0fc13a5630a8461085613fc39f4a7782aa1f4c2e68e9482ab024c0aa4a499fa2020a3e9ca771492024c7488a79224a29b42d58073187634ec0e287d29f27163c3244f2386f214347918484999b3dfc2434a4994ee29d4524849114f2148441687f50f263e146668a6d00e6422a666ca4921d2020a524ca7514e6141c28f8829019633342558a4909c23e4c7fe8083012640b6386902c949329d4283851f1052032c0418a49025a271c80f9045864641ea524cccd09be29b40398a750a0e147c4168f8520862922666ca7514ee141c28f882d1f0a1e4c3fa8083199a29b403990ef14f21acc1648ffaa087020c04980ef1f5d333653a85070a3e20a40658ccd1ffb04b44e381071f65333653b8a750a0e147c41585b3199a3ff47c9846b0752020c53c831f105e21644168f8501263ebc0ac80ef0082121c05683ff010e41ac22881250c5e1b9c8894f939ffa020c53a831f0a0e147c41585b31052032c0498f931f5e05640778427090e1a3c804c70d0e7d3ff653a85070a3e20ac2d988290196020c0498be70e1a3ff44e38107201240b618f8faf02b201048824ffd81060c7c0498f931f5e3ff4077873f0d1e121a7c9c12d138e041c7c94ffd88420562666c0830d6617446664a7b808a0e5a437c483081340b439440838126020c0aac4bf099a14a453a408394f6024c0418a7302aa21bc2048a751f8b13542944409881229b4285851f105620b479387931f0a124453c8fc5012603fc87c90449f8b142c85b440981261022437c155010629cc53d809300e629b4204c86f14ea142c28f882b1e4e142c26b809301fe3bfc7808f69071a1a3c7fe840902ad336608380bb024630d67c290fe949341ac091415594ee020c5398a7b0126235446c80ff092229e466c904321fa292415d81550a16144453a8a6f09aa18b47b4848f084a0e4436e8fc502ba044c0cd8263055105564e3808314e6124453c8cd914ee29ec07f90430126055409e813f14b6416426a862d091e0ddc61a8a6d0b560f1c3f18f271ffa05742128045015930d677f83d3186941668388a74a08711dc34790430926135426b837714ea29b4285851f0b5620b46aec793078d336607f8a7714f6024c0398a6d09ae3bfc7808f6914de18a41c685ff19b20474830826f225e10260ae813d0159020e53d80830812271a296c46308ba29bc5388379073e428c24144098a5a143c23881071aba3fe4077905914ea024c7488a7910de041c87e8a4902aa140c09f8a5b0dba1d2469b8c3b0cc2190c23190f11a7e29c45378c69081202ec88a50598a1e14b40838d5d1ff203bc28f882901960554804c12d1f653576347869914f234c62e68ccc8a5b024c0398a6d10de29d429689c6999b0b2437c486f88ca136c293452d8a1e01cc5368ccd0a5a29e42e7806b0a3e431c8528829105a0ddc08e80cb0ffe1fd41f086ed08b6128c8918a708a5b01cc53685cf00d6024c29684df059229d428f882910561ffc2d9848310de0ddc22d846107c629c453780bb21b533362e7868f0d3229e426f887985923bca3e9c7d31a1d020e53d850f1aba020c53c8699138e041c7fc80ef14ee11fc04988d910f205548048a6d0b5634c45378ccd08aa29c482ac39f0176235c87f5009820e145c28784710126136c818906d0a4e29bc890845920113fe6846848682ab024c0ab81551ffa02644428773226121e60838a7b010629e434c8a771aba143c0498a7520b2147c414882b105a032c2d98f270fea1e4c7c2887921de04b45368f939ff2057a46bc7930789020e04180931d21020e53a8083138d234e1e383c509023e4a43cc50f090e3ff42d2c0ef02ad020e53d850f0a3e20ac41a8775105a3e143c98f271052032c6ae905514ee144c370810720a2048c07780f101e644cc53688790196143c23888d711a60bcc7fe83070d2a1a742408a5b078e0f0c38481330b4a0e843e2872f02be020c2ec875890f3041c04988d711a605740ab8099216a036415b80b1016a21e2899c82b1e4e143c26f85d10da21bf43478ffd226544e62ff9137882644d62788728a26720d43ba809302ba0264898c0b901b135766ae8a7500e64494536512f84e609bc0ab51258126411e26d85289abb29ec28780930a3e20b43fa8d5d14f24294844811d14920aec68f4d5d8a1e147c41585b300e629b404984df0ba2) (ReplayFast.packedGroup 6 0x41c128913b0d323eca463c50711f227523c4c08309be231c52889cf1542396c41687f509c61a3c1888788918f137c4658e61105a1fd441480cb1d56231c4eb90891385231e730882d0fea20a406588c7211223545354eab93aa295c46a8a6891973aac04148c7820e39844158f270fde20a40658507076a296446388cb0d32431c8528df7006a03c40af913322962932755c719095e0cec3a88303027e3aac177505d84721962755c5ef1d5607921d1c3a320ba020a7edc13f1fb545be2de85c90aad1d763ae8008a0bb0b1483c905d11d6239c529917122da0d7411c8db105661acc553505da2de41e482e88e311c229444e791711cb60cec4148a630196235282ed0791cc220a441680cb0fea41748bc89c309c627528bcd079020e45cc27188c9119a45c48bbc32322eb02e40b25173a0f223ec47b8a5722e20c8c19d907f026629a28b8d16d06321c3439e85731f5a40143a6516f8d1e45b638683190e7545ae2b990d58bc6155a1d1c083058a0e8c4e78107153a396c41687f510563c9c41480cb1546142c89a90d522d645b47e68a62a2db1c24099872902be17fc05780bb151a39ec54a516b94a2138c82e8aa0a1ab0c444e78a9d1cb62a8c285868f21aa2a843c48a5122d33f3446c516784f6094446cc82714c50e8e0419135058a0e8c5548e61105a1fd44eb850711b2458452c84e320ba2aba46cc311155239844eb85070d1e23648b08a58a2cb0a8c0d18278a2c33f3489dc82714d523667fd8aaf0f130acc3c4835d066e37d23c4c82d0fea0acc36590130b4244fa34ec7d70f110e8e0419135058a23641d1831113a21a7419e836122c244ea8b1c5c9070e0f7289dc10704660ed405c80df0ed61db4065913aa2c30cf44e881070a1e02e48b0811d090e202c0658165066a3f34532516193a237f46fa8cb9066a03242238e7714c9457e0068f96a2bb09448adc71905d945663c281289f2f0284762469d8d1e1a647cb8aa6874723642878083226a0b143258e61105620b441a85b31e4e1fd43ba83a30906121c1bb80ef0d3a45644ea915b22ab020c188833d0dba3b348aa515b80d6047437986ed0b421b141f183a907560cf43a7874b0e2e19228acce61105620a406583b522af041c7d9469d8daa450a1d1c2c50d1e1a641d18f9713a90e8e34e86950d321a3c73088350eea20b47c288290ffe032c89a82c50c96041c18890d5074545567a187290bfe45527a1c7030e123d0c4e251559126223c1bb915501b202647628077031a01328aac9cb015e39ec8a9c0bd1399454603e809c9f6737dc7d9514d8172453a8a4c09902b5451e3a987648fa702ec3e9843a91f3094447ac82714d123662878083226a0b141da88d911ca23a4529810b13a223d482e88f9154d450e2e886fe91eb1a3c34c8ffb154d236604182c51cc220b43fa88d91386422482e89d491b339844158f270b661fbc41480cb0a1e020c89a82c5076a041c82e88d90906121c1b5803501e223d44639133149a452c89dc15f1bef13d4099913a91eb143c730882b0b66121c0788483006a0dac083882d0fea3c9c3f7882901960ed484488f491b30c440838e61106a1dd44168f8510521ffc065864b0d1e1a6434a869d074745246fb83a3024603bc240827f031a063c46c8629152621b42ff8e3891b323640df8c532286314246cd14d228d0e8e730882901961ffc8a48107105616cc28788d90b420e8a6fbc68f1cc220b47c281251bfa37c407784810e4a09fc6fb8e01031a063c2118ed2a1ab1a3c86a48f9856643f478d84e300de03c4434886b01961fbc79388f9226602bc05d8a8f1cf62a5a8a7c0d902be0264096815aa29702bc05d8e7b149d23d647a91331526452c47cc8f902c9451e1f183dd00ea01dc8a351338bfe1ccc39484f509e21c240af841305ee01f405a875691f30ccc0af84f522750e8e730882901961ffc8a4882f10b220ac2d987ef0a1e01ac037811d090a0ddc1ef83a3152617fc899865c8c6313cc20943a391f223d41da840308a60dfc54c87d90176448c1d1815f103613cc318843aa28f23dc47d84531d8a451c54c514d91ee23ec769914307ca01d4762809901b2452e05780bb1cf62a628a1c42508a6056c8a18a9891b301ac08e88d8a2930e741d491231531451e04c9145817603628a1c12d228302ec0af513f905a3e1441487b50216049409480ef00d609ec0e88247032a0a2a89ec33d1ede1d2a89dcf270b66143c24184870e5a1ca401a82f70bfe17f43e087d706fd44d626384cd153944ce06a80d30fa6104a898ce550fb71f6c3cf512f8b9a1be2892c6470c8a155a890c575072d435e3a4874b0c5e0c8c86b843ca22b0de471c50f1817640da861c48321861052877c50d1cfe430c24150db8132057286bc8090f2a058a3eec7dd10e543262bc8392a16f02e465850b587f610c2851c79510e9426e7b0851ea11b1dd4443508b8fea1bb2838c7190ea141b653d815a9eeb115c7ba506b8b263992830c3a9089541662788412a09b1fd43c99084a08717fc89a840ca077190c3a4502d8c1e40ea814c0450729402e280842ea013141c260837921793ff61cc8575085d3ebe03081a09f1f3ebc18f8f369d4b3a140ab4839873e20e274ac61514ed29e638990c894ef0c7c8044a758da240a2539c70d14e31b443a447778eee0022537c5c70aad)))) (q (q (ReplayFast.packedGroup 6 0x2a2452c8aaf11d301cc159905291cb0c0c09f833b0e3239dc3a582ef0c7612d475381e48013041c28b9135076a296c47288e9154a2a745548a53154e11c428782b30d961a6478d80f301e232d453281330e1223543c6878f0b661fb43fa8f850fbe120c1f486ef02520154411855f0b0a2a5c2d683f3103e002265ac311027e0cec38c8e7705da190c06480b9066e32d41308cbe94b7459c5518a51153e142c8c18a5b14c5459e8be91831d5629ac52c917911a93aae162810722ce20a441680cb0fea3aac8448a4702660c44121816106460d828c1c30306764606162917f84860d828becaad14aa2aac8bdd0891e0e39828bcc0cb1052459a89dc8350eea037a849c40b01b11d96041913501261b4484982c1067a1d3c317913b0eca27444e789c913a6141c28e8643105227343ff839f017a10f23b2cf170eca2a8c54e8a6322e7142c41347658da21d2c38a874f1e2e45cc3b29166a2e723ac55288e71e7e3c448a5c6b70df11d96083874f105220b441a80cb1f0a1dd48a5813302be02ec8b98073024603bc3b25173950a190c53f514b8ffe032c52e8a671072190c530513b8da20b0426f8f3511de23cc89d509381061b4489a809320de424c4e889cf111e224c4e189c913a6141c08580730a3a0b2c415882d048617342d98f8506221be4091868f0d4e1adc07784831e7e0de43a486770ce6272c281842702b5424e0418f1721262a8c54e8a8114a2298c285914b11a9424e0418f172126294c7a18a46a2cf141c28f509381063c5c8b98f17058e459c46a878d01963c9c4148e6111d6239c554850f0e12090c2e686f90d1e1a9c35b87291e7e424a8b3ca6b14ca143c73088290196459a8b9ca67155a2a9454288d50a1e452e06588290a3941be26f86d1118f0b1c8a1469d9e7a39820ebc2c71e69024e0418169012502de0648cd28127020c89a81d701261a7454188c700e602dc8a58aa68d3b024c0eb808320f244d434e48cb821e232a34ec0b722da1a3c34e8aa11502294403990fc8d3b3984414869d019645cc4ea4a5ba196235205bc6b322d9024e0498083226a2a7455481d7150627448378a5313a22aa40838073153a143c89a80b7154e1a6452d8ff90f1e1dbc0778311229902de36e88e711d60b0489d84b1016d44ee160913aa0df01cc041915720de2a9a8abc69921f941be78b8a6511aa23663c88771112308e4155c0b901bd02de19e874b0e9e0aac38b8599227a3d2c83740938106075c04984e1226a02dc4488aa3139e142c78b88d8912312c425782c1067a1d3c15581790b322244449913d20e71adc837c5c70df1224619e874b0e063c5c73088350eea20b47c2879310563c9c28382c1020e45844488073024603bc83782f30e5a1a3c83988d29123209c52e40b78106075c04984e1016e273c5288e5b1052032c46a8f1714c502de04181d7012613842579135016d223617b872e816f398441a8775105a3e1441480cb0a0e3c5c165915700e6459c4e1810b024603bc07980f1016e1d96188906e816f2244446864b06ba08e406f80e11b8a02cc05b846f0ea6100c3b2506f8e960d84281823320de056a8b3c1070f4e209c52351579392292c46a8a5ca2771b547fd833d0dfe1d2c3a786b70547163c7b740938546020c0eb91352276024c55189cf1502142c72d810700e616ac41687f50f263e1415f83c50246128c07783110dd21a3c8b34093a26a075c730882d0fea1e4c7c2809315122724730882d0fea1e4c7c28093105620a434c80cb22ad44ee89d8a8114a24556039914b8b56443289dce61105a1fd43c98f852276024c544513b8fea4224525807314b50a8e0eb9135054544ce1608fb38e961d3c7fd86ff0e2e1c547cbc58f0ada155a2fec27b04fe094c0c68f9700490a8e04185fd067a0a8c5578aa113aa143c1888fdd11e90a8e19e86dd1e2e0b0437f86fb0e961d3c2c7871706220d840d682a302fa3d2c471889311a23d0e28388268bfb020c2fe89d514ae3c3e72d8df7820e23e641488cb81961e9e19b91748bfb3c5c72d8829105a032c3ff87930bfa273c52888d514c517f6368850705961bec37f85a10ada17f44478893139201cc1e285bb073e3d2c7b789cd0c8a1d222fec827020e15b478b86d114ba234446788390d4e298489285bb07473dbc3a441d781060e8c0eb85fd09be2a9c25787a7118f41e452947a785663eb41ad835d0f1308e46d845fd89be17f472d90790d3b20b43fa8829019645b434784e322f2270a2fec9d51cb620a406591728bf31414177822d8be6025c0f241d78746137c25884af076a44d404182c5045a23a454e8aa9154e1a644e8878914a60cf415582a7032a091c11c80b903ae17e453241d7820e145c28784710e1204cc19a815f0f1a1e443de85b31e4e1fb43d482df090e120c394823103ae176c07985ff0bfa18dc34e837e8f131a641da84e310d221ac6fb80cb1cbd08b60419135058a08b41d145f9896212bc19c8f0e845b020c26f84b1095e1e2419e82ab054e06542fc8aa3139e142c72d88290f4e209c05c823914c60c0c09f871905de1d440ea862f045917e6041833d076a141c730882b105a20d479387f50eea231c46589d7111a22441888f430d32431c8528729006a03bc2ff85fd0bf245541bf811d0faa1bb437985830d8e14e2465ce61105620a40658507076a) (ReplayFast.packedGroup 6 0x45842bb85750002366a6cacfad0e1a1d342f18d59048e0c6417482f90db61b5c25a907b0cc6189c9108d950ba619241fb8e7b0a0a023c0615221919e234430d5219863246a6386873c9c3f0d0c00483648f7f0c6438687bf0e7924461698a668f7f3eb436d870d0e9a1efc33185e30c920c6412382f9095e0b14703862724263eb4386874d0f7e198c2f182f90632091c16283631af60ba4119907b1221381e0c786bd04f1244636d85e30c9217dc123862f0dae1b1425a84af0e1a41e48b68fd10d1e1af43138d5907ee14140968145027a09dc06181771cf644948d98e0723e6387c488901f0a0e225c14191a8a3e726d42d5897a9c3f47d43c84e07936222f44d48f43128535ee8f9920a9ab3006400d8f648f7f0c6490c42f98632487a000c0011ab1000e16982d91af500067038e1f0ad20b4c17c80030f821efc75d87a31caa00040ed40038a6e14c416982f90f823aec3d78e550006093a90fc2c5047a0d8290ec2d31b3d46a68d488c09223244449d88d51161486e18c9180a4330b141b0521785b20b3c6cc4d95a42e0b641678d94a42f381c1698d9aa42b1dd441a521388aa1492908c5ab1c2d483e06890cb02bd48360bb817b1a91482e2f781e29f5f16647d7520987ba071c1ef52078996147a7a8cf510e79481621d920389ca147a900c74d0e9e1b6c7b751ff8a12147a8fec0d3193d47ee26680730a423e1c86e51f9905a39628fbc8430b59465e233901b8cf2111c339483f907e16b2023c0470096123a7dec5490a9e19227d0c53d0c911de60d086db0b321d4207ac029203e05942778131025e01443ef80f506da1de27b3c7f51f0a406a77fc4cb1f7a3e82145c4d71ece3bfc34780ef232d05c60b88175051547d642c8658a36346c441551f385d20bb40a181e4a3e3142c28f44ed8f2220143c7851709d947be26985ab00e604a47f783c689db02ec1cf87df09da10e28f6cf85073e47ae05d90fea3d3134c09251e789a645528f2c13f02b1406e26984e3203604928cbc6cb232d1fae36584d311aa04cc3c78f5b0fea03bc3f5459b8b3606828f1c4d71dfd47860208045091d3d46386902d1ea1477e7b2874ea3bb1c2439651db810e031a8ecc45b0c8619da40dc4ed07d60fb440b881b00aa0e9a8ebce551a0316b440f879e99e7340468282d319e51a7634e907ea17f168485f51d5814a00928e9c1950519186e2f1861aa3a3188439e51cf8c4210c28e6c44708d5472e1f5843aa393398c00451c78c2e1cf2845d08b0f1d471638982eca38713fc3a651a38216468a8e0c23d0c511f763ee86f09eff1a647bf51bf8b5634ea8dec5ff0e121cba8ddc3791a653dfe7bf84828127024c0b351b9827e0c0c0ab50c38a1a0de486147f18fe2221264ec0d319393d6e0878f5b20fd33661cf8cd8a36f1b2c8cc48158e2e1d421ddcebb0ecd0ee60ff8e9d040d03a60748114824f11c41dc880b102a16cc40b875b10d6049c1dd86ee91d3041c7ad901e892b0124769448980e6414a1dcc471092a12241dc81270efa1d6c40b887511d10ee61dc83bf102e21a43774cd980e633621e5c3d7079612f28dac507090d46ce26384d3099a2f328d8c7ef082545862b69160a35f114c216479983061e6417e4f899f1239628d6c10b024933362868ccca3570de424251a98dda3c1c28f51a78d3233328d2c4d30fea3e1437884a70249468e08389e8a3431174295519f83e604aa8cec23d040d466e0ef8556a333131434c850f1999465e0858fc2992b118c295483d907a1e7a62dcc5b183e035464a5195865a043c41b834ca32704fc8ad40fd871a03f478048f191e20f723d3c10f0f4d46460648337017233028c7c3eb231b030488d518b8c2a10aa8c4c3390169461e34c86eca30b137c2e583dca30716540d0517d9cd223528bcc00d00f145a605d8cb8a2cf01d401251618ad61d0289ac5a104661972896c23901bd40f62ff84129fbb0acc7df4009810605a400448ed81760e7c8964093a23210f2004c093010623b40044eab8d1e1fd42714cbf8116079265ac457089d23b68b683190e1a1cf42b988ed11d62a94473902d150340f43a448ed8eca1c3418c88ed139e2a7c5318f2f151a23e6284882691db44d48b683190e1a1cf42b986ab11da0c8c47c888f1126274c52dd02d1e8123e68bc88f5820e45d2476c3190e1a1cf43a688ed058a198c1b048f1807e3b4a476c8ef11e645c23b2d16d06321c3439e8573027e0cec73b82ef1f5a178c0bd84b51eca17661ba8504816315ec36140098eca020c89a809300121b74041833d01622a944e88fcd0e9e29943218a97019202ec19a8cc0816302c455189cf0a1645a2058c6dd067a02c44eb89d513a61a647e6874b0e9e271438187170c863c4c0f189cd019202f465582d1198102c628391610a0e1b7419e80b11f9a1d2c38188f50d323c4c17980b5857e45fa058c1070a0e11c4289833d11da23c45558699218e3984414882b019616cc793848701e603c41888fdd14ce04cc384815f0f8a1ca405880bb016a1764202877691cb043c47c8e60801300244e889cf13ae27548bd89c2801344d428b81070012239454e8aa914a62a0c55384710a1e0acc36580730d3204a43be877f0f0a205c2d98873090623a61db86ee91cb0024083913511ca2a8c5508a8114a2142c47448e5820e141c8be88e51d56)) (q (ReplayFast.packedGroup 6 0x36768148d9d07294b0e09982f51e154b0617a8f048ec318dc95d87610cb14afe8cf81eb1b954af631b92bb0ec242e295dc63723954ae67eb834ea56f002c00680c29e53136c22c8f289f9302e41978fc902c94ad61f580bb02be4ace88c84389fdb0d447f68288a0b304cc1948fca89cf139c82c52b189b611641d483dd07ca00fc8b3472b8bfe1caa957c329020e48cc7348efca55b1354939502589a60ad43784d1589a6409267bcd171a2a0b4467b528fa51e275a955c6e9226b0a943944e098b6e170c7b74ddf839244d40e74dd7814a0c6c6cec0fb02b9365e09e809f02b136366c68d9d1bbe0b4c7044d8d9bae365c1678d8c9baf0b641688dd6a5530dcc23c84bca54f05f40bc82a8a54b0f941ef92a38ade3b4a6f2cda31bca0b4c70a52a1827605f412d85531d094a7e238850d0fd920368e587610cb51bae40683c089331bac24c86f29e4716ac7915261898a498294ec14d015a062494dc27f04ee1a1412d5299912a225c01252979186231401252958a22132c28f882b0e673c9c3f78699214a03bc3995293827e0c1c948c0ff02ad4a3e2ff89d2a51b14441bc8f7ea5171354944c0ff1ed1496e28691aaa37b14448de50fd89a643f2871c4c921c54436269910c9e47130c79150838992420a785c32f1e151bbe26986eea4970b2c92d521f858a492a8aec30f243d43762b08182a18f13048635013867e45727edc4d3202519fe26990dc88eb0c7c7ed40e788ea039a239c4730cfd0fd61b783f4874f0db41d3448b8af2122a6edc0651bb503a602c80e883c302440f0528789ba3fea0c2c16f030942f6260850721794a1626a848e86131c4c1848fa8a507096443152819eda058a93fc51d105e49f642c865ca4f71b6c36b8f6f1e7e1d3276cc4771db149e606585170e123c9409984a10f891ad61f586b4a4ef09fc13b86850d851bbe36582b30ddd44b6039912ca4eb0dc4939c0ff091d40de1f59036a4e31b4425e526f85ea46f2399c5110e521ccc27882f321b6104a479c4d91ec5237e46f85ff11e549b6181915b827e0cec8ad526b8bfe1a6472852699e4e1ca2811c37106ea408a933c4d51ec549961878366a4c7130c26789aaa4c31a642044f8f81fe1afc7c7525f8186114292ec5030e7947ce8f989b0a4b7090c2e681d0a4b3090c1b342e385c6141292bc8ef040149561ba847924a704fc3898504a3170dc41ba918aa36314241f591b11cc149461b883750c2a10c2927c37506e63dca8c2c37106e64612926c4d9091d492e0c4823d03a549264ab837912b9491e15a91e8a48b0c147f4c18904f11f967f487e50cb9490e6ea86230bca1d22204c50f0812121a245c48b073129be2dd8a6e8bd7163c2f585569f6713743688fb28e571cac2738732a14b132c85247eb86660acc3f55241a04e059291fc0bb02c90e6e0228575073548f605e8a30a47705f40bd82f0a33f022c8cf52398d1a155a350c67d0d4148de41b8350a46b19f412752338266407a918c2710e75092e3e087af049548be132922d829e07fa915ca0506f227fa812c10720491cc62eb86048bc309dc0f7815a8bbf177c2f087f10e61426616a9098a45314f40f3405380a60662913c14f04ed489632892238b0216b2910c64b1ba9486e3068556a433015c0625217866a04cc703517184f2122c13b50c380563952774c5e903da3ba2826c5651c3e3af43024d018b0215846808e1f805e3952297c52f0a661812703c0bb204e058a6eec30d23c9376e25d87490e96166415081a09bab178c3114dd388de112a6cdc4d90d623d8a6cac4c32185362e2b585730ded35de10c82291aed35ee26485209ae301843bc4d4f8156056a63cc4cf0b564132477c1e303ce022c10348db8b8e1bf21eac03f0ade0f541cb40038bd215dc0f8862680031c3418c873d00020c6400191710cbe236c18c870d0e9a198c30b8e1e91b7153c2a0921f0c4d1efe0f381fe8cbf1c3418c8fa88003000c8b8854f004218840f28621000105b6265816d0a410be642c882e8003000c8b88fad00461b5c83c80010eca096a0b6d1f5105d0006001917100020c6417488d11b1e37641688de0800735c411e800302f60c640bb80110a861c3410081ff1f520e6a001c8db02f60c640be82e90aa205dc0b6854300023eb436d870d0e9a41ec17c87bf119e23bc6a78ddb1ba631e401b8569030a1e743ec8d7b11ba102c32f80029af7100c797837f1ae70ed42e947bf8022007c3df80ac9ae305f40008de111df0c640bd817d05d2233c83c83311191236e0bd831902fa0ba4000921b05f2236c6ea8ddd1b160b4446748db8aa2150c18c870d11b6189c39e48db86323eb425c84af0e1a41ec83c873b0d1e23dc46488ef0b56236c73a83e311ce01ac26590fc8f7f0c64386873d1f5a12d421082c5028e0d8a33cc5750af21d0230dc64308ce19e2143c27f01d703ac12d40039bbe0b446c640018e1a1d3490c85e300020c6417c82471f5a41e46bd828700061de41628e071ab10a1e12383190e1a1d3417c92190bc63ea470f8d7b05d2198c7d686db0dae488431386bd0aee0b1413c4003800635cc1678d7080031c3418c873d0e1a1d342f18001050e0c6417c82471f5a1b6c36b9079058a486c7038d7b05d2189c90b8903120e186a000c7bf24321c343a685e306323ea417c82470e3e0d0c70f8d7b1b2a) (q (ReplayFast.packedGroup 6 0xcec38c8e7723aa141431d86430801438e09d80eca18f0ae4849c33d22fd1c8e188813f0676464c130872285cf09dc17382008e470cec38c92e923aa39dc17782411d6d1ba639186e9260a278a374c6e90e464c14265850913ba26bc34c92f88e471ba484987230622142494a90c68e470c442848723218f132c28f882d1f0a20a40658ad500e6041c09482ad25ed424e37492f121260ae487150938dd24bc41889093218e438a849d2f12126438e28484cb0a3e20a43ff80cb25fa438c9718ab2a5e34bc415c84cb0a12147c41687f510521ffc06582ad25e64c0434c86c50dd94bc618892f106760d8a374c6e9260b0ae418892ffa126431a94ac2b9218f0cf41b1472385721c8a2f0c2b906220ce42f082b906220ce486345e1827e09442f082e88c6318c480f50c7827e0944174827702b6022c02180aca1270ae41888723867a0d8412080088dd31ba484984a70d8a132c284851f1052032c18892ff0996142428f88290ffe032c41583110a264bf46969301252a1c8c8638bcb138604cc52350938996142428f882901961ba4188909325fd4c0e162835ea127132c284851f105a1fd441487ff01960c4497e8d370d32116c37682ad06c60c8c19d90928dd30c4426585090a3e20a406586e925fe129c36285090996147c41487ff01960c4498192fda5e64bf2981c009218f142412093010b9e487c863806b20a54c0619d90faa07f190c386903f0e911ba628484cb0a3e20a406583110dd24bfe4f182c525ef090c8bf92e925e91ba618886e925ee1424265851f1052032c97ec31125f24bee8c092f5864648cc97a52f98622225444b89eb14b745b438690390d56296c39e52f786221ba428484cb0a3e20a43ff80cb25e70cec3b28e7713d618bc32181070fa62bba374c5090996147c41687f50d321bb437485a100124bcc12090c7855a47641b083232127431c85286990a12132c28f88350eea20ac793882901964bd4971870913c21ca408e80bd21254bd647a89d8a5e71424265851f105a1fd434c86ed055a4bc600492ef84824ba619d8360a59f0c7c96752e78566042c7c446bb87c61aec1f049678a1237dc28f42ed8176435a07ac2ed16ee282407a8acd1cb220a4065896681eb0bb407a8b7f14122ddc72c882d1f0a20a406584cb056623547fa8b0f01de05ac7dd52cd89ae3d9a07ac2ed14122ddc72c882d1052032c07a8acd12cf3f3496e8b0e81eb3e143fa81070996144c4b386cb056619fc8bd84e311aa3fd407a8b710d1e2c3c07783231ed24a3e25790fa9d0715d424a4dd386f238d25e5cf270b661444262869909064b9c94f49af86f23a0a176c2ed135e279c51d92cd09a6144428f882b1e4e3f344fc87090dba0cf415c8311117a22ec288871f0806374c51a80ff229a1a3c5e587289ba73c9c2d985110e3e1a647e9872901de2f2e2fb8253251d26be51d92cd0a22100c18884d30a3e45ec4168a350fea03fc204c4e30d1e0b148a642ed9ba64b3417682b90622134c4d789b1067a1b747e68b3f0e124ba407780fb01ee03fc5e58699081217dc7668aa5004a062404f919ca5db113c22883a908dd4ba636e833d05720c444d789b10e3e100c5528253031209fc972c5731f17375440a862285db4b3457c82b30d960c4408384d31f160bb459f88d506661e3c3fa87b70dda0a243478247058a09ea7c5c0ef01fe3efc5e542ed86222be409f833b0e320bb412382b30d96041c3d383371f15475638c8ea705dd399e1bb84929ba7399c96684cb0a22147c414882b019616cc6e980ef1fa603fc7e692dd1671094e15c8311047a0624766827704024674129808b23a94b8e28884cb0a3e11c4863869925d1374e97185110996147c41480cb25ba100c18882b9229a1a3c28884cb0a3e20d43ba882d0fea20a43ff80cb1ba545369728f689ba73f344a089430dba0cf408382b90622100c533818904fe1b04356914d0b421ba42519123166244943a884ff0e2e3dbc8b785931ba54536188921f00d64532971c51125c63f344138b38a5c71444265851f08e2431c34c92e905720c44370833d1f9a4b8c53392eb847a0d7a974c82b1e4e20a428b851102661c243e292e7880a1ca2971c2b90e3e002411e818924ee09fc29e857324ad399e96685110996147c4168f851cce03bc07f90a515e60acc7fa4e67858a144473383110996147c41687f50806041c97182b309c63d9c34792e589ae4272971c4cb0a3e20ac3f78919122e3974970c8271579397623b8311080604fc38c833b2326056c177850504b2026404583e90be6100472e83770926123c36084af25bf44948384e678a22132c28f88290196399c3d38af29ccf0c44871871f0dc245ec56c8a55047a062493b8a490a76399c90f92db80b60682966d2cd14862f5c72c882901961ed496d8b011f9a2d1c96ec33524654b6e08386cb056623545a383030676464c123833705114b662be8492a5af05dc13b52cda59a28ec28492d720f2279a96bc4d30a3e4b4441652cda0f21d9496652d5820e03bc08e914ea5a7134c09486f100d616840e8448d89ae1232966d2cd167e2be446a878f25a33aac8b652cd9cb245b4000868f06464b32967c0ff0d7e4272966c829105a032c3fa923309c62af2965cff525933e1c72b52c78bee1a3c39f4ea59bae0c6c75252c5854a1262814c8590f99) (ReplayFast.packedGroup 6 0x55c09e813b02ba46e4982871f08061b8411e80ad008600e493b8a4904ee073c29f825b05360d8a982c16925cf0c441b345c1858a17049738bff26094c3e0fb8628a60b0c441a1929d84fe482e0c480089dbb062413f45c1858a1b845ff871f0622100c2e0918d25ce0d0c1d385ff19ca3864982835d24160b348c9826724ee35ac2ac80331dba3952905c6e108061c7c8c685ff1c32380494e92f3023a1b7462b8e430e9e45740d5846b088e482c6c28cd3043a369a296c52d243d4c360e592db03a54b9e1628343074e17fc2e0871f08060c449734253867a1b74129530b83d619d2983c579008a3b4a8c6d09323192ffe5ff92ff82d23f12978c107228140be2888415205e1ca214fc29f053a12f25ffc2c506220d0c1d385ff08ee1704201914d0d1e1b045ff92f125fe04fc982835d26161c648c990fb1d0e14140be83751ec94c1611c8dcaa5ff17fc7008e190a22100c97b929d127e24f497986dd1c8644f43a7864708d54a7671782d11b4e4574127929ca5f31b743a752f786460cf497987090e524bd643d80cb24654bce1598abaa5e311dc38f86291baa188c2f385e90bca14140a3913506ba1d32973c36702ba34fc971c1fb0c514b6636e9306a53b0acc529519988023d9496f5135831207fa84ec5730aea124a849c53f0a9a188a5ffc31106860e9c2ff85c10e3e100c8dc815717fe33366668d35867a4baa666cdd7027a04ec94e815c97ff055c09e815d0c5202b407e846f1a691c8e1598d1a8b830d0c325824902d214ac29484af0622055c28182c506ce19a43a4424981ea09241d385c10e46132c07792e701fe2ffc83c92f897ff4c144f547238e46132c07792e68e4703bc07f9305214a278a2e0d09d01de134c36582b30b8228fc18c88b9116a45b4391868f199a28ca2e0c2b30d9603bc8cc80ff14650e9e1d385c104912ff6159810f0d9647a47e1877d0d1e032c8b688d516852ba673491e88b83043c07782b323d2232c3be43a7849203d41d385c094b744d43764675811602b21d3c6750606132c0778e59105a3e147fa82ad074d22de0ee82ee8ceb132c0778e59105a3e147fa8829019619d418892f525e522ce76680248ceb396426580ef105a3e147fa82ad062203fc97f45c1849203d42018675060604fc2e046e9819645d233ac10715d203fc9848abb0e1204cc28b8af1066a2f2c3c69232849f1b74905874e849303d43748675049e092409f83030806170698084b525c5163634c8cd6849322e445a8249147e0c6452d424993ee0b1415986cb0a22134c18883310e12042c45b88b3080637c45fe87af21262ffc44084e30e5221a443986010f6a205c3c28289051a16341249099025201cc40d424f8cea1ba407a824f0676170498552d39d864b628c8c8cb10d146362b986c28b83190c8c8424f849e0c442e08b43127e24f452d47af85661b2c3fa87b709c60a24347824704f5170619982b3021e1b2c12182c511aa1e3c3fa8f850f6e474c96944098c861702127c4090566134c08786cb14ca4574191918d0f4e0bdc3c787c10fea3e143db87af09c63fd4144869101c6093a204c2b309a6043c20488d50f1e1fd47c28fdb025247de2d091d980d6487a8c6c31123191026384813306660c440878517080602e40b3878d0f1e2f2c3fa8409153946366f890f786b634b2391c72322d919d637480f50cea427698489e4a1271a3c34c914d146540fe1cf92b48ceb041c37480f50cea424c574d30915fa244c48a83110e1a40fc39e8ae9205a463a849d309058a041c56b807309a6424c094877d01960c4497b509395ae01cc28883110a2e0ab48498abb25ee04cc384878d0f1e1e447938bcb0f263e143b88af114a643e40c48729017217dc06c80992339424e12182ad06224ba233ac6e901ea19d49848afd0622041c48989150e1a40fc87b873d15d240b48c64df58336009233ac3110dd203d4201867521261a3c34c8ec315e20ae42f08df4a1270c4484991d906220ae46fac33d0dba42746fa874f1be209049058d9105a229928ecc51115761c2487b82c5157604cc28b8bfd09ee1e5497b50f787d20fac4118ae8a1270c4420185e1058a244c48a92e906764c049858e050cce19a425784b924f615e41ee467586221ba407a82ad0cea1a3c34c8ec321262bc233ac2ad06221ba407a90f721260ab428883110a2e24544898abb25ee090c09987090f1a3c9c5e5872915e217dc7618f0107161ab433a50f7855a0c4407a83a784864ba202ac58500aa0e9c8fb46e98dd24bc407a45c19046476427f83fd0b8243da985c33b1ced3ee63db8fb8a5e70ab48bf52f19cb220b43fa8fdb09c6132c3658311056616843478243058a44fa7a8d2f303a539760398adc8e471c347a846e981ea4bc439186e926123972863c2b9213b0cf41b04e5d8622100c12182c5213a1ab44e1818904ee397412d8017001e01e497d81c90b6e068272ec4cb0a12147c41587ef112e225472e47238dd23c0476186ad0d8243a426b927508ee0c44863868f0a1222544f58e5910563c9c4e182410e46276438487290bee19d679f867507a219ca978c0f50dd24bc4984c33d04860c4415c8360a60f0c440c4825302f6080297ec6090aad4bee90f818925e714b403c52f1a5e2132c284851f1052032c18892fa8c37186c33952f188ee0c44201813f25c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3424f46018d1e1a645b780ff25a609f224fc24916f6092458684d3211e020c18d92330f1a1e3c5e587f516de03fc15d8bcb16de3c9c38481330a2225944b1895f12c2145c201914d0d1e1ab436086ed0e52127c36486c70bfe17ec30087ed10322ddc1f5884f1e7e18e40b58d1ca5ef08d47e452f38b56196a8e3c70d238d4b9e06092baa45f03040b3911925751aa639e873b0d52398a8fece710b2a472609e85049fff12647ff8654a377092484751358a06056a847c32f066a2c3220ac7f308293e7615a92c09d3b14ec8fe4d9d8a8215242e94bcf810e094a5e5c51702661c245e542df83da18a2129c057018509261248253179e0b7a5fec2c51f392f3e5e78bfd058a192c0b4852909b6100c2958469095e14b418c84030c9608f48b6870d0e7a1d242b986450c4d2ff60b48ea3058a08f41888363067a347c1598a58979f3a8c0b48bcf0a52136c20183190bc2090c11e8a851a660de454f4bcf9d4605a4201824317a20c448238ba1136f36748dd491380e630ea2f0c679072514b60b4831906cd0b7e16282df0a5a17841599079047a294a2f0c2df0a5a347c1ae800085bf14b41298343074e0c44325840325ce41e48b6870d0e7a02e411c8cb11b6237148e682b30e921aac48989150db647220bac17302ea0b7a296c24925ee09241a183a704a60c44296868f08062aa44db85e1179e423c5fe814f23392ff64dc864b0dc244d24dbcfcd15fa1e2615987888bc3100c1a183a70c96424c124852d06221a3c55485e1136e2f3e57e8bfd01de3b724dbc64b067a1b747c5819304f209fc9178e9d168517868478189050f0a1c13c452d84924bdc124825306860e9c5e78311136e26e432584030dc2459c55481890a5a4674100814f014a1784524827705ce4a3c0e582e10ef114b68c6852d04fd2f3e1248343074e094c2698311179e041c4dc86e11686428c57e92f325ef08f455452f38dba0cf4286864b0686100c8478009031244d4077814f1ff246740358f8b0ad6074a89ac189067a44d48c6827e84a70b14129506d89263b0c84e906ca5b3124c761815d213a29ea947cf5100ea074a93ec0ff1d85094e20182530d1e456e18880ff2299094e97f82529db313547b490b12509363607f815c9a7b0524282425381fe094a666c2d31b21165604b81e6882b0eb476c430982ee05ec0ff425386860e9c32584770492100c3708253060604fc2f08309137226dc57e84d322aa43f419d8719232647545ce806b0a0a0bbc12c82c51b1a3b0c2f9826703a645bc19c4253858a094a208c41109ca1052129c343074e092420183110b2a26e44db8b43199a34f4851825315f9428e27190a311a944d611e92d89a7b100c1888595155133361888595229a1b0432584770c52188c2f385e90bca14146668147047a44d24d2c5ab1c7d165635f914c8a7f12bc25882a88673074c0e485951cc9092629f8d3d067205a4124872386764a3c294424984921c8c4d24d3582661c2416f49a58bfe269268dd27d110526960b48d3e8e470b140b4868f0492192c38f84030dc218a48498315047a365c8ad835e8673346c69e931906221a644d389a50d1e14fc12485ff0c961c7c1a18403058a14b469a82c506220ce43918af08a5b03ec07b83110c5208f4922818922ce48bc0ee85e9004a188c2b5852ca2cf0cec1af4d1ba63234f434c83110d1e14fc12483430806459c68d8d35829e4bda68dc4030a7e092469e868f0d324c648b382c5062217fc0778d1b25e634d454e5167858a2cdc188864b0e3e18a4849823d031209e4075908f245e0cf474ece9d066a02e411c8caca11f0cf41af471da63615d4282871d0c45379e1e8908e9b1b11dc11e82ea9a7b14fc98c8d8d02d209242ff8de71a7a100c124864b058a0c440b4871f1f3a18a28adc0f701f6062413c817d01d60a6c0e481cb0ad6188c2a2854f22ce174a702c4c51fa5379e124864b0e3e100c3708701231a1704188826904ea456c16281690bfe0d0c1b38e391c32379c6b5823d006e15a472a81e30f36369c3e182d305ed363629f8d8d02a2053c98c83431c0a4bde004919d83124672702c53f04924c646c6932102a2053c2ff864b0a221c7c2018629047a0b14702836125ee062492282e103fd4c860a8814f0c961c7c1a184030dc2463413a919d00114c7e09f91c18e320bba6c6c53f049217fc32584031b1a0b1438f831106ce47047284d8da6320b1429f82490bfe192c077871f08061b848c685c1062209a46c6833d06764bcc7004d8d86be464c11e81e31b1a2992979d2f305661c249308af0a63b02e411c80dca63715d42f38622a63303fc29f45f98e3217e298bc4cf1f314c5601b856922620e02988c5e90c4547f62a2862284930b1412451658bd2079a488cc3b23fa343a124c343049205a448883151f3b08f41b3491181fe24441a1824902d24c441888363067a29547ce8699153d3e761598e0486730ce47ce825122c94c464888343049205a48d0852b06220d9c3378671260a4c443738e1726271c947245311819202e466b4911868609240b4871f0dc203fc2e0831104d209cc1b38363067a0cec988823d03c624441598a54922337c46e889111b214c460b492589beb12c425782a9254e37d2982c0c9017232e25ffc0bb087114fe162853e8b8314f42a686c28a7f17040b48bff0622) (ReplayFast.packedGroup 6 0x4a4039860109b63dec2928acd08b20aec5b480c922d1429e269877d0eb6032c43a92330dda0c8c3628fac8c03253c4a6860116a51bce05c877122590f061bc91ee82ab1fd43c986f302aa0f0205bcacb016d40ce3e583509cf30e7c241880f23d52f2e04f87f2867316840e741118176309a076c2bb068102de08380b7162604cc0888b7517962d5c7bd8b7f0672134c589811102662dd45e58b571ef6136c28684030dc211641d4808301da1a3c867831b0752116426d813312de25c40838189223e3ab4819827f00ea03bc07b8123004a1df48538e78a23f041c15682bb025245f456850cf863601ac95283e5001e02940c880fb1d5a09f415d81c304b6424c10340ed86360ea422c810709b62dd44b7897109a61b848518ad105760624819806b00ea01dc7fc8e8501de056c0768a49013e4ac2819d2a507ca03ec5244dfb9bf646346fc4c479d6603725e5c50d020e134c81f807306f22db48178b7f0b563c8c8f7910701de0ab4041868f0eff0c6c76e4111820e04cc94592ad09aa04447bd931916fe0ce688f8b6c82231a3c8518ad106ee041c09984030dc22d5c2be90b1007e0aec039903f16da40bc5bf833918f208cc3c7876f10ae4bcc06f822b246502de08386e10a22311c3bf8f7b17962c2c58785ff02220ab48198b090176020c18d8189216603bc68e80b6a167498470284f5219d40ce623877f1a2b136c98c4111988e1dfc5e58b0b0d323dec58785ff1246249c2888fbf218a03bc58480830636062468a806b00ea01dc87e8ec51d0a2ac404f81109a2b116458584db0dc240cc7948ab1057629225e5cbcb020e14443848133264e3dec26d84d308062d945b88459075217fc96e878d0f1e3c9c3fa8f85237a1ca404182f30d1e062468a82ad1d5a09fc95280ef21653456269812923d201ac0778f2904fe168415d8fdb15911dfe288810709a61dfc5858b050d3201cc1bc8483220e202c2d580cb0ffe2c3c41c902f16111dfe041877f055a34545e5831b0e12144408384d3169e2dc403985ff0b560624955868f04fe03bc091877d20d7032c96e4d15820e14443848133264e40bc5e58b648eff041c269877f205e41ac34c8b4f16e21f9e03985ab025234543f38782a0d7041c8358bcb9796439e3c692dca0d72d3c77c8b708eff041c288870902664c9c2698b65169a2f2c039877f025140be321845d234221442924f4180e64c5a623c10725164ab426a80ff0d1e0dc462382b301060c6c817892315621b747a080fd1ef64c645878b090bfe49a41ce8e9302261fcc04f8ec49e83248c18d92ad06e24a2c35686c101fe135420190b114f62c14430815b00e6140c6298f4108d244943a4502fa5164ab436086ad188e0acc370808306360ab41bb83710d1e03fc26a8511020e04cc384906b1ef64c9c8738909159a2b1c2ff912508b240bc83080991031439e083851102661c2499390e70bfe4caa993c517264d439e36e870902661444083872910f6220c06588592466057c19180bb265640bc04c80d102b642e428190e6a6573dec98c8b68a0d70c6c956837125161ab436080ff09aa11dc201857d216229ec8b8800d0022003c430815b04b6140c36e8f4126560a7c14d906b039d4cae7c587511ce2081298dc0bb0c6e3352623d2ad25161ab4360868f01fe020c18d8c4726563dec58785ff218a4c6c584532b92460dc4269840314f62c140ad80730a0643f480e8ab126534494991c6dd0e91311e94592ad01060ddc34784d50a22041c269851702661c2485193230bfe311c7bd931916d24c9e1f580bb256a057c24e93258fda1e32623c31b255a0dc494586ad0d8203fc26a8403216229ec008886102b6140c9928b53159a01cc15d8c46a64b3cfc3a490150e994c8e28881070e5221ec44280cb0f0a057c09480cf205d4aae39492ab110a128c3f483c4a6430ddc3479266a637135498cc4590a494316288810709a602ec93484a314b61bb427a90c510d149a605d83eb0a224ad421c84f524d2200277cc4d300e616ac0948ef9093140760838b05161201cc05d839f203946ee158908f821e4bda753cea705d540e636582b10dd93ee62b585d29f3f0ad497b4f5b846e2a92737c31f0e7a180681686008d8f03fc3634d1d84fe15cc93b4ae98d321cb224fc49f15970ad4540c10725ed258e9608a64893f092424f82b315963f341248963063e127c1598acb055a25944b084d3161a423c36e860101ea48cc3c687910b661dc442c816b017208e406e912d01be02645a8806b023a05740ac808321d203ec742818916de066c28684850816377a4b1c249093e0acc5658fcd04922dec24f8249161a1c2428882ad0806423c041831b031248cc3c687bd1e4e2f2c5b780ff229a09dc34782470e5234d42fb85ff03aa2ddc11f8200893f258c24f810704923f34565816b1f761e9c0778ae892c7134c24f91bb04922c34099831f020e258c56586cb11aa428c7ad878f0d1e03bc3db8289048e09f40c4808292c70924269849f23762c344b28961020e48cc3c787910dba3e143b88601024a03d4077808302d639bc05c82391f3d2066280815a8c031c3418f903915023d7224fc24916f6127c5658601161a20645b7895f8d32213e8c884e2903305ac94946c78d823da2300c24901060ccc36581070492100c18d88d521461e3c7dc8600893f)) (q (ReplayFast.packedGroup 6 0x4b2284dc48f21623da221bc39f1af620a43ff84368f9f426c3e7536785f2196a9b2c529095e3eb29b1c68f11d903f636e80fca6c305f40bd82e8a6bf3f3456f535d8642365a9adc6bf0e7d4d661978f48a5b303fc35f831f25b23e3a9abc39f07854d562ba85731ec54d4e404879502bd3fde19f901304a23fdc8385351866a2c4a9a7c3331eed4d3628584cb074e17fc28f8b6510554d2e28081589cd7041c735815e9d33018c74c53498d5a1b627bbc50b1eed4b2e55a917b16494a3628592caa06b40d416e5187898a461a86ec6991e31410e2889042a103133c9464ffd9ffa10b2773d0dd1dce42029a3d02711a94d1641a93438fa23ec29a0ceb301bd311e6238162a67f0ca4265902724653c2e0998f0aa67b143c99dc6991e894ce611a80de871f1b041c78492a66f04cc19482f50a1620cc9345335964a2cbc52d8b18a6671f441a7533181764cbe0648c9ea65b3fac1a9532b860e04fc0ab5329811210027b6cf6d02c14c66197923ea62f08d41a75305899647c2702c50f1c094bce18591ea8fbb133c2d5839f08e21f7295fc38523c6437c07e52b38a1e3d12958c2b511d14aae15a8f04a54b0bd438492b90e5949a611b834ea47f08ec05d9280855708d4155520988aa149a20ac13f0a0903f607e8415020147b6274851ea3d702ac0ac51ab8ffe1f4a887c49b221d110e22184bca34f146412451918172326a8bec10702bd45a6288872f09e210320aac5ab099e1fd40aa84a31f45455609983291c0d433e19690cea2930de489b4f198a1a0de42d58f18a26f13142868482a23f1c3473750f19e121412877cc771886033c6584f1b81760fac78d50cf821e48fa862c1ef0ce942ce18d8082a14f0c2c0ad508b8dba0cfc8384f19899e3c62842c59d05dd417619091c69faf0d043a5434b9fae0d2a81fc13f061a056a7b5c5111e89127e09f8f6a8493092405b849ea03b1a3c74d4f298d7a1aac2ab4f21863e1cf278dd2b302c93c6624188110b663a5c43590849d373a6c3764f098e3247541778edd8be6100273cc23b06a539061289244894302ec1f585110a2e04cc194870902c64c9c3c684a10fd938d631790709bf70ddc9564ac7815e3c2252dc3eb21e1257e09f83071c69242625a8748816f2b2c05b4291852212f2476c4d51ed1103e26d83a908b20f7a1e0c193040102de05b813f12120f0426d87191ef6103c7e68f7d0e7a149434785f708b223b452d82b312be2b1a52dc4d314b6447c4afc0b90ec123b64278acc881f103c05b890907823dec09f8fcd11da257c1598ad115921a642ff8511020e02e411c90b301de04740ad80df01321db45b2c7ef1e4e44da4afcf7b1f9a23b409f84d312be296e08387a7017208e43c787911f0a1dc409280dd01de45224afc10709b6100c3708ad1159214442ff86991e3643140778ac702b60ea422c8dfb24124c1c1cd8e4091db2dc45bf895f1599103e83380b712120f0426d8f7b01fa100c4768b65027e1c6423b850507d24a2c95680ff06ee1c740ad8099220a296c1598ad10a2202e411c840f01ba1dd43fe4a5b820e296c56885ff0472380495f826105e12d960838acd0566296e7b3878f0f4d23b609f871908ee141426d86dd067e4c643a891d505de17bc200476184721d821e0c909016e04fc2018e351f9a2d941e082ad05662b244768ac287832d9405b89091f9a100c09f8e3509a60f045a78ac30d96296c5ab8f7d0d1e3c8252dc50d0bfe1a648d386ed14b603bc435815b0fde139e04c84e68783041c1e084d322aa2b225b2c0b7027e242438c923b1f9a100c71a810709a63c645b282b30d522b345648ad106f23b7428686991cf13c6638c8fcd24aa39bc7be8b53159a1a3c03990fc96cb134c20180b7027e242471a8fcd16ca041c78c8b570d521a643658f21a3221bb278cc50d027e134c790809902b603bc8d58f1923d13c861bc850d09a63ca4365928d16fe40bc0398f2116d93ca61bc8acd15a23b7434c90ee96cb041c5b88b4f00e640bc09491ed16c938d607f8e349e470aec7664edda05e3f345634e3582b6242e26a91e11db1242618380b68d533f345614601a0321aa22f0c68f214502de56580b7020e134c3008909055a0acc558831f20ce2c2c2f08b0f11da2c1468a8b0907d602ec38686dd223523c622c83a909b623c479448ed8a1a134c76e45e19616041c2018f7b160a178403983791c6a11744768b08921318044918927016e041c269831f20ce2c2c4848b0f07822c1426d870d0a4a3d7439e84590d56417458449099616100c7bd8b050bc20de480e845d1c69180605b81070266422c159831f20ce1c3439d873d0d5617dc300903f09b6149422c8f23158e2424485905d87d602ec88d86db1cc6020a81fc70d0e7a17dc39d868f0566134c7918ac3159216ac03983790a1a441a791c70d0dba3eb43a483230c5e48cc3c8885920b9180618f870d0e761aac35e873d1e46429c1f580bb207e446c30086dd1ef62b32853c70d16d225644ad8e6e9e4740bc566896b12d24ca276ec3790b5601cc7919107010603bc3478edca11704cc05b810709a61c347ae868f0d7a1aac85390a3219e136c2928459223e02ec95a815f0946422a88fcac705764c12867c64b08063be44a7894d15861b7415d87491bfa449423450a78e1a3d74347831f0e7a041c26990a3214e) (q (ReplayFast.packedGroup 6 0xab437686c50e951d76371850b099647c441585b31fa603bc34b84cb0dc647c441687f506da3ab427183030676464c12b8fcd027e1c64177923b0eca0d0c370800903ba1d740c48d1d040d1d761a186e10a32026405281ef269a2924486928f00491a5e75686e30686146434786990d2e0e9c59c8baa8d2f0db418186e30eba1a3c75682cd1f9a2ce434b475d899637dc8f846978d2e1a6434784cb23e220b47c28107105e21644158f270fde20a4065850b06862b7c2ff920b058a09fc0778f8902461b9c039806f0cba1d74069815e9d5b0db409f871906760c0c1778e5d8e9a1d2c25a86db1fc23a32591c0bb0fc11b8e1b683030eca146472e937b1cb620b441a87f50eea2c8c37184e31d5a2bdc11c80b901ba02649c04ead8996396c41687f50f263e642718add06760d0c370847f104a0b14077891b123b08f4004491b8e32482c52481d3039601d43bc46e38d1e2c8c1b687651cba3d1c37182c522b63d4a371c2c50d261a6c238836d06060cec8c982570d1e2c8c08385190eca39749bd8e5b105a3e144178859106a1dd441487ff027e1c64177923b0996145c77182b30dce1b8c573891b123a247c40b92e72226162452c81dd1d5a009405c8633009e44b484a4ee388fe1a3c18183431fea03bc94e4bd19cc22f4272ec36d1cba1d945918b0123f60acc5d0828b11ca2f4272ec765060604fc72d882d0fea39742718fcd1e2603bc41280ff15ed39767e6868f1cb620a4065813f06061c6419d82ef232648ec3b282591dc639747a9c7a715ed397672d882d1f0a0d0c2658e5d05663fd40778d4f001139760838e5b105a3e14417885909960b1478980ef1cba3fd411986e71ea61d32789cd4f14b1397648f80ef029e099409190bd00d639741bb81d322de0fe42f484309dc704fc23b938101fe3b8c2494b239f9a0db6265938306d924de7a392dc911b0cd47bb45fd81ee438a1b6c5190bfa2c8c49b84cb1cb62234414882d01961fd47c2836d0172138c0838165064600044a58949158229ac18a82bf0dba3b34000902d25ca3c4a1b6c0b90bfa24dc28c8b23111a1a3c8b68e5b105a3e140838949129620a406584350996145c0b2815f064613bc098812f06da29ac5608f13857e1b74766831522da0624816827f1f1603bc2b591d902452c8e1a18b22911b10d405c8107099647c441a877510563c9c3f788290196142c28b816502be0c8c27784f5026204bc1b6888d0e523c4c2fb85ff05e62ad4497893114be1b7415f8ecd205b46740a7809f014a438c012488d86861a3c34c8697047244b406f806f205a1d7627985ff111a10343e087d707010db64168f850fea20a43da84cb23f61b2c7ed82b30cfe205c2d1817100da01bc1b6875ca05b2c948ad82bf1569223627a85ff111924de2fe93850686146449b8b23874e2ca249bc4cb0a4220a406587ff020e2c8c49b8001165f0c8c47a4b238a16132c290882b1e4e20a43ff80cb020e2cbc9028b230bfe02e48694b2f8996148441487ff01961a3c34c902d240a2cba816c68f0d324cd459cc2c522b52cbe93e8b2e8bfb132c8168b390a4220a406592dd0bf93e660398f9892670c548ce488987ee114c9c3842f0c5e43b22fec4cb0a4220d43ba8933111217f49018b208bfb02e428584cb0a4220b47c28107106a1dd43fa882b1e4e20a4065815f02ca13d4191938b0dba17f4789872905e617dc92f8107099601cc84192d5a5aa048a92fd25f14b917f63478699058a3b3489682c512520c442fe538b8996148441a87751052032c8968ab38f4e2aca2fecb19125603fc2fe488987ee132c290882f10b220d43ba84531cf64e1c057862f0472037432c80991111480e05c912c926f480c59a4933820e132c29088350eea20a43ff80cb0806481449b8933047202e406e80df02be009c0368131025e451a902c107240718dc3e950d181fe124a59cd02d09961484414882b105a20d406585b31f0a1dd49019385168e041c28591c70dba0cf415f80b91d9a2ce458e807320a6048c18892d496730fdc2298e7b240a030c59c90df0d3243429c4c193040d4e1e1fb845320c1480e265852110521ffc065902d24061b7419e93851662041c3e9862f0e9d4e1626593838a424dbe8358828a4bf02ac8ce5203905a1fd441480cb24062d1c55e908923f60acc59c828b1639480e09988d525e22baa8e3d2dd0f4e2af2816c4cb00020c8c2908a8b9052261e06588f48c0f0fdc31080ab0e7a1d0421784530c0d237603980de8c1f1e4406588051052480c21c46078a0613fc9b7815a8973000419184cb2466032c41491ff0002471c3868f2f0e7a12e481d8a8a8973181c30791c709721d1c6ac88dd205a00841ba925f130d3e6e3a4874b0c5e0c8c704816309d213cc28f89c708750f9e2ab83e71f35493e36e833d0e9d470e321840910460d748e15205870a478c0a7842c88af3dd425c8457207538263c880cb100a20a4902445788ae13fc321844f1eea493c3a7806306ba030c33b801f1c114e0607f849ea6ff0c7c7d4537d8906121c1bb80ef10332064216537b86860e9c5dc53798b5649fa9bbc70d1e5d49ee93d874aa6eb04fc91d4f7181de3dc29b9c02b26e3159472a4fb98aca060a732cf151f72399439c536f8862122e024848aa6db066c0344ff78dba3fda9b5c833069d4da64748ff509d2) (ReplayFast.packedGroup 6 0x39ec9c3845309be02bc323919d070e1d2c1919240870f13ec7ab80c3003e437c1c38f6e88af1334290936f0a3205ac25d860f08ae133430886a506460cf4343851f105220d406587751566480c8e34687820e13a42858161168e2c8437987908b8f14640b584bb14e2115c3688611105220d40658775203e1a1c3e9812d224a3f8425585c70dfd1a9628c816b0976183c22b86d10c221d2c3a785030e2a1c5c32389870a16141c4a4894b167a1a947b784d9109912ee25d851902d6041c000832301723d1c0b25107827e4a8279bc4c12369206e2608f368be7130c92d45958be61652275c4eb10353d9e1598f66824f134409348d389a2234a7f8c4cf1fe1177e2ed85dea15b042c856428b85660a2a869c4c522ad432e26191069ff31b7489e4bc7898e3fe25c9c51124dd261e72b88350eea184434382cb0fa6155c537914a8fa7250490189288d0f250c901892a88af1b447ba84570c8640ec256837307621d3c38a80c306b6007c78886fe8c1f12ec368851902d6432c30784df0d0e0d6c8a1468789be1b443a7874b0e2e19242dc82c70dfd183e34380cb10521e443b890cb099a183c28f850b178e480c5c9460f819620a405d860f1c12147c285863717411a1e86584bb0a3205ac30887d309be4b743688687166a142c72b882921a60c8c4c350d3927224d436884cd0a321d3c3a584ff0a061c54530831521a6353c2f580ef0dfe0ab494647d389761b4428c87d302d5432e266851902d612ec44490cb019620a428f850b09224e3a865c51902d612ec44486d10fa7184496e87d291131b440eb47d3899a1a1c59a8b170a1601cc28e80b923b20c545304687820e02ec0af816509d20c8c72b874f105218bc8d544bb926e133428c816b0c2232d45a4850b229e1a1c86584ba8d0f251c4a291c301722d1472d8835105e08e43ba8859111112ee4a38945099a041c28c8b330176057c0b2851f025a0c8c41487ff22461f4c1ce862f0e9a1d3c27d84ff095e12ec36d868722c611848698a68a29f041c28c816b0c2232d458f93890a3a20a4416883501963e143ba938b01de02e48a7831514d14e3e0658829271e183c7308bc0a71f39845cc460f8176183a9c6d1351eb94e2e9c48107099a048a9c4c073163d4b9e15683509113037404c888897ff02ec973852109d2139424b816322322ffa9c1c0911d714dee24d843aa6a713a472b443b81764d4c21d534d865e08d405c8230a66b142c965533381764b9c72b832310521d4406587ff0fc318bc3f04f9b8e960c8c05d8f9b0936125c88d84f3012542de11d90b6a6134ccc41a460f873e183a980c61908614b9e9738e56861704fc1858d4ea5cf42a441452e581823e6a798c30d1e614b5e2e686fea5ab0b0c37e52cd8da61bfa965c7a71e7b3cf472b52c78176032465e529d9f0e048a93ec37506e210c292fc7190bb210bc216857507cd2bae0608aea974f03045d3520f9ec247c28cac4cd055e4652902c77d1f0a032c41692049cbb030431b8e0902c9184628c816b06060cec09f871905de397409f83030e320cec177923b0bb249ec980874d0c2212d484191d505d609049c4520b8a16141c5e952059cae13a480f407180e203cc09151d9820e20d43ba882d1f0a20a406592d50251467600d802106e6030c22650a98ffe032c05d816502c612948545199820e05928c0c4cd23e145fe79c8520a26f44dc963840c8c63032c3f78630989b033c62651778576074a8adc3351561444e38c813f05de3a9c2ce84b520e13cee2848f3a995b0cbc11a80b91959404e183901295ab1a3c56a50e385620cb41a850d38156187c2178431070e11b2853c099212b08d405c80dc8bb311e42ec5087820e0ad482c44578c86115a058c0b104ed181e19086068cab03bc7cc46158b561952215c61508c210aa842c75d02b5420e09f815301564212816c17d25ad3f4e1fb844e9f3304fc853491d86361afc48e4f71820e491a7a9c18904ed3cde28384829e2711f423d825a9dc720d43ba931c9d5b120457b4e078476295265ac51906da05aa5d3c32f02c912e62e783dc88af0fdc65a43a7a6de47c21b6c51906860db432583a70622115c386876526ee12e4498892f1cdd12e60008323099604cc70384b888af0c4475681070a320d0c1b6864b074e132c5d3845704860b149748ab5165a47ec15991f125962c54966882c88af0db408384cb08ae47c441480cb22ee3b8a22bc36d0a320d0c32583a71d5a0c4422b80c9174e3b8c19d835b158202e41598cb89dc70c448c04ba782663b8c44684cb15ce47ec5d34ee38266041c2658457058a45fc19192331c0e3ddc3c78aef0f5e0acc7b84ba7826626644cb8ae717120ccc8e18e07174d3ab6984836c9a9701cc8434b399c2a1c947214ad586ee410a48ec6211e6e353a48dc62f0cb11d76280814708611b8e07790bc8d2f08e405c8cae86db132c37191f1105a1fd41b683430a323ab434b84e30eba0e9c7e68ae28ebb132c1b6871906761b8c8f8882d0fea1a5c59c8ead027e0c0c1779193247609643ae847722b614148ea86c106ea17cc8cc475d86da0c0c19d91931f9a132c34b86e323e220b43fa87931f321c6459c84e31d5a041c4158f270fde142c3b283430dc2146448e875d15aa2b7c2ff934d2086482c48d872904d213d498a920f1a9524761a1891c9673)))) (q (q (ReplayFast.packedGroup 6 0x1b4495082a30e95441605c9152a1f304cc47450cb88b6418284ac50d21953dc67c391ac89530e7c2544de78bc6198c3134a7b884a379a39bc56f14f505ce0b9808100a21d4a0a6c737220a106c0a64f67903a18e2770c81f0b5900d601a8ee0829b053428240e381c648d277bc045072e3b0c769466d8cda3bda373cd431a761b9c68f4711876a01e2044c6290c4e1c4404446a181c61a823f3c10709a60ad43f34eeb80e60ad42d583510f961e4c7c28e6d89363eaa580c10b1ecd2bfe26f86d50586450a57cc7db03092bce03080c695d7224405c876b0ede032c3c9849b02c92b8e09982f51ed92b66158827a8f5b1c3c36c473988ee21f43588d9b0e7201243d69120959b1b4487d4abd89b21ae41638ffa94ab0ad4887924693cf1c94208411ba1f203bc09081230dce046a48bc9171d6642523bcc1890ef1245e197901e849b279c1268acd122e1b445658afe923301cc070491793ce2954580891715e61c349bf4917922e2be448c8aff14aa412c5804919849a2b3452a8b01196a24647dd933f157924661268acd1cc220b47c280ef1ee1245e52a8b0115c61acc57f86ab0d7a419c18f824d159a245c48c89e7020e1c347d6873d06461d242f1912506823ca45758f1502ca39b43c7806b00e63e1456c8f7109b639d407791b5260e40fa571ca5520922c0252ac24d159a29541568a8113cd29561268acd13ce041c52a80b925ee0cbc0b282b50f1a1e3c3c88aff0b663e143b8849115e6131c368824d159a08d45718abd056a2bfc2488af30a1e3bac077811d1f32026406b4eeb8246121c039868f1dd62b62200c5ed080140ce7c2903295c70934566832713ce04cc571824d159a0bd43848f59020e4b043c68f6d055a1ef41198e0705ba0b6c18d818903aa091c91381fe95c72b8c57f93a91d222be29d4cae315fe1244579850f049a2b3417a84c10a3e20d43e88327049a4c5c5664ae3849a2b3456589e6850704cc7bb424d85064ea457c89e7049a0c8c19d8abd2466032c4148e5915c60e1c5fe8a54a753279c126832306762af491987910ee21e3c7c280b9020e3ccc0b48aff208e134c56c807302460364077809906220572126c9e7049a2be40b48723157a0d9619a8d2e849b0d941268ae300022c044f384cd070e47c441480cb047a4b7455e8303027e444c0ac4365a5c22be44f3824d15c60e1c1b252e182d20d961888364849b279c1268001160214444f383430a3203d457f8f1725c1213626f86fe8a6b15bc37b4283862a2952126caf91e66092457f4199a69610c2003c55f1099001600380050506093429a8198a74f331c9d2cc21077e330a9d1ccb504914e862b58622a6f7386c6cc821f1af94d9617a937aa00b1acc6984475864627448339005138611d44e2832700123f6404150058646224c4479365064a40144e25365a0ce0c8c0049364a73f0cb41948abea5e704fc979539d91f62b2c449539b96be28249ccc24916f936e611a8082831700840c58f6e98c7318c0678c2a9b6f0cbc195832713b136d66da8db90c9a36da760cec101394e5e451889f1d094e569948504811f023c06253938b5636fa753c13f05ca3a9a9c8c073255d4c4e9898e4c916f44c41bf4779847a487c0e5805b0ef105060128141116d432e1bc90ca81270e7c05d8092a70f19949c3538f8aca387a907d20f11094e2e104828c8f9f1f3c1a7538985ea0c9c1a650059dde1c4c39e85731f5a401473b53879e221c5453851ed8a1613343e791eca6f708dc193834e9ebf13747af536f8cba21747b085208b231cec37c86fb0b2240629a9c10b056604927f3c4dd1fcd426e430909a81531adc2b586f88147028c0548024a5431b443a7509da13a124c7b4842909ae29ea67cccfb1a420b3c16c8cf899f70b3c1698cfaa51b176c0ed526f88a211a292dcd0f193e034463452598c9e1cc2920c6810d1209f233ec67d049948562b380331ca947b6157827aa35b0abc8d64fab89a23eaa8ecc0fb014a056a8e3d1ab0d7611ba8e1cc4b077e383a8dac3ab07c546ae26f84dd08dd458e1fe8450a2af19443298e4ea29f102c826514b9e4e46f289ece592267485406e50f19b8a194471f50df8122079a7e7c71921e1126e24d84a50789046e26884a502360f127abc4cb0a411bb626982b50dd93cbe19e86dd09b244ca73dc64314e5113e225844f0762030a704c713061a1cf25ffc33f1f652ef61958f4896471b743a84ab39f9a1b740f385f10e91171e343882926a6171a34bd0a90c1e20a434b49878e321d22013c0270ab6102c426c3bf06fd1f861708e708fa70b2c92c427b864a3f3a058c0b104f5058e099832902c51cfe31083210e7d1bce31083210e791a961a0907a8b7317142dc8f6e8d2f05940b1849b23d91a1e3ff80cb1645183e3c88e09100a125c21e45c79cae1484272937a897702ec06587ff21520c8c3f0874e88af42a44148bfe870f1464083816b09761b441c3870d20f60c6439d8f2f14e21cf4191835b06ba1ac431785e31f36115c32385c707ee39ec229919d0d5e006400f80c28b8f1334813810709761b4428c816b070e0c643868f2f14e241ec191835b06ba1cec358873d0bc618bc7cd84570d46133480f923309d2171c28f44578a320324324858f0dfe137c2369175019620a4730869717790e1e25d86d1020e133430783f708ae) (q (ReplayFast.packedGroup 6 0x1bac05880130042006c05d80c51e423ccc73a80791e093c8679989569e0b253c77dc073184d3a5e26e89a38da246d24cfce9726ad266e2329184911b12444d447ab89ba3e52375c7ab25861b443d5888d016225dc45c84dd0da2124415e88b1250e1bfc287868f0b424acc44387d126ca22f479a8f95114e1bac4554977899a256e8f88939906a1f44457c32705ea4c5a446c0130046008400d81151f0e223494c91ed1171223617a832902663c147bb82af12291eae368802300361eac08a91b51f0e13644468325209623144dc89ad0d3b04cc34e488da096247a3d5d04b118a041c792879101961dc44148491135a39844dc82ff15fe26fc9018984816322344bb899f09ba1b443d589391f0e040c058895b06e222bc8da8f2520961e344d18f27255a0af44cd8ffb0d1e4aca4cec0ab24f92236446899f12ef02c44ad8acb115d22364ce888d1272243e38c813f0bb1223679088ae8f573f348da45a588c6462a093d1870d3221ac79392b2816302c409387651345049e093899d1e62267c77d80b1252602c409f8127133a3cc44cf8efb06061694798899f1336049c852899c824f02c40b48722816322bc3d5888d1346243c49c8333026602c47bb899c816322344d18f31133e0dc4956899b0d32154c0b487ab121e043c28b83110d96008c12d9047056625dc09380ef058a02c2446cf31133e1eac4878939111a2674159810b000222bc191923302d21e3c8238f851f5625da446c3130f56243c49c80010e1a22bc1918fa902661a744cd47ab8f56267449c88af026641e444689a28f570cf43d54f8789ba4aa2798cf311e2e24e2798c8af1e662674790c4911e86266a77dc36d115d3af627d84bc9cdf175c2b286031d7a430a732c1072765306630992fc806b15741df80349827137437b4aaf81a232f2556c4db16012aa60688c1888730e7c1bc83eb26ae403421c4aa382160acc8f48f87240d2a6e0bb817d1aa205dc6ab82d32419292e0e4918303a523de1578bbc8eb7042c3ad44a9a052196223ac4a902d211d447b8a4b00a12a26358873a9497020c5448a4b14b2020a548c2af25ed292e28c88cd119209347bd8a4b00e62a447f38a56952309249578a4d1e62291a544c0830a322a241248a91149a1f9c73a8a4a952346ec0414a8994b2412c52b4a7f86a229ae7f58faa94b30abc540475b80e613441579033025111d625488f700a2270c23a8169010601cc08584d1055e04a47c287cb0eb6274c11d91e706a241144ea475b9126223c88f447589524ebc4e4847513aa433422c8169139a192c041823b019209148344475895223dc028816913860acc26986cb275e1464041823b0e1a0c7c23a901d1eb912a602888f709de0ed474884d100e629644ea89c3021619fc88686cb0eb64ec48d08bef17d612a44e64a598a5212bc2958f791f8e02e464f48fb8e1a399247bc0510e1a4c8c83c80831f9a23dc47d902f14b2198c7904a598192275c4e6823520d1275e05c8235196123ee041824511f62b2c4e948fb846e23ec4eb84db0a4a3f1c22c91051961275e4e4908714b923ee38686e1076a16ac7328dc691ef41e43868fcd01064c8c3178f5f11f623dc4ea8a6925ba1e4442c8e6f063e2aac39e88ff846e43b2438c0730b563e8c43888731d2e1e1473648fd986a2a623d6caab04922a421b2c6ab0f590bfe36a82c3107d014617f8aa900a229644eb88fd010605a419e8efb06ca29aa47ec2ff15522a245658aae8f5705a41888fd885ff275c17f805114b23f342488a6b1e862a8a17fc2ff099a014452c88fd14d61eac41a852091fb2abc17f8083064e1ba615a84cd046a45fc1a842ff8dd229ac17f8f17155d1ba649b89d680a3275c08588ff11fa1ba455484cd14fe2abc54d920509222a8c730869d105204cc0978131019629ac0b28f1701060abc8ca91ad02520bec0798050953729fc55789d706660cb45358f17010529fe3748aa9099a275c17f934714d51ba64eb810b15122abc15982ff14d62354199878f0dd23e147d5475780d61aea17fca9b13ae0bfc53f875685ff2a6c04182ff13ae2aa465a92931546398441480cb1fee1e9c52c4a9b9596275a3abcacb0e46020a028c0510ead2a2626e89d7020e3f245568f7b219a2a2422e84d100e6304c54d4fc993ae041c799808301720cbc0b287910ee244b4374483f89ba4b5a374c1070dd21f1c414883f1cb62aa241fca8909de29fc41f82af056a48d45574a7f82d2020a41fc35104763dec55647ab8f561f443ca8083046a1b7419f908b0c5e275c05c832f269a05941a88195020643aa3f8c7f1237913be82384ef1d222a1a277d04709de2a1464a8a7d0a3220fa277d0471392041c277808304763a4454382b51f9120fe12489c88fbf1a6c349883e89df13bc26d8f2c89df272428c8f33150e092453e852b08aa4cc453f44ed89da1f7c2779140a46b296457f8a889f2313447c84c3581760e7c0838c351f55059e08380b9246a059a9d9c4d100e641529d8c9d313aa16ac4e453af93a63dec4e453ad82f205dc0e546eb89860de41cf86eaa75701cc84a53a987b611ba890c50f22414dfe36985b50dfd48d6759912ca44f48bc25290d6800f00b40034ff9867a4be431f8ff8a36b006c01181152551454e039839f017a037c800843ca2871b4426f85b90dfd448626184868547) (ReplayFast.packedGroup 6 0x2612088c02902d2153c2a48529095e1bc2047c1110052224c16680130aa6008c010801b04820c54863808e822322f405a8029022205a405880130042006c82388a71b3a16ac062807900e602f461141118052044418a8892822322e445e84cb005205c483c82bf118a1c24285851f10563c9c449823d03120b04394868f0d32044413f42c18bee17fc10380ab115505c601482cd0026154c01180210036023e12d929905660b14047411181fe22c2047c2cd0a9e00846f88dd103ce3332014c2c100523f9c088808f01620fc421581710176058c3ca8133065214541b8837309b6132436e84d3255e041c958806b01de0f7c942845f13522644238850d07d640ac27b442b822210ac1f880291fce02d436e854f0a9239d435086f18c923de2350c8ab117a153c2a9854109722314361862324d622c2215c2c111710fc616080291fce044404780b107e20dc41b980bb02c61e3c06587f50f8e10ac12689b10d960ac456c84db137e1c3426992af1eba01ac347900f07c510ae05d816301961f1c0998329247e092411d82f5188e438c04c8fea87e3004c011802100364a6401488bd011e04447f382c1064a0ac47a487cb0fea3e141b883731172136c7ed8e0d0cfd0b5e11d82d585620d42160cfe70996023c290882901960ad47ac8029117a3f9c265808f0a4220d43e883271e9100a60478fe700524cfc014808f1fce02d408884cb0a4220ac79382d511561424160905d11250b56153939c8583231499d82c1116100a60888263005205c60478fe7056a02c4010801b117205ac06280bb0576325a014cfe70222023c0148263122a0ad4269837106ea05c44dc842b1fb105c6365837115b21f2c3fa9039230e1a3c7fb89a680533f9c088808f0162004c01180210036132c01485211052032c7ac92988053192c1da832505621b2c265851506d21484414882d106a1ed43fa8f850fa240e43788ad9069a1574085867f235a05c414682890052161c16b82d50d421f7c238850707e21f127fbc4d71ec538360358e0c9fd70dc41ba891f121a473c4664fe7816a023c7f589b502220b044d58e611fce20a27f5c08f016a04447bd89bd016239d44ca88c1065204cc083922e9fcf032c7ac88c09fb322e4124898e892703fc1b886bf09253ef615a91a490270ad49c447f18e1214541f587f086af0abc7d5411186ae023c05a8111130225f445384c98476421a088c357003602d40588021018a004c00d80791b3a132403981108993230445e80730b5631521abc08f016a02c4010801b06ae132406288131e0b1c7c82e84749027154c2a084b90d86498c009801b00f20dc440988c103ae01cc08380bb08c64e9482a48138026006c03c82b510263e7445880730d323162409cc351189075e1cf899503ae23022d2c073189513261ab808f016a260428c88a7049225cc2d28f9d13090d5e04780b501620d5c4c0897b114e132c8aa435786ae204c05884c923fe20a474ac7ff1a4302f481b48138162008400d881308ce22ac06280bb199d204e1ab82a70162132490b889286af0d5c375c98f054e23aa1abc0b5136a092445c42c189ae49d20a6c69912b9023e05a80b1029a25ac16083570e1a0dd423c85050a3225ac05a896d0162004c2a485410036204c9cb808f0dd602ec4ab8cd11cea174a409c37508f2141428c85ab129e39d44ab86eb8026006c124939686af14644b6837106e60d5c2d085ab129e136c1ee845f12ae0924451435792da25c425c895d0d32143c384835712da25c44ae86990a1e1c242a082f30106062437587290bee17fc4ce89568dd71a64442888110261fd4702849901de0ab493b435789a61cb41ab887b0946032c3ff9123114512e626a927486af1cb47939020858305344b580b10c6e02c44b285c711450a9e1b8837501564c02131c37106e60a9a0a6c14d04c62592153c4db08ca12e2131c01300363dec4a7807900e6098c4ab846318a5098e0588f7b129e0e7c45181d78266041c95a414d83ae004c23c850b0a1225c44ab905d26ee462c928814d1d2902d63758d211fb202d44b8850b03af209c45140b5859a3c140eb82c10da2004c00d80790a9e154c01180210a92079c05a825b0342492c23686490e9e37941ab8d36816b0b2c368833d249e0a9c7de80b504c644ba160c6d11fce0b0425886ff0a9e15242e686488583006c01182c10229075e36884df2552075c7f3c0230036493c08a41d78da2075c7de48c789be231a7eccf050dd6259405886d10026152400d88b902663f64317924f0e9e46d419184df034201e44bd8167249626c27ecc8b9020e04cc05d815f0f2220147ec90af15fe25ea7ecc8b9020e04cc48a91b506663f62690c6d11e0a1bac058907b14e60c8c3178d2112ca41e448a88b9236a042c0998fd989be024c4bd4d218dd602c46908a730c5e396441487ff017a472a690c0b114e618bc38686d11a423e6c4514d2181621c3453986d120f23ef48da84bf1a424b944554d2186324dda4d7c4c1135d344e039898499f7348467d8d129f9312444d34fa982664bc27d1cfbd14e53cc61b880130046008400d88b11b364a5a782c6eb1e0a3ccc4514f058dd602c47828f311e660dc46cd895d0a1a041c1f581331e4210ec381862f14e13cc679989710a2a04cc1f590e70e120dc494f92ad12b93c8608393269e0b))) (q (ReplayFast.packedGroup 6 0x3b4220835d096a40543a184149f33130c7e04e9f9f6a4602224c29705323af2076c35d02d60b94064835d205e091429281890956214422487451d3e14141298eb9027e03b40e742e581920b948178f989efb4c8c1a042e586ba091418d835d0372091406482e5029e3f9c7be83411fd6081480684ff264540362b58341028a05ac428900d09f64c8a806d21320193fae0488ab29efb3f9c1728145029e0d740dc824501921c64807820505e209a47f583f707fa3df49d04feb8e3205147f5500f8122030c1ae80c905ca05147f3900f09f205ac031c05f00c62144810500f8e323fae28284b5130d3f9e172814506ba032422487450a0a12ac7f5816a85cb0d7417284ab09f605ac7f3900f06813f9e1ae82e5095605ac25a8feb130d3e661ae816a85cb0d740b5835d038609140d692b701924074061805f204612bc29184dd09b60b941a082a910a21f84224858f1fce3aba172d02309aa137429192b7203a0d740dc81c3048a032409f8f9905ca07ec27f873d1491408e95b901d0186017c031835d019212f480a813f2043201c2208524a03b005400f8021010e3b12807cfeb26454036282870d1da13fde7be8701207d3fae7e385249fcf051c1724181805606027d1c5d720993e26205836c85cb113c3a2850485c70b9417145358726432429a4f7fa24a29ca7aac0210036030c32184509df71a648a44edd88aa1b9a751c18926193a5e010801b018538d611a823912d52bce043844715e5383633491cc9a9713446a548c58472231245bc50f116d0db601b836c9ba3134c9a94d9d8122094a66cc4d119b1333687492ce935f14244d746eb80421baa1c1c5690705304e3688c128dcf0dd43734097812e3b72661d0230051311e286913689d70dbc27547af82161eba611c23d25f5307e26890f4938f17bc8fe42e7860a0b9a4cdc4d32561249e2668f88923b002c94748c5817a4af245bc4c51efd01c626380708fbf13349b44761817a1d82378c14323a91bae00f915e8dcf4674014469781fe2472215c4cd1fe90e0e01b8382876704cc28582f526d500ce2b0803323ad0db62b488b684c70ed41d94111946628fc34c8a3c818b28345028699141502d608889b881630624524408f9c7e390c3268e448053243c0148263018a02d404780b1127e249c1248931056a39d461a892a84c7023c05a8cb50855031605a808f00520db434b8263016a00a405880210036031449580bb0026006c03c8efa86db0db449f46a19ca238e42408ce48d2f1a5c014808f127e02d41b6c36d085702d40588021003610aa34bc0291286023c3708f2d02d2136c4958d9d237d1636942827324cd0afe365810b102d05c60b88978816b00a4487889a811f0afc014889b016a023c2c6899b114e1eac45583710026006c03c807318a20de44af88b0857f243c15f808f016a00a47998926857f02d4047802901620afc34b86a105fe250a350c6d5017608ec25d876b01be01cc57f892a8d2f3f3415f458d811e153c2a486d10c92261a15fc08f1d2e02d605a8029121e24fa066c4cd11ee3ce48ff40b5819a023c01480b1057e02f405a862f0b1a171c44d458d8c5e02c436890fb06461a5c45588c52396271c8c040b5816a13dc44d40b5816a13de3688986816b1b4425d882901690fc60688dc4857f0fc400d8021018a146401480b106e20dcc2c6846709be172c1f1806b017a0afc27b4617906a1dd406c42bf86e2366c92a893b1cc220a441a86870eea18bc06f8233057e23422c6c3711b36461427b80bb19864954498893b06f224aa27bd25511350fc67d1851908d6006c01080c5016200a42a785410c460fc43688719017a332427b88bd1322142499944f789ee115c2e383231c6913de45585ff11890fc62a0854f0c4624c44a5889b128602ec2ff8cc886ab137c1f142a7846a075e1958f54819b243c01480b1019a250c44d86370b8d033601482a711a102d61b891811cc2252c6cd893a811f00a44878946805302d404788c1016a023c01489bd0162153c0108549003619240664029811e02d4014835507e20c640eb89b526ee23e44ca43f1811e02d44604355811e02d41aa89b5138245cc4604355805205a404780b50162004c010801b03ae0d548188981118201e406280730176307a1aac0b5011e00a425c89ab02d227042a78541132a188c4de85ff06e2411c88a898083af00a40b4808f016a02c47bd8c9503ae2602088c699134d0336066931a811f00a4088808f02d214a4257852b192a004c01083f11d4609043348355015a1d24281815887e305a429484af0a561d3c33492e0811f13dc047811104921baa15fc6170ce50446088808f005202c415f808f0162008400d83f1196a10ae06280bb193d0fc608883f1011e02d44dc80b10aa600842a485410036031405d8cd1199e174c1eb92750d8616344d343f18222023c09980290162153c010854100360fc421584f70492041c4c780bb018a057c3c887710d42189411e823919611a8693e8cd30132194c06e44f78162023c7ab882901963ea2215c133136226fc7bb850b0666395c12688290dba12ea1f8c111011e00a405882bf857e3ea43c7916d20f21fd434784e312290afe0998f571052032c8318000822300a405a8111057d0b064d48699137d0afe25c85530a821b0c0b490471b3a0b1437341718d32) (q (ReplayFast.packedGroup 6 0x491651f91bd144148fe099932490cb16544325239947617fc5105231a462014291ac16b1a5948c655285ff151d48ae9158a00a1e701cc26887931f0a43ca913cb0b16221a6458950f79be243dc705521b84722f5277cc871094e3be2879d0f31f2145560c4823f0399408e70d90231979397612891548e1717dc72e41d98e16076416e42b185622a321e5c3cb0ba5485e1a08e0a9bb7376c0e7520d8656481636582b11d3508c631b8230a3fb44242e08648a3d347a43c851f5962a4aac50743b386520eca8ecd255223d318e2808c62a15f0c6c8ec47318ab61cc20c3c02b030d3c2620590ae8d1b1c6c34646eb802a1baa53dc04514f53bae31f863b0c8600a42ab411b899e046a3bcc2c50ef1022604f808898470b146114c6389f23c2215fc4d3057d316e11d8eea9553316c63180d3155147a64029036a3af034461351d5817a287236bc6d71fad474605c91cf817a28ba136c26d04de23b24c4c37306ea26228dfcfe1213d3db61948f6ca34b17fc3f78f27081a4c8439550458226066c1544305860a081c101819303ba077c82251a1846a467619392a4a317190c53851858daa4b528c1c47726aa3b428bfc44d00511efe30687be8873130c21c4e41857639027f9cff304f145ae0ef8200a2ab0c148aa515f858644ba7f4c68f1b290c7618e8fe8a2b716844695155831249147f9cff304ed452622a8fa4a28306740e547b38e960c8c3d9513b8c5e47d288bc61f2435438e70583471be1435e22a904e9fc73f8c6874f559ef2182c7b245bf86ea3d522dac2bd0df216d42df8f111ede1b6283fc019002201e473e454d8a8e1532819cf6f14e10ce60358a4a846302f411880df0cb606540358338a04b02f488b454d8a9a19223d9c0c1244d15761649286832f08dc2ff903281c708d426982b50656042c365875b06a2438c74d87c70f961ed43fa8f85051a40948d681970aba1ecc0714ee189563f823d9cee10f6509ae1588bbc83a307340e8826b24613d4e1828f528beb0ff42fa48d78946235a751c5cd1d45409e69f81fb18d13d867b08e588a97152c2a886489e7f1b44783cd8b2485397610a822b0cb12ebe05d839f21ad2eb62c786fe97573cfc93d4ba99b660d747054ba780120d8a546c4cb15192e965d38e5696b713fc2164b2584824992571c31715bf18848d44a1fa04e1e9a4c5cf072071262622880288783155c30f83c08c1f03bc7c84313884a081a049c0931752287c5718b5b06262c9478b8bad196a287c5718b5b06262c948838a1f06262c947e6833715bd0c4e50f809317520c4c8b98bae86270c4c1798a1f02662b8c5ad907915be0004191907f0f1e3e143078bad1ba203bc16287ae8c1f024c5d484cd143e04cc5718b5b20f22b7c000832320fe043c4c589890c1d0c4e50f813315c62d6c83c8adf00020c8c83f810f01262ea44c58989099a0c4c5d6860f8c1e29cc5d58e5d174a191c32286af22d90c4e50f8ae316b641e456f82b3062644de1628df0951b148479c8f488127287c546809316b6429e0b48f4d862a2ff25d3c23b26112b8e5718baf1596412c5d64b83a14e3772571c09317522b8c5d5832f046e0ecc5928a5926bd183e5398e7b0c5e2e94060860e95c7024c5d484cd1706032c41491f115c62eba5c1cacb175a041c7ac8b2509ee190c5d38ba495c7024c5d48acb175a041c5398e7b0c5e2e94060860f174d024e4c5898901262eac5658bad09ba1b4486693871e9a2e0a049ca5915be3f34592832901262ebc0838fcd164a08ec5714b83a05e2e9461a8b8308ca4332049c1071faa1c347e6832326462c943178133226e2eac8178f7b174a024c5c15137846e421c7af8bac95f3025c171430f861e495a1c1caf9070544ce0b48c9488970dcc1ba844b00513e662868f98a22b35b41118d4888230de42085035826640d446a51098a764422886c33b060208f49815107867634ba882c13f05dd2136368884ca20344ec72d50f5a266396a688c62f02d933ee13b929b02ae005c8834cf98a06474267accfb19f234441688cf4a1db097c0ae50eb8d964092873c4ff0e8a1142346c2590d19185e30b8e60a1c708d47f6c32b1fd908b67c287af03cb03bc6e841e3a73e27a419289fa8287079411681e3028614126dbcdb721c60cc419b89eca1c7456c4ed50d5856a0abc52b50199e5240647ae42cb859629bc37c50c9a65a04a2863c4d10f263e1488083c2a177015c22390688e63193439850af8ac600c41bf50698122031a831c7671d76061a82ac4d9073141160bd87e12471376614b84bc9a2333e468842d99c160b646ec4f3f8e2a1c5c79f91de85b30b646cc4f5586e63d54014503f82664d3a740ce810e512f4e26584c117a540ce95c872ea0571b4426e92870ada1bfa814c32713f5408e7d78d7ca0430cbc19389fc9a3717fc68d8b92a03b08ec4e9490989f624227cbc47b08f23e5a807c6611ba9210e23d847922d514be3ec8849108614bc2d6500d8ac2161c2d64feb8cca47323a1c58f0e853f9e27e815a9f830c7c028474388f611e42b590d488bb198c224c5e30c9111162b690ba882b13f4134815a85cb12d427d874a831712ac28240ed88ee1412031c0c901da11147e382e5256e0d7420a8749130e13ec281834102d6117422c85232042018c12284490542030c03c86df039e007c0c544158192) (ReplayFast.packedGroup 6 0x43ec21f84af0a49067e6968063197a49ec602813f0e3214141fe8343048a0d6c00d8019001606244af8d57072a383c0c2879d0fb218ec6be81ad00b6067c70b8c4b000e06a47a58c128353016c0d68e17238606a44ee824915b518ee114863a835306a41578df08c77386c21f8e1486b704fc60287190a0a0ffc1704305a19a1b4486042e1827e17649ba90af004a095c07b82f103d63b12165c3b508cd0a5611a8db2842f033c63f421589ee18fc31d87191e964a0c60c8304841f04a414a87f11b66083c10a80b9197a032432184f7046a0b2a10ac235140d083e7e687f1041e0cec7058f17066e10ea107d1891b660b847058215041e085c81142e19b661cbc6cc89e513a20c8c1708d2d06b643dc1598a3d1d4606247a985cd26fe03ec26f8f508fe3090c91a472d8c8613da348c4471d190d4e0318d2c852b04a434882951b6608d411c8b76852b1a441a98d2d00c60a5465e43539c160d4c1978acd05950d4e503832b1f9a279214ac0b90d220d4c51d8a07052a38647049239147d1a463488db30fe23c5c41e4691847a0d4e60290d90d210a5647f81ed06a504a609482950e5a48d47bd902f019232f430d80b905fe032465e91cf056a37c405e8a11046a01cc6d981c11895186e05c80bd14050d3608582af14d60d3221dcae104922bea165cb5d04922de214ac2951e6604a4165829486a708946cc42cb9a5a222416584671c290b2e2df86d11cf6190c81d92a109fe1c5438b835b06ba173483f82cb21c2186c256857308a218ac95b8c22852b492c094829506a641745538249151d0d4e82e89d0852b04a414a887b087634b41a98bd915f61c2419990350e5e2ea221dd24f0c86032421d435384920d4a14aca3d052a493c3218a2b0192250214ac9e5056644da094c12920960a524a0c0bd197923fe19188fe86b304cc7b6429582520d6491a8295128234b47838b291e162d12594d2ab27462ca2783c70d0e7a1cb47ea9323064618bc47f494182520d6491a82951a5a25bc39689411fa925be9cc8b5e928302e411c8db300c632f214ac9411a5a1c3439e8c050e5a16947ea93231b3218bc4b78a41046a0ad46d98df100c60a545d8ccbd15ff08746be496f86461c3439e88ffa4d21f3442c88fe92831c3439e85f7141228044a08d150ec2280a4a0ca09141623ec90889fe90f72c9c1248b40907b20f4124921a907b08e45d847f1847228ea1acd24b06b11cbe104820b041a408a2d2c5e90b2a025604a81e686b304a41ac904b22da1a3c000832320f216945938bb321462b822d2c249136a16945534359a2da46a42b9868f20f21c340008c05117222d44f289d11eaa271c6cc8359209628f21acc10b06460acc27186cb1be221a41ac87b5271636ca396cdb7242d1696386873d0c1615cc1248bd5168226cc57d81331eaa043c9178bc30c8e3ca2094cd2d0b4a04a40b48a3f13ee28ec51092452472220c70c8859047236cc5d490b905be088c6cc45a58252169469646918c5248c470c45a582d216945da82490d222f622d2c3430b4a2ec407a8bd50d231b4446384f08b4b169459382490bfe2d043488e188b4b16948de906b10f51a4636892431b1646ac70a45a589e241bc5d985a506a70d4c57045a5867a0cd470544f188de38521a9c333056643da0f1c699258904a6696923502521cb40f18a43144627e4193835314820ad41a687c91e4e3dac99e868f251628d21a9c51106a6093411a92a50d1e0b0c9434353855e09ec08587c90f963c9c7c28f6b1f561a3c50b85d11825078e91a87f109e240842ff8e1912de078c2ff8e19047636cc9878d5702de08ec28885ff056a0d4c3e487cd0fde3c9c42c91690e561cbc32e836b0ad2061434887070b4620f20f1c32313f6078c11d8b9325f2220c3178859217113c63f892351c1613c411d8db31c2a018c2918cbd0b4a291462d8a1b1a2a48f22d2c23b1b66382c1a086d105862bfc37f8a1b038a1692278c5ff0a2238644b792690f923c9c5c9872b0e5e27ec34c84f1234a27d23f8c9f1064e08ec6d992351c16018c65e87f1144a316c8fa8d1523a91fc6705823b1b660d0491a84dd0da20b0c57f86ff24a20714625472d8fe2092439689411e162d1a4a0c32f2586250c4a08b450da2137478382ad1ff640ac37f86a70b7617445378f6f24f619145384f07820e0d343e387cb21523e145988fab1a2a2c723f8c72d16524b0c5dc472d865e382c11d8db300c610ee05c8cbc825348d46018c07025228249318a01141a27b470c85110e1246f470a887b0a4610ec09681470fe21f1463f8a03080e116470789ff0aea0e5c039803f189510ee50492631c3230147678ed123064e842b98e1d18260312094d23524d6092421d8b0f16fe2df408381330e12144486684dd1e422da422c8b5309a201cc96e878d0f1e3c9c7c2872d02521a3c1568ffa887710ec9a883230bfe3864783833516213c1e26e8f06a4f711a470a4f078da2362c7c5443b88763c1c5ab8b130266059a783c5ff1c3249ec588896f8da21374783443b9c16136c68a8029251e25bc5c08b1316da1b44083813307d602ec88d843b197a16e40318e170ca236ca947c5ff1c3249ec79f8b10a4f74bd48de526b960e0cd40998b5f246a49ac0b38b4aa4d734549638b58a4cb03546255263940217fc506525180e6283a925c1691a59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x385c0fd81b10ae619e470e873b1c1e13fc9768087015a010466e92150fb600d20d8c1fb180a06c431341bf83f6301433681b19d9e051c696404b9c2a312c6d9851901a632f43ea8e1b041a467c6cc4027800604a4013804b036e355c70c85191c2a00e49858d990aca06c470b81bf076a0f4c70787a5030a386c3cf881f044506fe2378039261636640d5823f1afa02b410e82e0836319c49d4404b8006009c0258e15007243146cc81b1197a08740d28d7c8233082c65e404b9c3236cc6ab8027000604a40258e15076a15946018c0707a60f6c7078e17030a4c54329879f098239843af881f105220b42d685b10fea14cc2c185850c06205c8528119230d012e70a8db30072146423781bf009632f4107867504163662107c51908de119c6d981bf0ce618f421f804b24ae32f46d982111afa06bc09f8c051a5a053c1738504837f199470d8213036635f2013c003004e06fc0fa8043261602b46cc8087197a068c57f41bf8006009c70a8db318960a540d8cdb30086021c05681ef1b3208246be8af30799012e8cb846e804f312c70c80030252355c2b280271b664dcc3cf881f00960ed40698cbd0362385c3299225201a386c6be8af31c2906c670a80d3197a021c28c8feb1c36034c65e82131d7235f2025cc4b0252000c01385191c2a012c6d9846f08ce406c14a404b8252000c6ab8db31c32385428c87371c1e01cc98a847f08de192c3328e1b042639bc6be871f0b9a06c4696814f1491009e70c8d570aca312c28c8c051c2a4dcc01387970f3e29ec022881d103e385c9858d9900960ed41e482231c3619a4706846b197a10fc1108e0b1a5a051c87385048097176c70a851908de119c3258669086a386c2c08638804f383c1b58e150aca312c0158519030a1e5c3cf881f004e11bc1da9315037e0034052804119ba083c70b82231c36383475b8cbd00963662111c64d2445083e0e1811d1be106fe7078e150a32312c2b281850f3e207c013846f076a4c543cb836b00564c2c6cc8e61106a1dd4119809901ba012e0b980f1041d009e32586710cd2385c70d83bf2445000e01380031c1e06fc63f8c4b009618ec63f82231895085e0678cbc8097000c7078027009606fe1e98e148097386463f8c4b0c76000c7078c7f004e06fc025886d02ee312c1b881290a32301470a8217197a383470d82eb1b32087c6be806101fe3b12175c1e901220baa0dfcc4b0c76355c62583b50252146470a83d11c2e033c65e8e0d1c3619346804003804e06fc1bf872f18fe36cc1ad8e191c2a04a428c80031b32034465e87d5079b083470d400387b60f342bb803d02ee17a400181f10c56116c33090e9200a00a403a81bb20323a146f886df02b24354004435b876a0d6c2b18f090fb206a406888491c2a01fc65e863f1b311cbe1bf81b7037d0dfe0df8c7f004e0ed409485191aae15a43978e1906fe36cc70a83db1c2e3a243cf881f01a2489465e8e1b0fab19848e6437f98fe009c0df872f1c3204a428c8c051c2a19bc1bf8d990f4a386c10f81ab1af91e9670681ab17610dfe0f6837f05bd06a601881a88e5f355c2b48031076a44c4784463f87b642ec70b87311c3506fe63f8c4b037e18ee06a8db2837f06fc6258c7f025214640678cbd1c2a34b470680630346386c70582271af906fe6258c7f004e0ed40df8e190447088c70a437fa1b22082111c1290a32033c65e8e0d1dd234b470d8d9900c6088c70541bf9f12355a013cc7f004e36cc1bf81bf1c1e00fc0689129197915f670d84f1834a084c6be41bf89e206fc63f837f004e36cc70a86611c36034465e820d0af9166e0688cbd013a01fc2becd9d1b310ffe6ab8569006239520dfcc7f06fe009c70a84f107fe36cc094851908ce2abc0df901a87ff13c463f80270252355c70c840b1b66192c70a851908ce034465e84471f46386a1bfc0271b66499463f402789e20ffc01341a99d820dfa013c4f10c96009c09485191c32385433484671c36175c0db8d570afa383c01f90b12252424411f8243038206a40418df1225e43522bed14f18fd009e63f84f10b36192c09485191c2a19c43348e1b004e10d423340278bae385c2c08c4b004e383c2be8d5726e63d9c3cb40278bae16040138f670fa913c6094851909e10d6e2058e1507a6383a182ce1b217632f214ac0d31979083e66e814f1a59067e06a8c7e8253083c0948295033d0b860438cbc852b0c1414a835b205e0b8214ac295060b08fc6968305027e470460286f105d50c1611f82cd180a018c7538cbd1b320c142cdce1907ff19bc70a430581024a3410e87a51afa3aec0d681a30356385c6ab8c4b0ab6430a0cfc20f033e0c141adc1691d410c160cf8db3041e0c1468a80c9197a08d430d4305a4f6067c6d98129041e30141ad830507fe08e450443ff847225ba1adc295033f04a4107924b1f9a067a0d4c281009e044c0cd83b11afa01a40e281b71c2e3b9c6ab419f8252083c0cf81a91a2a0b86064861b197906a693d82450252083c0cf813f180a1c64696850507fe06a41ad82e083531c640d4435b80c632f4005895f072a383c05c922a833f04fc60287190a0a067c26d8d1518c6032457c8cbd1b320bc41ad8c0504ae045410e859b1af90d6e38c8c050a0a318c57c8d99002a10041128e1a833f301409f87190a0a49ec0cf81a98e9a) (ReplayFast.packedGroup 6 0x16721f8ce7505e60c7c18d830707e2086e18d8e751391054e73a815304362d4c504851516d230d42768e65055a2df42d084dd21c10c1674792b71ff9086e0a9821b219a115473a830487b730d47a78e64860b1b44179831b060e2a144e9823506fe176c598421b87b6054e7ca84af192a054c23187ab1cea0bcc18f831b060e020c817821b07e208d4039837f060a2ccc2edc0bb0976176a1f8c3f1150e3e7452e43f197464aac590421b939201cc6468c530436486466783f1038237f415a91ce8bb71dac46e45d784da3c0a2d8c2390c6e454a2d6cfef0241145690984ad1d1e1154885852b07ee39d495b81531ff913b61cf851509a6041c05d8c351cca43fc37284ec8b3f01cc629459d9cf221c42d588d70f95166e02e8e8e86b7143c1ad458588be4afa2c1d2ad00b242422c0c4a11531016602c805d1d2515f626982b5267a049c44284a722b115de159824c8ae30c4485941e383c60d4a2b2c5150fb9158e0398a188a5f2c043e58ad889e31b2c820443594d20dfc4ea43ff938a2b2c53443db860e0c6c17989d315564aac53343cd9cf2452c3e443bb8f5a274a14cc2991bb10e8e42b865c872f0ad42d580731cd90dfe083835886c30c6c028435b8a22024a1a9c50f15d10c1626982b5020e432217ccccb019e322a175cc73019e32a2173c0a920650b8623d87150e960a563a281b0844f0dcc1ba917e843700548bc421782d60572108c61d1ea9082e332820a807300e4682420f876a11ba105c58f0d21082602c885a83e3449c39e41ef8d4e3baa0f0c70f22c217aa0dfc5ef1f2506ee0a38e87034d025604b8af9012906ce375830b03cd06c617189c6834f4ca40034039807232620d1c14f1215067e8a484ad2425050e38c87171ede477c0ce8340823312b4257859f0745012e22082e321bd00e60698c2c806b0ed4234402b876a0e5a003c1470a09000e0158035000e000c0fb8663034635f460280391b3208cc10d8245175234b2001cd571c2a001c01a802b0006100c6028423084e383c63f80391b32010e09483bb030900e62f181ed10421c640a14007808600ac0cf8e150072385c001802b006a001c63f82171f8e00d2021cd57000600ac01a8e190072385c0038c7f005e100c9c7879d0ed2027403e8cbd1f8e3852003c0071aae068c0258d7c800f001c62581ab1afa010c6cc821d197a015c08c91da800f100c0c3879d0fb2001c70784251c2900e601580390372355a01cc003005600d401c8d7d009631fc2c786671c32100c017938f0f3a1da4094809d1b3201f47468cbd0233111c70a404b80863664025821d1979012e0218d991a5a018c10d8e0a808717bc04440358056000c021804b036e312c08c803518fe033c65e8ee926f5046601581a30097355c02180030806012c70b85610232366401a8c7f025704a41dd8e1e8233355c02581190086355c70b80030806467c0958c7f00f600bc831809c8233010c0158003080607ec0f68c7f1b3204a43b38ebb26f606b47448e1680873864015804b1c2e0464021819f836e312a021c1191c36000c2018731108e1f5c0158c05000e383c0cf8d7d045238549bd8227197a105c0f480431c15067e0d1802a8233046470d4129805e3afa08cc00308061cc44238ebb1aae061c62588410c9a04646be900d045206141da8cbd1c1e015c84841199aae061c62581ab005502260f58cbe8097386c02580391af9012e0158229044e32f41a98e0a807306b4015ce15009600ac6d980391c3606946be82111f8e32f201cc039009600ac001842718fe10646d98c05041a36640f881bb02320b8c0f08aae809700e4001842718fe108c7078031005636cc20183ff0f3a1da42cd40399c2a36cc01c802b009631fc0448e1b034a35f41048d9921762aba044c02b007213c46d9404b809636cc0d28d7d041236640f7859c809715f46d940399c2a38646d98d570006100c01c8c7f040e00bc0258d7d0112385c3298e89209a1e742eb85db0ed2386c6cc809d00f63ada025c02f1b661594015800308064dc43cf875f0412012a044c1b30055012e0689259060a366201cce191b66355c2b2802b0006100c01c84251c1e00dc0258e170ca64dc41b6879f076a1d7c39886051c36176c6cc90bb197a08446be805b00f1012e6ab80371c3236cc2b281b31afa4dc43cf875f24b2386c02590bb042232f2015c02b189636cc70a8003084e067a015cc4b1b6600ac0cf404385c60782015ce151c3200ac6258db30006100c2128e0f0ac6010c70b8653238614bc00340439b6638640218e1b02ee15c42c78088823336cc87183610105022620d8425180a034c6968cbd088e00a43ae8f6f0a09010e2128e0f0ac6100c92c88470fae084c0038d7d034e385a015cc4b1b66000c015819f006b109c70a402b989636cc0cf8e150006100c6d98e191aae1594625802b26e21e7c3af92591c3600d40218cbd041616746cc40439b66440c5798d99041235f201ac0ab0005009e0309068800704a40018027008607ec01a8039015a021c65e930b1b3206ac57f404b84123662021c0351c2a36cc01c80430cea02b46cc80870231010e28c81f31b32083470d8661239a046201acc05009600d402185771c2a07ec3378089015900d670a8d57009607ec28c866f08d64b8c01a8de70ae63bba020c2f923fd00d662592e3037e)) (q (ReplayFast.packedGroup 6 0x1dc16e891d1d0a24cc6a780992272277a3c1cfdb23ee19fa187d1b3058a1fb41878783148627ac1598239047a340a3c1c78315ee141c413910d15811e0e9a3910d11ca2cf2187c7ed23660c5416291f1105220b4065881d0fe2278c12690a50d3208e411e80ef1a1a1e0c0c4815d0fb60c3a40ec315058a08f4597835e8fe30b14116832325d51fb61628b248fbb28dc9658af48fb707f416e47d78bfe3a048ff47d5a59627ea3e7c86503cd1eee2de916f222e45aa3d8c517247e48ca3d7c5bb25991eb61b9837107b91e96116878e86371b2c4168eab06350c0618087a48f5717fc6d7470f8e1e27dc387833715751e9616292ee8f070b1418091668eff02e44fb47779b5a0b4c6c4475f8a12141c04940f581ea288a39dc96716591cc65a0873113ed1cde51f824917691cc61248b268e5f1a3c821470f86620cd44f246e5a43a378227ac32323310c4e2118312890f131c243442b947e2ed41248bd886a7323c3928c9082634b24215412f89ea04c4097887f06a5184630892f282834d840a0451b899a041c28d46d9899a041c94e8e568d6b09bc94a469ba1e620b2348cb2b12ce2afa33ed3670a3d19e63928824878309bc1e0467584de09fc42282008cdb00ec13f466782fa05dc179430f8b820c3a331c37d0d36206a31fc6b704fd18ee11c80bd01bd18e60be817704f108be3268653045d18ae0be854302ee155436182788c53151c88482868c0b01ac880460388ee3f822f5d15b0df1177e0c4827c8bb70b243bf45d784de16d629e81930c26495a2d8c0ef1ccd1676347858181de09fa18dc82d0fea0acc7ed85a106350a1e13782868ae309bc94d453584de4532278c0711be113ae15984f08447156c111443582264db21ffc26f22e10fd6137935a86df09bc920427d84de09f213fc26f04fd09e6137827884ef09bc13b436184de40b21acc26f21d90c7e1218082863709bc89f4307a65633ea116c26f045902c613780b085ff09bc3d742f384de3fca16ec26f1a3902fe05f927685b701c46d940d7823a035a140c4d7160109be18f80be83b324242824197a18e20b2086c4eb081902fe1b08307017e01c416e40bf85fe15c405f8343059a16fc1b740bf85fe0c1c2b8807106362a94248831b00e20bcc11d810d050209bc05f850f153904360388a5305e60c941a787c70196235413740bf82660ca4384835925024a941a781972632043405f87c70f7649e416d81d907ea1ec433e43f1859241ca17fc30705fe01c418d8aa6860f15c41f8831b07fe0c1c028436f8da20b242e681191e6a41fa183c30706360bcc21a89c5068646541b789071206046636882c906de34c42e68118886b0c6c179843482333f5c35b90e117561d1408c44358a1613348f6851f062220a434780cb1eb2223c44985b513850ffe18d805107e215c41ff850b09220c1c18d82f3138a299c53184c1046e0cbc3e743ff8ae20c6c28582f3099a0ffc19387ce87ff142c266851f1052032c7ac901c86df17341b743f18ae20bfc18d830700a229a44ea83b3846a0eca1e6c6b705450c46285831086df0aec36e8d311e6a41fc87086a70d6e16fc775836e87771a9c36c436f823229c2188d20f23b90bfe2b882ff00e20c6c028830714ca4b0c13742ff86220c6c028831b01062b2c1839305106a1f4440989c485bb0c6c1838a6484df01c418d89d0823701cc3fa87931f0a046c7a0426da6723acc8cc414383821bfa042c3eb223501c6038808505e6050c18d83070622020c1378475063e18a413682dd09ba1b442ce85d70a6a168417f85ff0476346c71c8a6306f2297217fca9f13a62a1453392c1055e01cc2d842dd85ba2aaa136c08308ea0bcc68a826d0ba21672136c26d05bb08ec21a426f88ea146412486e10776271415a83cc84db29045a284a117890216183831b062201c4817826d1f8a3a442778475010602145348a9909422752042cacb07fe02144e7426d860e0c44136859d219a199495082ff068109b6817830706360c4428c826f04da020c124858114d109b60a88f7b06360c440a189c905ba1354136909b13aa020c15a8fa685bb0c4418d83071ef609bc4e489d5138a273c042808284df0c6c7e0425d86f214341f84175817a0acc33f877d0f061ed43ff877109e2472c10980de810b01cc2be4071862217ac0a185db063e0c6c183826f010609742eb814306b6024c26184710b3a168436884dd0a2e0bcc083807307b6180c099870906523d643c6878f0f7a1fb43c98f8505ba05d41b783c511a63e4403885df010a0e8407887768c07050c52f425d8b3a13740a18b631332265c596825d02660ca40b38bb884df180c5dd8b6327222cb212eca751e2209bc12e88628bd70c440a185eb0b3a0c6c2e88a7c8bd70c7c2ed814305e60c6c18385eb0c07020c5498f9d14bd17ae5dd8b6325562cb22edc1430636272a2d8c24d0daa0af437f86fb0b421a3c84a45ada3ae30721f8c39f0d690a96268807320bd054e93388ed06ee03bc2d6935682870c440a94119828604620a9c1532165086e34c850f230e0a948ee415387e2054c10d86d1219a115411d82f30b620dfc2ed831b060e29822d8d0cd08aa0c6c2d889cc8b3b1b4426e8c1304de1bfa10dc153047639d4179821b06fe0c6c1838a5c87e30fc40a982f30a2a08ec18d83070869145603984d1056a) (q (ReplayFast.packedGroup 6 0x3d3400b8ae302d210ea198c31b06620ce40878f4d02d2005c0008323062e26d44d985d720ba1e448d48bd510b217dc108823912350ce63b2801686630c6c7a68017058a0004571835d0a5a1d948b685e10e610c6e7a68017196a0c6c1c38ae51cb220a406592dd0eca2afa18dcf4d196a005c162876500022b8c1918ccd0a3246cc3af86910d3a1f7218ac34315c603d2187d34123310c06413894285c302945e54017802e0cf48ae42a38d32143c2d98f2705450b762c08f9085473814241872901de0ddc2fb9084850f23643d342659cd23e4200bd0a7002d090607980f10ea908f609d8570803b3e642ce9008802f00741628f1704ca08f44f28abb25ba041c3c787911f0a1dc48378ad724063e4412680ef0482062400b8570847b007478b82c504ca1c3c1438a3f021e175c3c78f8520de08f40c48b9d002e0c3a143cf17058a0c5424886d1054628cc45a88b90a1e042c8378a1500e62ff411e818907e2005c2b880ef029e03ec5e381ff18461a3c2ca85bb050e0b8481942a39e2e0b1418a870f0922043c2eb878f1f0a2ff4837823d0312005c2b880ef1f222e54263830084cb007478b849105ba099456089eb1e862bda132c2c5003a0b741328f170922278c263850b0a3e20b43c98f8520de277403983310d1e17aa132c50b062a124478b8107099a0b1472b8829105620b406585b31f0a099433382a306022ff2151c6d109be21348da86fb0b8a0f3483282a2861f183c2b842dd8636007478b8491062a0b7451c84cd02160c3c73042dd803a3c5c18a849106362ff41c382dd0ebe3cf446a4331858a08f40c480170ae203bc412431b803a042c2668f17062a47c4187c82d1f0a2ff48378301862a0b1411e8189002e15c4077814f02460ee403581f2802f005c007807914950b7626689fd070e1cea151c9d9120602e427a82a284cb278c96e8ab883e743bc2d680d301aa317a0a0c0ab061e353a00ec1f304ca0c54162801d136a2bec5ec8a3d136605045a0833302662354384878d0f1e3c9c3c980ff05ba2ecc29a85111e421a3c35686c117861ca489285f70bfe2f5412084090ce62e6c2d0807309a20f1c1e28405093a1ec216ec0ff063500760f982650282133400e8b03148a4d1c5a4401d83e61334132814123e220a406582dd028203fc23b8301099a47c44158f270a160b141b08315066223044fd8709047a06242b88675002e0074007859503ce18a47524331899a2a2c8f8430182820cdc19889fa828303fc162836108ee0c5409f926d0e320cec98f830b215e096412b85d903be14d47e781410d82356496f42dd8faa27a20f9c26505ba07cc4f28315058a09242b18ae083e70b7413282c50566139c51f80ff03e60c0451d8241031209fc2b8868f002e0ce487e430181fe0acc3658871142a135c78091e31d862c041bb8a210d1e1fdc440904283e703fc18a82c506020cec9c0931f061628ec0f981eb144208e43d544e7858a139a2b1c0ab01fe4e0418dcd4f027606242b842dd8996099423b8315058a0c6c16e889513d6225c28591f110563c9c07f8563049a090497487ed13b21c240c485710cea005c00e800f0b2a079c314cec50e2e001a2b1c4cb23e220ac79387ef105a046c4ee8f0123c63b0c1bb872f13bd0c6e13282dd0636132c8f8882d0fea3e143c1431b899647ec50d84d7060f2c0482d42dd84ca0c541628cb501fe375c0c4830684cb0b7413291b3147a2f645e6850f15f60b143158315066e02e43d3878d0f221ef42d98771047a0624179824717fa0c6c5a086291a6a4c340ea922d01610c6e4da83150e320c0419d931f04b21de45ea81df225a45bc5cd426585ba0b14315856315fa2bc44f2824915c202ac083850f0d32099455d870925ba0c6c3c64265922a0c54936871906760c2c12c826501de2f1c039823d0ef21eec56b456385ba19e408582c50ac61c3c116878f0bad19e615986cb02160b140888fc321fa03bc03587f08baf48cc3bf81648ac70b14315831524da0c0419d931f04b2077c27388b9022228ec87e91e700d628548b7921e89cf0cdc3d287a686373c9c41d8932861f186480542dda3660c3c905851f1052032c16e8b030f4e291216ec30f2366482c28f882d1f0a20ac2d982c505ba28dc8d1823d03120bcc7a684e70c52158c52085d7261a02fc2e7831a8ac70b14905851f031218a44fd882f10b20c540c4823d13d228dc162930d04720cc42d080b117521974077867889cf468c46082c50c560c5438c833b263e09643bc81df016245bc18dc0ef0ac6048a16ec30f2366482c28f882f10b220d43ba882901960c5416282dd06360e1c273824125d21f5696e8abe89cf2b9412685ff112247dc3f1431b858a4b7418d8abe85bb0c3c8d9920b0a3e20ac79385b30fde0c54162903f0faa0e1c16e824125d21a4216ed20b058a1f6c59d8b45165606242ff82f305ba053c075909312650b760c482c504fe0b74347893309ce1ca23f8c0b1243d1f6e18a82c50e320cec98f81df0ef202c49d0814f12651f5618a82c50faa0c6e11e9166861f46cc162830f196a1f6c4f58a391cc208f418d47db861e32d48d98315058a47c4415882d0fde3c9c3fa87931f0a1e0c4f190a501de1f6c126824125d2175c0c480be8fb71e0c4f190a501de1a6444b850b058a18ac18a8f4113ba08f40c480b1243e) (ReplayFast.packedGroup 6 0x1dd419d828b06c603bc0ae809913aa0b1c68f8367023a08cc0704363814239844178859105a3e14085833b05161334412812502460ab44ea868f22da014403587d31a5a0d9c37c89d30e4a06e40d68dde86770a0419d8363050602842488a69207e0e1e32f805086c72394050433b8502028452b8a47157a0cce7a1828285170a0405084cd05160ccc52383871e762932199cf0f01410a2e1a1800905160c0e55e89d48517028465a89c323f6272426b828b160247e44e54281868602842668333060600244e187651e2e01444ea91f123f620b414089c886070cec3b2830300a10cee1998f1713a90cce1a18333001211dc09f833b0bf10cce3b2805106060284285833325960282199cf1714ad0c0e05091b901de4294949828285ff09bc94842c58d3635ea122c26f1b19090e1378d2c831f063c31f41558982141c3eb40d78132035a050c2430106028423a82c5048a27540aa8699056a143c17f89c30d9646dc271812701de21ac43989c5093e1fbc3c280990cfe01cc4e48f7b1cea34544e989cb200e273217fc47500e23f344e282f5057637c2122c2c51126223c1218083014211d426e82ff13863f3415e89c514ea0bd46dc824505b50bfe16280a10da2090c041847502160abc17f89c5159a261c191862f1b7229fc1a889c90f9a3dec73a885913a642e44e542ff855e11d403882f5059237c2162c2430106028423a82ff058a0b34960837f21aa0abc46488cd0232381a162c2c50486020c17f90d515010b1617f81070486020c050807109ba1b4486691b5060604fc38c898724760b12181c6d1148e0cb415783030476299c18fc2c9107d0c0e86686d1020e29fc1a88a5d0f8e116425d8a6085ff090c04180a11f9a0bfc46888cf060629a426e90cd057a40ac53a8a67048a42dc7e387af20650c0e12184e685ff090c04180a1258611d2162cfc725ee36e405c82ad196229d41224243814205a435a824309de3ccc1a18071058a0ab41b3836306460bfc15989c3063e04cc0b3824c85ff0d0c4ea8133063e059c55542c5814205a482392ff050613bc7998071058a275417f89b715250bfe29584ef08aa23f2162c0a102d21ad429584ef058a270c1248a4d08aa13b452742c5814211d497f82830d32090c79684af095605a4038810b0d96138c8db821b10d203bc3da81570a02140c3a4874b052a0c8c14482d3058a3642121c0a125fe05a4391852b050613bc7998a69138a041c12486b514be291c899845505661b2c533856514c103f6137815c81430ccc05089d101fa29941a1800911ce23ac24880ff154e092417f8a8f14a6478c1c78a831ff201cc552811b0ede2242050c0a104de0b1c1b389d104861712050c0a1154d03f619989d11e2e2a9c1a180fd0012028207ecf17154e0924547833b0e320c0c09f88e711d611dc30186f1152e13b4541828b23c603f452943338106175c4e840a193a20d0c1378249151e178453282ff14a617f419e82b90dba0ccc07780ff01f60a0c050907900a1028647388eb1f7e02840ac8ecd1d090cce137815702ba1bac281858116463adc67b42ff8266134c159833311aa23a43c780ef058a0bfa2f0cfcd25261d949958a53050601440778fdc8baf239c47585d71f9a29942f080512096447c5538f5b210d17862eb8fcd14ca0d0c47388eb1f3a0dfc55381191eb5175e52982af0bc201442eb89628bc3294c82591bb154d175e7e68a53068601444e880830bae2b2c55345d793a2020c157878b14ca239c16481ef0bae1dec0b58d028baf239c0f78f5b010507be69884f707e207ba1bfc2f506fd171678b8a6502660b1c1a18aa50da214b41918167118e2a0a121c2430106041c825805104de05ac69682f514ca3f345488a528b5b436c07045818bfa0ab404186dd067a14b455382490142029c547452d810609bc2488ba681430ab447388eb04922a3c05088b289eb335c3928cd287471a64906419780e6065c6bd41558506055427a89c91ef6055427a89c908ea274c68a8e75139a23144e54155a5fe020c26a8475056a14b42d5851504763be40aa8725074514b626a8083056a01cc26784f508ea274c7ca902f1396273428881530d1e43f44e18fcd138a36e48ce44f59596020c0b484ef076a18b403880ff255a0574212890a85070a0c54e84f5010605a479984ef1542273c2958249012611542768a9489eb273c1418a9d08ea13d44e7810725ee0a0c54e88e311c20ab415a82af15422ffc5284283939e0a0c550852d01063c5c531858114a241e48b980508b030a0c2c08aa08a5b0a0c550852d14a21606825933500a114b61418aa10a5a158e82580508a5b3f3427ad2c314c50a0e9c28a6305063f3419b8a508507139c65a84f500a2441c1418a6289eb132c3b2907914c64d1c52844e79596020a24ecb0d066a281a204c17b23350f368788e4486bb067429f433987f210ba198c7bf040d0c6e38a934883fb09fc3a081fd27190c5e3698bac81eb1d047c681fb02b1005e07a904b002d0c5674b898881eb005c83c80f4808f011c8f0820681eb429c18a831b13d20c5418d801713ca225444b831706862b8c82e91a901ea17dc19843159e9a05a47a6801700020d7418d831720ba46a42fb8315148228f446088bf099a14841088239227620ba18ac2c50f120c52198c2391a22084218dc3310636)))) (q (q (ReplayFast.packedGroup 6 0xa2000c5bf015a00042df9079002e03d401483750a9e0dcc2a083192352189c3738e9708a611443a384e1236902b601480710026153c0108541002e05a429584550c4e02b492e82d6834300a41b98f7481eb16fc014837106ea008c1b9801b01ea01c426e81a1081e089c3688f872426040c08a82831d2e114431782b70e3e41248d4907b0e1a1a3c2fb8323052e1764870812d0b42195c42980cb02c2229c45593ab1e610ade07a80290da23a5c14190cd08f2430426e9213044e0dc40d0840f00e20a0479f82b7129e228c4b8895700e602e42ff8c24856f004c011802100360c0415b8d1320424a5c1afc0b9061d0ade2ff82b6860325cc45581d780e6075a15bce1919a60bd405c889a844f0dc401480f50342103c4be8073050225ac14188bd03af02e4197830e834313740148013003601e422c85d10f5903d61408e3501ea223407a89b11cc220d43e880f51362141c07a89b1050225ac0eb824d1f9a0c0445e40f581ea002414080130a92006c15b84c706be1484283882b105e16cc42c83630bee0a0c113865d015604242d0807904de0b240c48217039e0bcc134918503410d8e0048281133a38d4113c35f056e131c29088350eea20ac2d9850700120d8c1b3862f0cfa156c1b480e101be02bc03e822708de0ed41c781a9070d0e3e2058387903642f434780ef0bb50da61af82b7098e141c1b3862f0cfa16841b18521106a1dd407a800905020dc403580730d76471c4b982270bfe02bc4c280dd0642026420586e3042d0d9e1af80f506e2112c4c4846f015e440403585d10d750d8e1af82b7098e1484417885906e2197432c85a10c5e112c4c491c7015e18121afc00905020dc44b2823b06be0d9c4ce8363110a220c3b988590cba19642d0862f0896262456391c686cf0a044b2823b001205ac45c8367127e0dfc82589b886cf0dd42a784790a82494c979862286c70a044b280f5001226744c7833d13722e4c49f8fcd13450cf619e800886bf00242fb899d131e17fc4dc833d864246a215bcfc900120a0415b81090922257411d833c856f0a04266852110520d7c15b849101250d7e06583711b3649544ae893b1eb222c215bc2b7092226b215bc4cd0a4220bc42c88350eea03d414083710bfe12444ae823b0cba19642d0862f131202bc06f875706790426014837106ea02ac8d740f589be136425f800905021b841b480f5111625ac4b2895d129e141c28e8073105a20d47c2877506be02ac137821701de43cc3c0812306f604140858109056e1ee43a980b322590d7e26f8281129e004c00d807909b20dc48d59249189d03d6009801b09be01e426c837101ea26a44be807306be46ac75a899086bf137c07a897d09b226a44d8850700e6002414080ab04de085c07786d9117903d6140816b01e90d3e039823b00520dd41b98e61220220bc05788591236114219ec02906ea0dcc4bc89a700e6396c8808835105e02bc3ba885908a2089c48c862f08de026432c85f724f903d611d80130036137c03c84d900120dc407a897900e630ac6188c3308de100c055927d070607dc61440f58026006c26f807901ea1a3c37a89131876347c4bd811d104903d611d80130036137c03c800904de343c4898d2d01ea261417a8d3712564bcc23742d780e2056215cc3210011080e101800885171d7c72b42839c6a0a0600b8008849f109c2924205840a002613780088237026489e40a18996262c98240839bee3962028c32505ad00260048fcd05010026140828b010641e4028836306ce223c44980091e5e275415c80ff0142274c7fc838f0d8214d2050c0a101fe13348f8882b1e4e1fbc41480cb105a046c1a791e31d863c0456a89ca80130d9c1b180a1099a0a04145808320f201448f888350eea20ac2d9833d0506002415c852d06be2754119824f1c0a33dc077811d0b590d9e1b180a1099a0a04145808320f20e9c028436381421334140828b010641e402891f11052032c4e281070172057c096836300124a521b1c2810516020c4e288d1119e02847978a69196a0bfa1a7d2dd13910b1e3868a8885170a2c05082c70687041c7a38f24858f0a2c163834306c620d43e88db9069d0d8e05084cd1cc247c46bd828300a243a44e4434f86a20d3c15a82f50ac6275219dc83123e10a2e4e282c715160a2a163c32f064e2712145ce5b01410a0614082c70516028428c816b01060cac1a08d2e85170b1c140808306560a2c02880a1099a47c414082c701060abc9a2428b827e0b3414580a10a320a040b58083058e0abc26691d91bba3eec88980ef064646b43ef8f85203a0cce3e581d6858f02841638a470666014472d88350eea0a040418519138605ac5c143338502020c05084cd23e220a406589c30607041c1979174858f0a0404180a1099a0b1c4ad8050858f0a0404180a10606293472c88350fa236e416343038502020c05093771c0e396c41a87d1058f0c9c1a8904b21a90a2e0be817b119e1c64178428185020284181828b148e0ccc140828b148e0c0c1c3917301410a2e18182c705160284266833b0506197c02891f11052032c17f812d1cbd0cee19d80a086070b1c05089c306060a0c19dce6122f620b4968805086070b1c05089c30606135c8fd89c886070b1c05089c3160220b49828386858f0cec4e1833b060602841418e61106a) (ReplayFast.packedGroup 6 0x455400445639cba00222adc6f300110e1e1c380088aaf3904004431d863a00222a9d0270011084610880088a9f42bc0044549a3d60022058c0b100110d9e1b380088a834bcc00445358e7e0022185c30b001114b634b80088a43375c00444ef9a9e0022100c2010011139e306800889c3182c00441f783ee00220c8c191001107d60fa800883f707ec00440a5814a00220f6c1ed001107ae0f5800883bf077c004409f813e00220c4c189001112fe3048008847f08fc0044207840e002225dc61f001112e630e80088927184c0044193832600220ffc1ff001107760ee8008891b18840044479850228ec23c848d15962dda246d04b17a911e65eb8b7714762a045bb82af049a3f3459f82f514763c2c5bb434986520d247924333a35a3e14199447584de055a16ac32b05a911be09f8fbb061a1c4c6ee82ef238a467c1348a7888bb094413c444b83120aec13b42e18bde07e2000c00105c1103e00086008813000420440a38002028a1e0c00107810466000811887cf00042c242e780020b9a0f0c00103c10e9e0009200871f00048194215800208521c3c001222d0846000821086eb000480c437380023e021b8c00117550da60008f7e86cf000460c43638002450a1a7c0011e510d1600085b8864300041f34319800237d218ac0010fe50c260008a6e860300047d942c18002449215bc0011e950a5e00086ae82030004080428b80023d92141c0011edd08860008ec4842f0004742420d80023a2a100c0011cc507e60008556804b000401241e9946609245e641a98b3211720b8c26f1aa505b682e800882d31844004414b91322b2c4a2401790fa0b1c0a5801681570c3405541518e324dd20a6ccf900110426337820481eb05440a780b586120022056c201001102ae38993748097365c004401b8a763e8200bc70d08ee0b1c3588a770e723b3c190848c802700043a080a909ba1642000c0010026006c93a84d700f212e4140816b002e244c4a740178502000425c801702d6004c00d927509ae01e45658913114d00a60558008802f03d400b89c100020dc41ba9275097212fc4da850b21a21a3c140896d23e220ac7938f45128e04fc38c80ec802f124c000c0290096004c00d8d1500f215042a480b501ea174c000801702d2042403980ad18aa05b44e041098052012c68a800101ea05c44c040ad80e6005c014804b0026006c68a8079016a01c4000854f0a82314c62584550e4a188c62b40178052012c009801b1a2a01e42a08549016a03d42e9801700e2154c00086c306e2393462c8e3d1c3a0efc4c282f5121e24aa00bc001002e0a044b840178502005c07a814d12d9005e0258109002e02b466181a18c320022056c28112ad005e02580ad0212154c07a854100021b0c2a789570c46005c46f8e508213150400084030a9e02d4311804b0aa603d4361802906e20a044b581090bfe103c4788e35038a3722084c0f512da25744a790dd12d502d6025902f0051012e00080f500520dd414080b5009604244b8896d12ba255c34c89af129e208c0008281021225c407a896d12ba1a6402589570aa61504361854f0c463e0c4b54109862a04240d483150c5e012c05a81a1159607a445e4041808242e20f4c237099647c441a882f0fa221649b2826b217224c47e6890c835302d40d084cb009600044df899923fe08dc41a87d1019a0ad448f83511f9a0c9c4a541a1809602d407a8001135627044ca84c1034226f48ff8237105e216485c862f0629068605a80f51356130400089c100520dd411a91f1106a1dd40848989219602bc46e89808213190c014404b80520dcc7ba854f0a8200040d086250bee100c07a801306ea02ac0848ffd009606a40fc89bc8353154c07a854100021b0c2a485d30502393464880b5042e132c28f882b0b663c9c0d4896b137e26a44be933d224219544a141a986e238f42af85ab129e06a41b6823b00fe35bc6e781e91b55012e2a0854901ea174c1408001016a085c014854f08f205a413781f9099605b40b88e170a3e49fc41788590c2a18bc10689891b4a012c7158345029a25c210bc0010a0e142c4d641f9816a03d414089ab12da0d3c4c040b5842e02d40d0c99d001102d607a8001050225940d089b1047626d405a85530a821b0c6e782170a9e152431281fb03da07e40848eaf23e639320d0c1a1042f03d400089a7136a02d42a985410d86263c10b802906e238f41bc8e4708b625ea10bc98f01ea26d400080b51372154c2a086c30a9e26c43118f8282db00042d5817082d3000407a82c11379008e1378216804309bc0ac4001805200043038008800305a41109255004216fc000402181ea26544d589471182130479d400182d2088492a80010e1a004c011802100360a0c45188bd113608ec14588350fa2014494c9323044e18bc98b901102d90a0e0b482210ebe1c3423c83750a0a04b492a80011cae20a4065901f044f0c8c3a586dd1b6d088607a8fd9136905a60008029205e02b438680710e7a153c2a086271a2a004c00d807924aa152407a85d30e3e0dc401081e71d2e05a411381f70506312c6288c55187e309c61e855f044202e43cc88c1117a316c453428381ea01cc4a789811596229a113c013003601e40f94169805240bc141870d00e21cf42a78541015a189c23c837503f6001c68740ad9dba)) (q (ReplayFast.packedGroup 6 0x479216cc26f05b1105613784148e5f09bc54d472384de33d20ccc26f03311c561379374840f09bc103470f84de311a37fc26f22691bee1378b388def09bc9be46f584de4d82379c26f20d91bc61378de48dd709bc67b460d84de18320ffc26f03fd1b9e13786ea844309bc110420d84de0832371c26f1c251b5e1378e0e8da709bc69146cd84de32ea360c26f1c351aee1378dec8d6b09bc694420584de0812358c26f19d502b613780ac8d5f09bc60242ef84de0bba351c26f1bdd1a761378d2a8d3709bc63e469784de3552348c26f1a091a361378dea8cf309bc65042f184de0bc2174c26f05d119d61378d928ce309bc70b466784de312a32fc26f1c39195e1378cbc87f70fec8e4442784de07fc21380ac8b031c342c0419d82f206741a7415d84de05743ae84ee8497092c17b465584de3f8a327c7150dad069e01481a68c7f09bc708461f84de38522fac26f189100e61378038888b09bc11f8206808f111402386c28bdb09bc0c482048bb70ed424545d784de38622c9c10b046e3fb22c0c52b028e187a2bdc26f1a4d159e13791928abb19142fa44dd847e074a26cc3bf1b4911a62348e4b1c92193c6e3441b8836100223eceeb058241f2234d1571b9619343298dcc88433394673864d19c5106615e82b704aa09e2186ce0903da0c320abc04b0202055a0fcc68d03f10f6e1378d2486c736d41b186530c9e38a21b1c3631c4d0e3e26c92d486d3079c7388814804f009c0e643638ca238b21a2c26f18fd0c7e0c480b103a50c5e2eb8dc486030c8c5918db685cf07fc2d2820685c7159c2b48e368573178c145427585721602127c189039d080e1b2820082af05740ab91e1042d06e67678421034d06d65ac80bb140106c636a84dd0dfd050e1458748812f053c676408b8dfe09cc37b407981c21dc44178e5880e33ccc74890cd09ba022c2ae8079063e01c40a186b7012e0adc16484dd0f5d025e36885450e2e0e3c7e384491d1a17b404a80970592081437f809f014a001c0d6847c82873a4486684dd01161b4490981430e9e261c031820305860d020a1c55d00f2191432382b6812f06d40dc4095838a050a045c0950aba01e426e80710a4a025c0d8808b07b602b410386a70d6e0b043068acd15f2106c171408b812a01c40d880ad040e022c368898714e21c5c0f3420394e213fc03c831f0da2137481586ff06c60e3c2c9926e836313742ae86d1036209c437f41b18aba15ec03c80971d22025403886a70612151438b85db071e140417080070405025e2ae807900e2242404b8f9703120f6a04bc4dd223902562ae831f09ba025c04a824f0cad025e26e86d11b16157403c831f24263cfc3518368812b137418f855d062e01c413a81ff012a025c2f4863e812b17a479f870d012a41ea04bc07104ea07fc18b84dd0a4a1b4403c831f0dfe0c0404b846908320a542dd82e6812f01e418084dd0da21bfc73a8345012e06c453842758aba01c432a82752269195632a84dd0da21bfc18f8a711e2a112232ac2710ab90996083826523310c5e26e855d00f22424421831704e2242426e855d00f2210c18b85e3063e195432bc6b31e7d195603881ff0c7f09cc0d946318c1a0f6e2f785e301590d86014843080f305ec038817709ba0c7c03c8e7520963cfc1028361208d01e60bd8177063e1374038904b00f202d4056824f1e7d01e6119904b02f605dc18f84dd00e23a4403c92131e7e08141b0c14f05920d8203cc4dd0022006403c807102a23ccc82586d10c6218fc32a83db12520dfc4524655915a0dfc49a43db87b601cc44c82f5189518fe4d088c307b6260a318c959113e0f6c4a6431f8da20c7a314c26f1b31189e1378db289f713f41048216811313f427d808905e1189627e80208c43027c012460584de3f9a0adc26f02b506e60dc86fe896f2fc4282447d896e12cc23e860482b305740ac803b042d042608481fe8c3f062c292461d80e60c3a30cc6710cd6081a18ac315202e009230ac4cd1ee246021a6c3250699184e1578fb48c231dac318876c8c1f4c1479c82d48bb71c5c2ed45b984de16e22c8c23f0b21183647780ac8ba716ec2e945f982f217e2170c17b05c1063e164818e8c1702ac8ec4231847208c20a9c4d102a5158e15d8562823307bc08c44c386f2130c77d8811133e20443fc880b0ffe0de42868e7f019e40da060c0c10c1347a48cc43af8c820eba303cb1f04922c52023c071008e3b62301c0b92479118e231910b1ef601c4301460580d20092301c0290342180c11f8ec7040d180e01481a1086518066258c590e4a315a2dbc37913ce3e620c8c0a50322081a07bc0fb01ee00921d7c3af0b6e1b7a2fcc08700c20092170c58f05c117ae128844a880310fc200459b80ae166a2f0cf0d0ed6032c3ff88388bbf276c7e689ec8bb73a1c53845d99ce22aca2ebce430c9e39122e9c2c3228107a60f480928b0f1b342c3828c861b1c4c18691048b8b3c7440d45bf84de30022dcc0ff0d7e14b483683f48b6b3b8490445ad84de1acc739400384de000a004d35d0011112e2258008800300040044047808e00220fec1fd0011103e2078008881310240044331866200222c8c5b5001105060a0800887730ee400440a3814600221e0c3c100110c4e18980088b0b177c004458195be00220d9c1b30011085610a80088acb) (q (ReplayFast.packedGroup 6 0xa0411f80b7065204cc0388ba3133603bc15a898308c6049c991874915ba193c25786db05120d9c12386730b0a170c0234127816e05940b4852f04d6049c50c426b82ca132405b81690c1609ac158c3b3230109ae05b852f024e2e8a0b4c0b702ca13240288a1702d22e140f2c3b31cb1059602880b702ca285c0388acb173d05960b2807103c90596231860b027e02dc15a826b14362e2481787191f9a041c3c580c901720cbc56e816507d61b2c3c7911b047e1edc25a8cad05122be412382f084d702dc15a902f1502107a0f2c463016e28645c3902f1f9a041c3c591d1065e2b6c78d823521520ac424b876b0efa3fd406e80ef0132127a093c127016d014614081e5099201441ed833b016e05ac0668541141d07961ed80b7055e156c19d807109520c8c50c86cb09a609ac74d85930f961a3c1238f8503ca1612254c07107b602dc15780510676159c1238a190d96164a028c33b00a227ba158c2af016d02863098e5a80a302dc1ed8325059a0cec050805109920ac450c86a51436142c3bd4051816e0cec11d83db064a01c450c84d300a248143e4868f1e4e41249458a1b267a284a1edc0a113ba0cee05b833b0992396c1d9c829069f032c181433b816e2b2c03880b70142296456d40a18142183c1d940a187b60d3c05b83b3056a134c05084c9064e0cea050c3b3016e0ad41a784a9014239e43e48f271726283c22a82bb0d1913de2ff85d6895302dc17a83da87670ecc254834f0992142c05b8e57106a1f447e6936513dd12a60388a18876702dc1a783b300e23f3458f823706fd0ece1a780b7099212a41d98fcd09ed156e11d80b689ef02dc19784c909222c645458e60895313241a780b71f9a4cdc58f434f816e16d41a784c90952412c50c83430b0112a62da834f099202dc7e682b50c1e13dc4f7434f8e1a1b747ea8fcd06464c8c317833d0bee01c405b834f143208ec15a84a91e910d3e82480710e1a183c58f834f02661e2c3d9855b170d183e56580b68b6b286c05b85b500e22b2c5d145b5816e132450d81071cb620a40658f251f9a2c822c0cfcd163d13de1938a8c889f0bd400140138d6618e4009434f8d6625fc19e8211063713841a74305896613e45f38c090eae2fe2163c029034208be0c48206816f0a0405b84c9045e27fc1638b4b0a124b2c35442c7816e13240b4822f850227fc58280b7099208bc8b98b56845f0a0458289ff016e132496e80cb105239845a782c71eae2d5205bc071050208bc5a589ff016e2d52117c281045e0fdc22a89ff020e253405c830525ba1e9c0af9199160a2b0c09683230e32422c2da86450c8e420c92f430585020c145ab807116aa134c1178455129a1e343c785b30052435c25d84dd169e13545808ac307ee03fc18d86e70582113a26ec50f0d321bda182c22f07ee1154909910b0b0212b4182422f850209d45ab828113fe1e2c26e8b051f521e4442c87a9017600a42318b53031218dc11c83350cb2196c11785f703aa081226ec28100e22d543c589ff08c62d4c18580ef0c6e1a1c4058e0501fe2d3a093cfcd0c16049c26444578b9a0b240c484dc824f13dc22b8a1b0e5a049a22bc32d08ae1cb43c544f793ba1c6436884f7231618bc7cd878a8a5f182c56584c914363f344ee82350c1d132650a828116a2132458d8fcd14b22b5a264c52f173a13248258b9a89930a042978b9d16a228540b684c908f114be1408b5105ea3c2c50a434b85ea2e4c11b834a88cf0294310441f8142286420f80711429107e0508a19024e27742488fcd142627bc49c8e60824f028450c8071024e28520d1c2812255049e1409181106a1f4445288f70232285a050c1270346284c34c8a15260a028441589dd1e4e4cf41edcfcd13dd068e140812701fe05ac01180292656119c4f782f507b5049e0d182b514261a6420f864b0a5e2774365812701c514be2878fcd234227ba20fc1a30f160ad4509869909a61b8438f8a17083e14bc4ee8fcd13de0bd415d86a323fa1aea297c699207221d43e8826a883f18dc50b41a38a5e04fc38c80ed01fe04fc24f928508ea107c0d1452f93de135417a82b50a5e27743ccc2bb09e11e2e3c58b8d0f3201c45c84799850228445658b4c8f1728441408b4d0f322c5c565878b17211e661408b4d15961e645c8478b8f1601c45c6478b85022d347ac80cb105239843c5479985022d341978107099a1e645c7883705022d347e688f715a51e66140897502311e2e2488b8a8f13043c26682af246d0d5e0858356841b04fc10642158e321b4410a8fe48d4b0a04352478394aa1a3c3bfc70d0a691dee17a8ba48ef3041c7d5476592121d24767828a869f191c1a7475d85020d023abc06308991d5628180208ea70fac81246c18bae19c432686c08e97323c66980cf18ad09be137881883e309bc0f8410984de04220abc26f02ad0226137808885cf09bc173463184de18c23a0c26f1d91056613781588c3309bc30c419184de0642300c26f0c010536137814c89df09bc277404b84de012a0fec26f03f905461378150802709bc009473f84de33ca163c26f058d02d613780b48e7b09bc9a5440f84de103a198c26f06611cee137931e854709bc151459184de16420a0c26f02810ee613783b8862709bc18941e184de078239cc26f1f9d06ce13781b28a9309bc2a4473184de) (ReplayFast.packedGroup 6 0x32c414849117a100ce019848b13f100ce1f382a708f2156c019824d00e2290436580171486106c1a6827b0436011c3e58aad1469122e2ad82a708f201c4520803310b609321f3c0171486156c153847900e22904019824d05ea038a153c55b002e290c019824d03c746040b8c8350fa20a9a042d181099a042c15787628067005c521848b1176021402386dd006628d41f38a230a22156c0388a41056a3f3494589f90d1e3d1438788868067156c245807114820ad400b8a43010a136c7df8fcd13f21c2410d81e30d9200cc15d818902e1021626d86dd010a28d4246848a89b7005c521855b05ea3f344fc448d876a160c03986668917005c521855b02d63f3412182f513f10216039855b002e290c7e689f90afa2904038897708f1005e04287d305720c8c00b88f50f2220143e982110c5e0cf425c82750f5a136c05c82c123961cb20f8c029091a07c473a84ef091629da296ce5b08f1136e355904885cf041c7cf8b44810b412435586bd0d6602145658016810b0cf427082750e1a005c4dd8bb704220a2c1608bc51d62041c042401789b611e42968a230a12200451a80171482132c386847710c627e42ad851f056a20d43e8884910ca0d4411985b9085203fc0a392d305cd2196193855a9093200435f8a348a5b20042968a349003412c520855b10c6136c23c89f91cc20ad441a870f8fa2212226dd067146a22ec108862f067a138425c85f704ea288c0388a4120921c342ad86ab06ea0b0478a8597145a02f412e83eb2396011c400880909b61fbc2d987750e1e41dc99c48639d9629047e6824d0ab6216e16680e28423084419e45d18ba2011a232c465008d2136347904888bf117c0234849864e3ec2149cc81189a330206acd0b186e0354633429185260a4220dc24d055e0acc25043e187c2011c20d8c40903b20746174847884a3b4a40dce4918ae0efc71c46099906306c64383e11035116622c8046868f02ec52d8c350c1220241a3877511b9211651b91d10871210e6748c2901a6324a420cc39193a34321b9c02902b90ade413858683f30adc1b981f884ef095c13b483f827e0bc241ec3e1274e011a3a7c9870eba1d3a1aac355008d20ee6138cc5077e3342366c0f70441106e6dd83bf1b7d0236046841a8beb17d436680cf0d350f8e1f1804690731c6409f887688c3118402348379a2a011a419c719000d20c610385731031208e16084509043140c23a481d9936033c632481b877e011a11ec4ef031208f240cc207262207fa03ac075008d1c16077815a8d2b1c1434a8154902b06248bb43a98752011a214c6bf1f1e0914868842925b1204e3ae82b89023136c02346c5867a17dc824868f1d360d4436287cd22763de23fccf2b008d1fce2d490bd0ddd1fc686b80c885730cf482485731f5a0ae484b4301859a1832140c281060106d614081b48fdb0a049cd45df8502177a113c281044d1276140849c82330a0408c40238502008a3f2c281244d1f8e14092628c370a0430d40c5850203123efc2811b6d1f761408f7c8fb70a0480a47d7850222823eac28111391f4e14089688f7f0a0444f47bd850225823ddc28115a11ee61408b588f670a0450047b185022d823d7c28115891eb61408b5e8f570a044aa47a5850225423c5c28116b91dee14089528eaf0a045b5472d85022da2381c28116111bee1408a028def0a045b346ef85022c2a35dc28115911aa61408b6e8d4b0a045b946a385022db2346c28116fd1a1e1408b7a8c9f0a045ba462185022e02309c28116c5183e1408b108c170a044924607850224822e1c281156116d61408b068b530a0458645938502248a2c3c281141516061408a068ab70a04504452f8502276a28ac2811409133e14089ec89930a0450644a985022b3a250c28116f9125e1408b78883f0a045b843f585022c4a1edc281161d0ece0d084630052402c1a4c02102d70a040b543418df6391a19dc4df20a90ca6776804685ab062415d827e852f0f84023426b85020ad44f6424f852e3d720cacdc5032a38920e8cd191be6018c65b419580c6333a0b4d031008d05968f1804682c741840234127846a0b5205bc5ab0476133c03982b50a2a3be439287e480a316a4095404780a2011c05b816d143502de023812713de014405b82f5083e40bc26484cd23da0c444ee868f22be286402380b700a2107c81784c9230220d43e88127102627ba028c04700a2285a023c04700a2049c58e80b702ca058c5d08329099204cc2858833115d0596023805102c62e8405b8127163a01c47ce8b9e82c70a040288127008e2c7409980b706521c340b1807120920cf45cf868f11f60ad4957899b020e3d64035878f0fea1edc0b2824d0d9613ac3778289032a161c0e8823306920b4c019818903da0d046a2416580a2049c0238b1d016e058c7ac87910f5201c45cf92af00d623ec38693230c5e4d340ca82bb049d058e05b84c900a2011c3868127163a3d640658829209639845cf8b97196a03fc12286bf213a0fd2023c04702c602dc1a184c882c70a040938929016e2b2c08c8b1e808f01c42318519024e181c817878b00e2118c05b8f05008e12847ce8b86808f02dc817878b0176058c3c888050f1e1edc3c68133065201c4231851717122e8c1f591cb215618bc25284a3133603bc02387030dfe4a7c4858b98808f))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc15880d6816f000409780a7016e2b2c59540b7822602dc40880010a3209242ff852708b21d845994113814e08ec05b881100021464124812f04ca03fc07d88c5065e02e4599830f075211640358124816f00040538519049214442ff8107016e09940778f91069e1df205bc5cf0a1e0b5a000c0a7025e27c44fd80b711321b740b4832d118a27cc0ac881108b20ea408980a5013e000418a8e9300ea0492089c60502b6140409e84bd089a044c061415984d6437477c936313e904be0538159113227ec13580b7047605a4014832d0dce056c280813b025e16ac039865d0aaa2172097c81108be10b4097838900490cb6135832c82d308ec4fd816b09de343c69f81fb01f9056605384c5159605a411d815882d3035c2d4854882b3041c4a2816900e617845998455186600a42cd8158816f17fc05380b7159627c2277c2b5065b03bc7df80ff13e902de01480a7056a02dc56580fd01de3efc19640b7814e00a415a85f7098a05ac86b89f3016e117c805843309de0e140778fbf13e90996053823b02d6131459585ff0ba642e432e85c90c5e1684462832f01722ccc132830f08b20ea4428806b008d174e053834f10a517262628b2b0a2217fc053823b217218bc2e486ff0b9f02642e5c32f0c224c722e4c281150202e408e830e898b05ac08380a7047610bc03987e70bc22ccc22a83f70052413c2168575098a13bc287c12d065e059a262c4550092442c1cc442f9022117c29243158dba0c52097c6dd0032044c1d684bd08f613e4217838700ea136c02340a78e3e164c30784cf09a6172406b82490b6a01bc37385d30bb2204422f85cb025e1e3437787e50b66143c2628483014e0ddc2fe85cf0049176626980730b5613b43818455005209bc1bb83c72006480a2e9c12d09dd173e1d6807507bd04be1c2848e80df03bc07f81070c1e181c305871f0dde1f942878e05178e202c407807300de01b40658881025e172e08392f102be1c0c05783a91d1d172630784d3099e142c65a851f105616cc2bb84750b5304b428182271eed15de0778e0501fe1bba26fc48b09be0af487045558f0a1fa4736452d8a1e21ba275c03f0729128634c84710d96138c87e88b710d201ac8568377057e0e741ef447982da0c8c3628016883f05ac23a441b877e0f8a20cc1a1002d0f9e2bc839887b705b400b42a381ae078c1ed80d70546192c08582af07ce038c5a443e781ae352c245846c87b705b415180d6878300a401543b188da005a06bc0d7157616a452c89f681af0ec42488b37098e16a48258b430a1e0b0c49e823513ee05ac08c8a81060602e400b878d0f2206242d9877105e6480c194868f04d2121c06b80fc87632d044fb8acb0b51028e3e587cd1f0a1dc409080a301c10d9e0c485d30bfa0b242e681cb0336119c0ff82070bd210641b34391847e005a19bc189031e2062196c24513e90b9e2468b00854f20a441687b50fea13ac85f90ea8547005c11d80a18656028212ac3a9008d093614f83d707b2073a10dc3a908a1063634782d4824b011c95183de81470264382406983120074019c48b0ba21bf200bc017006601a441480cb25ba1e9c09283da80d301a42964017849a028c00b818d168e01a423c803304364b72126c0330146005c0c68b4700d211e499f8bda831b04940348479006608d42aa41259f9a0932051c06908f20ac401940698066028c034824d065a01c400b8125054e106c5ed8b4709a643e4077832d021e1b2c7ac878f0f6e0a2412387f509c61a3c2c2412587ce028e0518069049a01c425080170d1a00cc19b8577024a1e9c1ed878f1f0a3744077830a824b1b2c919878f0fea3e143bc88110fd6461c20f4069802e0b9c3468071094200cc034872d0146134c2768fcd1022117c1ed85270e123ea43c685b30052131415180ff083d028e03885190fd901a603882e70a321fb422a807105ce049415687d3002e1a3436e85fd1f9a0f6c38480a3002a044c0cd83b11e4641142cd80691f4a09543f086470c8a0f04031852a81470fdc22a87d30d1a128405190d7085a17dc2ba818d0dce03bc07f9261083d063636680f7031a0e4405f412585ce04947e683da824b00cc03882e70942041c26980170d1a146438487ed0b921cb47d484ed0f1a1e3c408845f1f0a149c09280ef00520a8e151826f070a107a2e4c0710a321fb400b868d0e1200cc09984a109a611541fb80b925ba0cd4735878d005243e4039842d01de0e1407e82a3083d0b9e0388017054e2f6c15a82e689bb14445b2423d861608f21a5c3270695131626284dc8373051c0dc4555865a1e2220cc555083116f63bb862686a70d4c1a245b9a052161a2c1cfcd0bb111f60bd847c871f1b541c741f18a12415a0a6c14d03e11576022884688db173488e43e58e2e1572171c56105c50ed61da846c87270ed41c94399876a0e621cac3b50729011e1f2804687bb0f7402343df87be011a1c6c38d008d114e229804688b7116c02343d187a2011a1e9c3d3008d0e161c2804687130e2402343c98792011a2adc5cf008d137e2e5804680ef01dc02344db8b7a011a1c5c38b008d135e2e4804687af0f5c02343cf879e011a1ecc3d9008d123626b8046875b0eb402343ab8756011a245c4df008d0a9e15383e79f9a01c420d82e7950200ca153c03300e20b9c96180328437) (ReplayFast.packedGroup 6 0x7403e85b50052164c03780d71cb620b47c288290196000401982c30daa05ac267804b004203f4083812d01de3e440b085d1021a0c8c766810080fb01bc06b8e5b1052032c03e8303113101f600080b7005201bc0b5803301fa03ec010813b0182005c11d807d05861b5437c808b07e209a4353833b06ba0c641c390b4816f01bc06b8e5b1052032c00e830313e101f6060801700de035c72d882f10b220d43ba882d1f0a1e4c266801d000216842e8865d00e623741e389190bee126c1e2807d06d60ddc018809902460e8404e80ef0ece49340ae8093125a0902019c00100e202dc00e8ab50052030400b85c30476241448189010002035c2668e5b105620b441a85b31f0a1dd424882c9031208f455c80ef01f6141c17990bd01d63c4c13486cf0d160fec366804f0066237448c8f9106f601f40829146818308fc00e82c7047e02dc0008ab5125e0d9a034c2c30daa11b425892a7023100760378069003a035c06081130002174424582c310ce1acc0c480170d1e13348ff882b0b6620a406585090606046c179826902d627f407e85ff0132137208dc001092227d2089c4df0001030605b806900de035c26691ff1052032c18189d8803b000400e8f85105a35ec089401d80d2134403780d7025e007400b823b008201cc8808403041e03040b58c33035608a467840c182d6342200ec001022608fc08d85a109a202dc00091ff105616cc24882c903124eb400e80c0825f02dc000812f002e08fc8028ac112920d9a097c06f00d208ec325807309a2100c00080d7041e47fc880882f015e2164097865902820de40a584911679052e3178a730001050626891ff105a1e4c41587ef0a1201cc05b8001058a07c420683c301de0fa41ce844d156e2cd435982d4825f035c11d807300f2026420582c501de008a08dc07309a201a408d823b025e01bc06b91ff00f220b42058d5c8237000408d8509022504be11d84d100024dbc089411b8002044c00b823f0002173403984d1016e47fc4168793078e126c1bb837920a6048c15680ef275a4934060c367157101a60008113000201a42e680170b42174406083f50bfe144411c927e818301cc26880b70b8600047af80d71cb220b43c98f85183e0f1c1bc86ee80d3030403780d71cb220ac2d980690d1e046a034c001016e170c16186d5071e01a4377411b800226bc24886ee818300040898001016e170c2c980c1047e0d9a060ce59106a1dd4060806b002e224426740c18002122c05b85c30586100c03780d708ae03041f18297075211aa05bc001016e01c415140b7816e133a089c07101ad0436000848b0dde146472d882d1f0a13343f98123104a0ddc035868f1dea0f8a060c00109221bbc28c837710da1fcc2ce85c4816f01bc78780d680df01c4000c06f016e2b2c06080011132204c4fe40c180de02dc15a80c1021a0a8c3658463205e05a44f889f3210201cc4fa90fd0d1e054a086c00113b1030600089d9016e0cb400b80b700de0a8c11d91e7102203044fa8b0102ca3da424787f711022b544f840c189a60e8a05bc9fb00de000452c8abe800304344fd8107016e2cac4a286dd0226035c060801700022d24386833d264612e4270918f1666191c1ba40c1821a27ec037832f016e2cac817816901822cca089c10d13f601bc05b81e5165504360378acb00de044c086801702da27f406b84ef028202dc4f8812f029627cc0b58235017a046c07e414b8752116c7b941418a02107a097c10d002e05b44fe806f056a044c06b84d323e220d43e888290ffe02dc4f8814b0b2204bc4f983af0c860a0c1408fb0825f10dc81b821904563eda089c10d002e02dc0378acb13e201bc81789f3113205a46908113064616441b84113856a4d0c404410d821a3f54191806f056a134c11b86c4821b01bc00082b509a602dc59689fd049247fc41a87d126b102de05b80d708c609d400b8001169202dc06b8463002e09d403782b5025e2a044fe40b780de133405b800123e2005c41480cb021a0c0c4fd410d80de044c2308acb09de050205bc0b71cb620b47c280290a3205ac07e80ef021a033c634410d80de133408641138a3205ac03784cd00e635ec4168f85005203f4077810d8242048c15a810713f502de28c816b1cb600a44168f850fea20a4065806f01fa0084077812d22fa27ec3c189fc80df183c03783f502da005c05b8099005216d426782491dc6396a05bc06f07ea183c26780b7049209d42da40b7996a008407e812d01de02dc21486ee816f041c0b680170e1a39844128829105e1a3c065885921ca407c385815e80df133c307806f0002005c08980d7260a20ac2d98cb50aee02dc31786430b8e1c0a05bc475025a140c7bb8323164501be30785c305661b2c26980b7002e01bc77f826507ea1c3408686ef091a0c1a086c2b30d963bfc13283f50216134c3038e610a0e4144414882b105a2a8c3f787f51fb6138c2d385a30d1e1a4c240853521ca16d42fb810c80df170c05b860f04d6035c408860f0566133c28b82490b6a09d422f83f5094201bc0b286ee84d7005c8f385c2816f183c13580b701ad09ae307826b02da0fd4159810b0a161222135c16d07ea05a406b826589a647c48bd882d05ce1bba0b4c4650ff105660b584288227146405bc463099e09242da40a7891a4a22000c0a70002)) (q (ReplayFast.packedGroup 6 0x208a02fc33b001500e6005801d82d60912005c16b011215742ac853d013e017c00e82a307920f3c0c4800b1a7e33b45f68d430486060c392879b0f860bec16681e719fe0b44697829f0eb9002e044855d0ab2017c15183d1031200e40058d68811302241838189003a14f416282048113022424a802281130a8c00e805f07a6114c3bf80c90006009c301816b193d017e2bc855d012e022402f40978af215740118189003a15e42ae820503be025c2f885ef05020a8c1e9870108a60d2406481451039017e0c4801d0af2157410280f90212151c341868100be025c0f3800d027a3b4c8df875080bf1a1434185790aba017c3a04109831200742bc855d040a0a8c1e883d3012e05ec145810903ce04f41a441098ace41c4130847d039d025e2bc855d00bd024614c84bd0542073a044c4fd0691017e0c4801d040a05ec2bc82a307a20f241e983cf060e1654163800d01220b3c11e40398072007415183d30312017c00b80970002000c6a8808905a6352204bc0170e3220fc044cd6b0c9a194c6b68d4d1f8e07ac063405f8ac2002e04b82a307a20f241e983cf0312042406484410016157404f81eb0a7a030c030805f039e088c04482bb0eb9022609f8089100d002e15180c908a600740c482050122030c0058ed30a7a0c1c0f341098072007415183c907a604242358389084a0b9c0ab815f059a05ec3ae8435042e0d22084c097003a0a8c1e483d3079e06240848179008a157404f81eb0a86088c3ae84350629088e0b5802082f300041e883c907a60f3c102859508a2057c3ed875d21ce0b3c22182991bb5042604b801d05460f4c166813f0212055e00180271dca060a084c2a3079207ac17890e705d1025e01c801d05460f441e981890626081c235827d002e053c488844708d100e600e82a307a20f4c0c4845b01f2032429e85590af209f401c8109012e031a084c27d02ae042433481830f3e05ac40f82231a81055e3a5814f1a7d0426103814f122100e608482070c1a053c16680391082210c76f879b0f860bec3928d388213192c3348d690ce24c4c7248c551cde392a07cc01d0312157422240c7994630f40678c6c804f18041a980cf09e90076211801d07363a0c011401d8546009c22d84230aea0f241e7801d018e3f4431140c78bc6458a043c5531876033c64f401d810e07ec15181ed08ee0f4c001842307a20f241e781891c1a031c0e78349027a0b5c09f813b0186007474c86890522096a063c06102f205ac0ab408785460e3423b802708b6108c2ba83d107a60f3c0c48087018e11040e685f9027603e476880ed0e6a3da2063c4771222051c7e88ed0810f0a8c013845b084615d41e9818903e60ee47fb8818804f0a8c1e9842308d619bc1e88189065a021c0138108810f062415183d307a2108c235866f065a021c063806103990cb60b5891081a7341c61780d319350c662ba900e85cf0624014842304090b6623b84950c090a8e07582a305b20b9c1968319027e0cee07f841e865b062415883930926081a18cc2e70546062418c82630a7a124c306431985ce0b641518189040e04242ba84bf005600fc86f81f2860f04fc1a442e7847e0a8a16cc2a3031208fc18942d78a0604fc3ee42a381d6083c21182a302d61502167cbe117ba033c5f142a3831200a410282a30092060429e82c583ce05ac02542a38052008a075c18901d615d4211826300560e4c00680110092127c37f9165021200d40ec8dd50fba1d320ecc40f0c8e0842075c1d90af2176c131849f03b2176c2bc826302b604f437f8605031208144e382810fba079c2a282a3001600fc06180ea854715e41cc802b08c6005c35c8d7304f338bc718864d1c55098e02283c083b3062494582b1040a076402587310a42079c29e839883b3062494582b1040a098c09f81df0e32153c1cc83950a76105c23184550c920762131ca770a460814162846308aa1fc400b82c7002a00341cc853b0ade006c1318e5312123aa415182bb0dba4be413c829d1d790a8e360875d0fbe33041518602858f05ec738858303ce1d7429e83a6858b0e541c9800d24510ac6022802907290a8e3928e2e852f1ae41f340d589b60352135c3cd002d09960698c54847b1d7414a8435062a1b7c1418ea88457116c00b4219867e0002106c20d0001082e232801683e300ec27d415f82be000a0eec0290c450726000801d05b106a60ee800082bf0a4c1678cb318f6033c622401d82be00720c0c0ff073105b688a8d5a82bf057c37241659b420db46a441618ac204aa0aec17d02f61bd400082d902ba057e16882cf1b1d05760be817b0dea000437282d882a738046ff864d1c05052e02f80c28283204426a8398825f332c663864d199104963ae87df1ce20d8a08dcecb0001044e40883a9024904368178016820300ec38840fb8a4a167c40840eb85021f7414940d7847e11240d48ed481ab0eac02340538312014a060c4690ce6005a029caa903fe024475c8aa903fe34dc0e6820b01aa0304677858b19d21a44103866b002e072415685a10bee035c32e885f0fa206043cb879b0f421f0c0298bbd1de20ee206bc18901ae2aa40c4938303fd035e61580c19a6e081c0e6866b0472005a05bc1db05f6175438f862281170c8c168807d8e760002037c55b002d00ce845800080431c8c00ec2e90003) (q (ReplayFast.packedGroup 6 0x5a10ac017042a000217dc2cd0f9d0be6166836885e30b3431842ef88ba000200dc64b00350bae3a0800085d3192c2a542e78c32005a172c5eb00010b8e2b2801685bf192c22442d98aae0002168c5ad00010b3e237800082a3054400041ef802e07bc00040ab81560002163c64b213d0b16166849c8547102400042a1802e0b342c841198232005a14cc2cd0b490a4e32583ca8523158c00042858c96460a140d15f002d09f616685b884f31cc4000426b859a1f7a12dc2cd0fb50966166902084af192c7684251959a0002122c64b2741090e2a08000847f261c000423d8e2a0002113ce090001088e92f8000842f0c8400041f38dea00020f3d32b000106de32582de8367192c74e41ab893e00020d0c2cd138d0666000864b0e39064e325918c82ff192c9714165a52600020a9cddd000105362b38000827f404c000413b9f9a0002095c64b20f9035e73b800081a71c6c00040d18e260002063c719000102fe3328016812b198400b40878c7a005a03bc5cd002d0186320801680b3192c3244053859a079a028c493002d013e1778000809b04fc000403d84b20002013c2510001006612b8000801f0b343ae40058072013422f80050022006400784e707f20d8200cc04d08be1154002804300d6009c23180170072100c25d819300360dcc10380ef038200ec0e281ab0e2215fc360804f0d1e054c00c8603007a393c6b68d871c76392c3938ee7050a2f1c1c1403d807a19341148d84807b08a46c1401999a633443268cd4802300640088710801f013422f800508c6005c01e81b7038a003c291807708060142007c005009a00f40e081c5036e009c029800f0076218418580d7017d014e026845f000a00f40e281b7004e00e4201871100a607b4145809502be016423d8bf50d862fc45f082e30255014e002804d08be00e41b084f900a500f6026845f08aa00140218061007a014c002804d08be1c4400a85230e62062419840538516057a01ec03b007a014a021c05720ea1c42002c005004f053402640058312010c02684550192117c20180c70e963ee43ce8769000a01cc60e802f22a1001601c804306e6013422a81890192021c10390b51fbe08141b084f90f9e0b34063874b1f721e6c3e182fb004e09a4139845f18be20ec01781ad0009010e02684550312032401c8403018e07cc04381ed01a200040618c5f198a010c65540d1809a115406482cf1071030e30182f50c35001602684550192062422f8403018e1d2c9b887970f3a1e843c38769000a01cc8a88c1c800b32e462f8ca71966001404e40878276199a029c1b3084d01360c4816b0186081427384bb0046021c0298549009a0f6401d828b09f501360298453009a03246148c93019e3182061c16b00ef00e4061404d807205ac0cc873100964594026816b0e62000401c805308060db403b404d82d6012c398817f00a6114c064875d009a0eb403a843481870664398804b22c901de71086d705a23682026c08700a600e407b86cd00ee0132043c17702f605f402980390806000c0b2815100021cbc169836d1bc5014e0b5805280c32f845f180d117f5014e02980fd00761c4402b925b00a606841da83f7007210c400b840303ee07b40e280519a7633b467f805118d1014e01c81a1076a0fdc21885f702d6014c0438aa880a706840b587310a92012c3aa8039076a0fdc218844700a607b411380c300c2034a0d0c039034205ac0cc42099b42136461f41df8af61a4432886b4839336f462183bf1b8d034e16b80d28377077c00041b98b1e11220cfc01b0a9a163c17084490bd9060e40883de830301240c0412f885e00e409780af1fa6005c07dc239219a474407d89a5038a3712097c017085e00a401c812f2216067c1cc80c9030504be2ba856f0fe204ba0d8c02909ce0ce20c1c03f00e630820bcd3810001057e104871082af05ac69b413d85f20bac10f8ca5019e31ba084c67704d503e617481c881af06c42b840d39c6235fc10f8d9e812315d423b839b05b1022684b870d028602ac3ee40398546002c232801708b20f441e980c901a600e423b8c15059e30442ae864d0036305a01cc03905460f441e483d3079e0624044875d0fb60242044c00b03120a8c1e983d108be119422c80890072034c19e8017027e2be438c8205272a20fc0dd814f0a7a03e42108ef704c2035c3268dff023a315206bcc57023a3802069c0390546002c22c80890192119422f83c907a60f3c0c480d3021207cc09e8ff70eba1f6c386829901ae1d2209ec57506320b5c76840398546002c22c80890192119422f83d107a60f3c0c480390aea034c084829303e604f43ef86dd1f5a3e2a09ec30d027e1c72084c39b029e051c0dc8f690e6a460a069c47707360b3a01cc2e5067a057406480170212006c0a48001027a330401c860300be034a0a4c13f0e7104f611387df0506166415d81ce8277195c0678344821309e473b92f90fbd03e60648e4f19aa00e42ff860281a7180c05c80978f66231437d408985460f3c294800a80bf0bd427b403981724752005c05f0072062415183cf07a60f44005816b057603fc944929304c220843ae87df004207ac0e68d7101a5017e151800b070a0f4c0c483d103a608fc2358e7d039e00e41c6838b08ee0f241e7805f0a0204ec0a482170bf23bdc03284bd0d02) (ReplayFast.packedGroup 6 0x214037805500862bf400b8bd8810b021411a832b0eb6122c1d84085800a01bc02a804317b246cc3af81710a3d01be02a806f00ee02141578043150228f2042c1e300df01bc03bc3b109160b2403b8391031204249d6809d040e07fc10a800d062501be037805500862bec8c0882901960c0c4f4406f81f608d4021816b07221a4202ac05500de0e448c088350fa20ad4021823506a20c8c0b5865480df021402a80c301c61b2c08582b505ea09ec192834d0f8e01bc3da91d305c5030e09786e10086030c4f24055800a021409784d302621d7c28f805515ce038c192818907220a9a02ac00509a604c43af851f105a1fd441587ef10521ffc065812f02520ad4021816b027a03f404c80551cfe048457b89eb0902448c25186ec82430ad4097813d105a1fd441480cb09c612048678a3880ab0484021816b1a6e08ac02a4121800a134c3af851f105a1fd409782b50242443c6a54055800a134c3af851f105a3e143fa882b0b6620a4289812f17822bbc238866323f643ac15f80550cfd04c600286e1008610aa097c129010a1b841c882bb063d04a60428129026204bc039806f07222052098c00501de0ad4269804302d61cdc3af87810a3e04c40398829144e1ffc4938d37094a08ac5188603215504a607782b5025204f600280430e6e1d7c551813113d504a600280ef056a1b840218fbf03d22b2c30a89e2810b001403582b5010a03bc09486e1008610ac097c2b501de04ba042c00500d60ad426986e100860214215875f0a3e146c4168a390fea3e14828867f221e06344f5408580d60ad4565813d2302021441687f51f0a3bf4253910f230e1a3c16a89e2827b00140218acb00d61b840f4857d21a604ec4f2412f800a1b8402181291f7e07a2094c0050ebe1e02090c0731f0a431c1ab8ead0241049e2598bdd1816106c608410d891601d41d683070016011a084c391014a062404e40eba07221d43e8812681a704ec19589e881870014021843a817b001428585090c25011649c8e588087030c022810d02d201cc6298043017a333a061c005008a04340618a1d02d201cc8858c53145213ac6e940c3808a433408680c30eae03ac0b440c3800a043428c824915961ee2022c0d30186082c086807302120f6c0388a31145e011409d86dd0afa0bd451486af0cce1354430815e808b0434069810900e228bc1ed8a31041601cc4f090d3008a28a2084c0c3041603ae039832f017209b2069c0050186082c06980eb00e60f6c0388a27144a0424049857d21a604ec4ef4109808a082a075c07101a6030c105810d00e603ac15a8045108903ae105804501d6082c03980d3021a1e6408483db1472180c21c410981d6030c07dc2f5027503ae105807101a60f6c07589e913d6011426189e2808b03fc02240eb8416030c1ab8e950ef9034e10580c3068e0014061807107b6082c61a84ed19b20abc5dd80ef15ca4b0c17240c3800a082c08680c30f661ee427680710f61030e086851901861bec12480710ead030e1058d21041620243ca877501a601cc7d480c281a7200c3c9820b073e134403982a526ae37ec28a40c399b245140778099035502d61348318808b1354075848e805700140228395005615e4476409d83a6072c02d871080d3092426440498052160201fc6fb196a1d5a01dc0f704ed00a600280290f1500be24886a88053092424b401b91f21322002c13d003600a40178005080604240478c8d1c7e06240f68d6702c2368a00dc069013a0014024801b01a600ec05a803e809300ec069803f009200a40698005007617d404e82750356030c667403f805200bc002883d0c12033c629403b8052001407d803f007503ee002802f02520274014843305be165c19c80d301f6333a094c09d0036001405a40d381920276002802907ee10b404e803f21ae12ec05ac1410a49027604e80050b3d0276017800510220952034c00502ad00be034802f0052070c1174069883215ac01780690b1e00a40e180b50e860a0c0de81ff0532034a034c4190ad600bc13a809d0aa201a40e180b4813b10642b58275000a027427f85030e2e1524034842d025e05aa04ec56b09ce050a027c0c7009a05443b2403b807609ba017c04f000a06246b38403005206c4646802f1dae1e743b48129013a368c03d8052809f013c09ec0050615034e2c78005005206c4026819f07ee0544111404f805206fc0fc81ed0302090c026800501a608f40278063035a0a5c21683f702790a5e2b584e7083a0a5c2a38216852f139c18440d3848606ac273800516b6034c02483090c7205ac14b842e83f306fc0c080b509ce15ac2dd81f88303090c02681bf000a06042168b5b07ee0cec0f681ad009e018c09ec005038a067c09e8c528677001411c8dc4830306ac0df84e70ad609d420e8181070a18ac02684db042d06fe00284330312081482781bf025e0b3219cc81107b900160148004860f17441d683e2800320cc00041bf8c9606fa0dcc64b0371067e325819e825f192c097414982920002166c3070001077632591cc824b0b3409240698c96077200bc069002d083e325820e806b192c01a427784ee00020b4c169002d0cde325846a8663192c19b432d859a204a05bc64b016d0c863258d7283f307e40004319907e000218ac64b10610c4e1669164861b192c40c430b8766)))) (q (q (ReplayFast.packedGroup 6 0xa54754822e827b010c6d6411388b2044a08cc2a50646045e0ae82b8821f0b7c01c83a906a903661d482de81430cf410885f7002f18bc0374011802e0044027c0430141005e00b8011022e013c8258122809f46ec071401780e2013c0088043055e005c06c80f30572134c23c404f802201c402791bb0231013e157833d0972043c02190590bee010c027862f00de232c4294011802206e4825813d022e04ec1a18016837301c4008400b83be002a048c1b90015023e047800a800b00140484149800a052204bc00b000a025a02fc05f0015077600281dd00150ba618b800a824b049400542e7a07a002a171d3930015083e002820f001500d6005800500690b7e0058005066d0b760028331001502de00280b700150b2e3a9800a858f172c00542bf800a0e52153c3210015044e0028112854b1b1400542a18016001418a42998d2a002a14bc00b000a0c32149c34b00150a464d2800a836b00140da41e9800a07a2146c2e900150a1e16f800a82ab055400540418082002a142c00508550a0e163800a85030a1c005427f8cfa002a13dc63b001509de002835a84eb39e4005426f872e002a136c0050fc6002a12bc293001509560058005050908c6118800a848b1cac00540cd819a002a121c00b000a095a11ec871001508ee86e800a8473316c005416782ce002a11bcaeb001508d60028245001508be0028400845722440054223a6f2002a10ad31d001506de0058005036d06ce00580050365084e78c800a84171d8400542019ffe002a0fccef9001507ce002930683df00146664199800a066400541e3800a1bca0c9c0050326002a0bfc00502fe002a0e5c8c5001506fe6ef800a837b203400541b1a576002a0d7d0b9001506965c9800a833f31e40054197800a0f520c6c00b000a48820c0d1ef001505c68f3800a82d329b400541659fe2002a0b0c0050e0104ae095800a82bf18d400541418c66002a09ec00515cd04de326800a8263194c005412f8bfe002a094c0051db6002a091c0051765048600287b8823300145dd4117800a2ed2084c00513bd024e002809281f700143d940f3800a2892071c0051441036600288a88187001457240bf800a1ec205ec0050f5d027600287aa812b00143d2408d800a2b82043c0050f150216002898c80ef00143bd405980b2002a037c659001501b62d5800a80bb001430940558c6e002a028c65b0015010e11b800a803b08e4005401b8cba002a00bc005144d0046002801115ca04ec002800b177628944c98f590f220d943b8818905761c3419e904909c208040ce8f15112201ac0e740118016001411d801b002e004451340178016134c15a823b002d006e0028acb13bd005e7ea83230d890046843813a801700740028011008605ac005868f002e01743d98515135e34dc1158055000a005c02e87b30a2a01b402883230022010c0b5800b0d1e209407780fd013226bc69b822b0df6133400d91f1105616cc41487ff0f6a142c30b913d239642ac08b811d0426128c148828d0a5d01b6002801b002e01743d98011008605ac005868f0a2a209407780fd013226bc69b822b0df646c42fd83eb0b8a0df407980f108e21f5c3ea84cd23e220a43ff882b0a16144c384831121324a7c09b806f0c2e472c855806d0b12128c239875880df0014008800b0d1e005c02e85150f6626bc021816b1a6e08ac02a405d8022133400d91f11052032c96e8011099a006c8f8882901962cbc06380050022133402e8093002e0bac4b380270d75017600281f30022133400d91f1105a1fd4021816b00161a3c00b882501de2084175802700a21ebc84481ef0f610146008800b0d1e010c0b5882501de2084175826101fa02644d78d370456032402a8617023a325a00dc04302d60044005868f002e014472c801b105234dc06583db0c9e20944d780ef045601bc0f34051800a005c1ed861280370174008801700a2006c09d4061891a123a02ec0111cb220b43fa800b09221afc005868f002e188427187ba8023005c021801080a31afc005c0170086002c008c7bd02320122005c3db002e02f403b8073001600443c085b1032d00460058189055a03fc13f400b8312002c1ed8077013a01cc00b84cd017a147c4168f850f260044156827f01de048c24d83911e3d00460028073002e414c0cb810b0f5e0de435d400b8086055c00283db00ee02741c8808500e6010c00b80bd001600440c482e703960ab4829819702161ebc1bc90d10d750046002804300ee0b2c0058391002201440468061010e025405f818905e215fc026821680a3001403b83db014a1c4402e8043002e133405e851f106a1dd4039809901b202bc165845109fe14040c4807700220f6c0398017099a02f428f882d1f0a1e4c02885a1038e126c16e4051872203040288764813b010c00b807702d634dc005809d00e60f6c05e828105aa434407786d901890276021816b1a85021602d81a5035e19b43884077808605ac69b822b00aa4cba037c01709923ea435140558c36005e1ed8017003b03fc02a8165003a05f40bd844b0043003c010401d800a0bfc28081650542010c00e8d37007249cc86884ad091a1ab403982cb18762f3c4114055808605aa00bc055010a01bc00b80771605005e002809d00de015400b84cd0ebe147c41480cb148a041c792813a813b) (q (ReplayFast.packedGroup 6 0x9a4139853e807f0124008803f1cb220a43ff82ca807f0b7c01f8d3680bb004428482b680a70fa4132404b902201ac0204047841e0362020c04700720f8a013c0110d4a469c28a40118022009c04380411cb5009e008802700ba01dc038833d0422012c05f85251022077c148404b802203ec013805d00ee01c415c80bf0646012c22c807300da08da025c01100ee009c02e82b904221d1c824868f06461c340258093098e03ec0838095013a06d409080352152446c40584f309ca0fcc24182ed090e0db41d2824103121f0406482fd0cf1012e008802700ba419c008802702b20172020c82f10b20044013805d00ee007405040118022009e013804102d501161038297036615ac986404180e2012c020805301e604ec0228a8080a7012c0298085011a04ec084408d89a603ac020408595960102025c0410e3e0bd4025808d010a03cc15a827509e21f240008f2725164cf4049408d80e202160b5802680974b0c02040278082023c01380ef01fa079c17a80430d2234dc0fa8039041e1ac41b686d2804f01040258027230220d43e888af0275012e0208027230220a4065861506060422013c041011e038c56581230922024c263808d011e01040718acb02461484042804b0bfa009436a82bd008241149618026811b010404680430665023e0388041011e0bd47e280930e3e010c1bf80f3056a1a6427880010d39023e0388fc503ce03bc0498041027601147df91a325ee03ca022c2b5055e030a020c04100e202fc029808f01f6011409d884f0179011602080bf00a6428c05e82bb008a007405c833503a236c2022c041017e014c0fc8044811f010403880bf055a0acc05e813b01f6023c408801d25ba02e419a878d0f22062418785b30ee21ea442c811d04623814090809308b20ea418292ad01fe0ffc14f8cde811f01c405f82b3017a03ec033c13b00cb04cc19a8166808b116402240538d1e1a649458092808b03ec0998709008202fc0da812122fa1e343c7879100723c9c3fa8805255a024c13b8699230e1ca424c84a3026e10f2020c0870a16010405e813b104e03ea020c087230220a406587a701f5007e020801f02d6347a00fc053008a007c1578afb089e04ea029c2b5008b012400fc01f11f2011200fc04500820194029812f0e3e01349d180671a3e34dc69f8039011e0bac00f408f83260acc16c86ba80cf1444903882b025e1cca029c06500a604ec254405380a60112032c1e50089014e28892ca808b014c0224061825e3964417885900de18bc41585b30fde144489e84130b6e02bc1f4821a808b161c022813b019a27a2029c12f0a22481c417885910563c9c41680410e3e00740d782230c5e014c03087090e521a3c05380c480c3177c06b83230459014e0d280d706461ba2020c511055a0184033804300ca014c90384cb106a01043e8862f06a20c8c06b405380ca019c38f804300c20134000812f0492014c0888e511b9e031c0f6817f063205ac1ac406580ce018402682ad00ca28f409f908f15f50196033804300c20ab40978065011e28dc73088350fa2034c1a8408f80860cbc74f4067825e1c7c030804900ca013400082ad0a22019c0478515027e4b2c35d408f8a22481c41687f5105604bc14c8699214a461c32f84dd01de1b2c04c824b01fa37a465a80270a5d019e0308049009a14442c3813f259612a2032c71f009a000402940618a22018402482b70e3e01840338049000201942658f3b0a29019e024870900ce1a640aa406788fe1c2438f849702aa130479d80c480cb1444156928901fe1234024920702ca20b2030c2ad0525014e07f800703c6390a00fcf6324ce083c2464015828a090a006c3a908b20ce2000c001038600042b682c904e609c413082a1001a00543568067015a001c17082e8802b00341388273000215b416491090d86071c23d836f02d60a8404f856d1222052c12b8d36801b09c415080010ada0b2400685c10326442436182a7038e11ec34181911022044c0d38528801b09c41508273000215b416484770d5a163426a8a7b032e00ac316814705d602b404f82fb01aa0a8a000c06100020b24006910b0a4a064c255827304e206ac10286ff0342023a006c2710072018400082c9001a09cc94281ab0b82064c0298204801b000400a800d003e09cc1104061800209cc011400184e60b24000826100c201942b98067832604a42f285e7233e063407682d701f101960b5824e80c3098415d81eb01f2003c0334021999e368c10e8d80800f083c01c806080030b240008573032604a42f285e708ee001c14a4001859200840e08001013e0aec13881248003027c02681e705d6030410f8065045e0002032ce431b8a04c471f4021814a0aec13082710592008403281eb00cf031c18c4065809a0bac0e680ad018242847d7812b00ce01940a687471d2607cc0e481128043027c15d826104e20b240108147054a0494175c573032611dc1214125824a02b2152c1eb001e03e2010c2bb04c209c416482950b82064c18081eb00410a562c680390c59099622c8162849f34fc68781311a75087e5fd8c11026230520e4c1c9103620ec0988264821f083c08741e18ae604a20efc56b0bc606342c781e1049e0a9a06dc0ad0bee362404c806b1af2087406d877510be087c03741b987021a642d7415d8e8a) (ReplayFast.packedGroup 6 0x32146d0809b1dae1e5c3d181db07da1774017840c80031c7c01c8033009a00041a08575000a090a01ec7fd0fde1dd401dc85501ba08940d74001801600440198039008604bc38f868f000205840d5809903f613746fc8ce10eda04740704033889e002a017c7ef10aa06ba014c011025e35aa013c011025e369a011c011025e1a8200fc71f0252013476784b5036615442f4820d03f607dc0d5801f04d20704177874e803f00e42f385e51d9e062c0934019803e006430f401f8016004409780190bae1c7c01181290bce063402382df08a202bc00f820f0916010c013810f00d60b24779868f01be423412240278022083c2e8801e8047004409780190bae15ac2b9801f041e122c43c401982d6004400582f5003e1b4411f862f04a20c8c097871f008606bc42f87d10046006469f40238016010c973401981520632005c02700e2055c0178033005200440138019041e174401d81c109163bcc347802f0a12002c097870900461ca2017c0190466002c013816b0b020b1469b80b9007601ac18740298022142400588270991008e7b088848033009c82581890016009c03880190da2008c24580650b01008e01382c9005200bc46d829704c623cc01186a8805f0044343812f004e1a3c15080991b2a00ba014c01100161a1c097802705921c2428885d11de61a3c39488850ee6062415081d3013201ac014403b841e174408740198022009c038816b1cb234dc41a820f0eea1744087806b00320264014c01d01c100660088e591052032c00592dd0022009c26482c9230220ac2d9849103120b7428a8045054203bc2f9832880170064005802700e21244354813b02a200cc1648189008a027c01185d1021a00ec233402380220de4158801d041e36ea00cc00b004e01c40198233004606dc03e8581064602e430e80270592031c0198023036e0c6400c81fb001601c401486f70276122c1d485d1021a3bcc08a841524e1008e00880330016009c0388687025e175c17b87c11d7605440c4803d040a06a401f820f0ba2043407b8022807f322476b8d62807b0044005802700e200a437b80330d0e04bc24886a902a2031c052809f03d60c641f2803d00320c24012810d06f2083c15f8e3280530044019800b004e01c40e58686801714640b58029001600cc0248235004e00fc063851904f2467c18c8d3704be083c2458ef28093002c06381bb0632097c014800b018e01342f38033004e1b4401f851903161bf4024814f1a6e083c2e840498a320b3201fc0c703c206ec05a4033a096009a005c027209600a4063804d0066179c076800b02b500ce0148027031e04a2005c0110a12002c28e882b0fde00a42fb8099082200fa005c029001608d4013848b0da20784888400b80220124063802903760c6401385e30066122c0d98e591052032c029800b04660b2498682671de5014e3dd87a70991002e28c80290bc60124063804d0bce03b40b580110052146407e8d37013207ec16f803f00c2002a024c5d1004d00a60d18279009a068c23a8011018e02640d180290a12396441588350fde1dd410a80110132132413682e717d20fa469e403f8022396441a8775042a1452014c2d1004f00440138029007e01242658cb523fe20d43ba805302a6026410a4053802200a40248519003e009c265803f0276287c3dd4049802200a41248026807f00fc0328026807f00a40139385007e20dc024402980b2009c014805d0276014a02cc03f106e009c03380538952009c02980110952009c02c808300510166408803f08b21492029c0730501009e2c38011004e01242849207105616cc00f84c90e1a00fc02980ef01fe145479b90090d1e439402c8aa30a5d016625c83a90f7e0d9410182c109b61b7a029c011004e007c264870d0f7e00fc20f84fd0a02014c1b282d50d1e1af435f82c10a2a2c8c109818908960aec14d83a9049a058a029c011004e014c0248509240e20b43fa88290f6a14bc36584e302160acc3478585048e09ac1444053804e0124008804d0a12107c0778aa30bbd009e02985df007e01a422c881100a6161c02c84c9009a0acc03b82eb04aa009c0628c0f094101de2c382b3007e01a422c881100a6016413684c9181a37e4250800125161452034c0530b0e04ec0b8852e80b31efc19e9049042217dc34785df106e18bc159806d0401014e008858700a6135440880270476084c42684c880a7004401f85870f7e014c19e90490a4a12e4347845903b2084c01340538022161c26987bf007e1324136870900a6009c062823b24c214b422c83a901de0ddc1ee8183038e02c2029c0110a2249cc363928b0d5a0ddc34782c10e52221444087fb033e014c206404b80220fac046403f8096025c008804b025e00fc28c824904161d5a025c011009600fc28c80690c41012e01f833d0e1a12e4270808900b218bc14680910db6165c15c832300ee012c043806b00e60212025c01107d6012c046c0bb020e446a025c0110b0e14bc0ba801d22a6012a042c811008101de008803f010a0cf425c84e101120a3415c832300b216642cb86db012218bc2fb870d209204ec03b8525007200d41f1806b010e186c13d90010361021e37d801d06bd01de01f84ab09aa20440d3807702b604b404380650df5021e008825d175e1452042c03f0a5214ac01a881080ef))) (q (ReplayFast.packedGroup 6 0xee0d88010806f41640054035a48e002a019cfcb001500c62058010805f104c008402d8a1a0042015c509002100a615a800a804f0abc005402380022f22010c3270015007e197800a80370cac005401986a2002a00bc001148900560008a30800f00044f540038006001422c816b0c4a00140038459002e043c00183a902d603f4245927101d20b0c433801502ee05ec2a881e10409005600580110002001c00b86d1000a11640878003075205ac07e848b24e203a4161886702061d5439e80150032010c0f8813f07761adc41180af01be1dac3b880cb105e3c9400d4017801600440008005075211640038003002a006401c8043050a396441a882f0eea216406f80af02d6004439e8d3308a2102c00b401980d6033c02084af02d61d5464f81dd0e910056002800308b205ac6344003800a1164001800b008605ac6874003800a0264003845903ea07ac0058001002200e4021816b002a01ac0878003050a154c6998d3b17de2fac6768cff0a12396489e836b005a101498a8187105220d404087970f4605cc946810501e204d484c80e6802b002c021801501c20d3c3b54007800a0f4422c8019000d006e72c8a3e8033000400580110b42010c2e882850a12395c41788590036102c0b58d32800f001422c8019003e001c1a4814518d1007e00580010022168402185d1050a2f4c63b8509227a09fc0d6822918e1006600580110002026400285a1008611641d485d109ae0a142848e57227a01e4417885900a205a431784ff07fa02e44618142800b001441b8156802b002c0008011008601e451f4005800a055c00a90cd1a6e006445f852520920cf418d88508033002c2688043056a046200ac011000200140ab801514720de400c80711489006600582b5047a129c0c040158002002c956849101fe00ac52281ab064e08e2006c02105361bc2002c00b1a6e0cbc05c800b00860652000c00b00221c7c0978043000200cc0268005007237045fc8198800b00440058033009a00640008043025e1c7c00a8dc117f23b3c11a801f001a0b8c002401f8022002c000801500861c7c0978dc1006601345fc8ecf046a0f840d980c9050e32bc6e18d7702764b6a00ac011001600cc00c81cb00860054064801f004601c409d84c7145e0e8c4f04023801600044eb401f8016004400c8015006a2044019804d039600040218519025e1c7c6e58255145209240388bbe802b00440058033009a00640008043025e1c7c22c8dcb17f63b3c11a8dc700da00160eb8033003d00060088015025e00140fd81f5000200640e58027006200a40a78023250a4c5451484591c65009e0088005013204bc2a940238016004400281eb03f602640008043025e009c0a780230d1e13743b6803a802b004400281fb013200040978015029e00bc7f48022805f002c008800503f6017c00a814f05ca00640009285005e278c0b8801e805f002c0088005025e026428882c6802b002c0088005025e026428882c70022002c00281fb025e07ac67e85d700be007c0458238800b00440058019002a00cc0d580ef025e00140218071005e006c42e87850fd200dc0eb800b006609bc00f40378016004409780430036215c00c81cb000220440188037001a11641d481c507bd00de0058fbd145d00be008800b003201c400a8033035603bc00281cb000216840178031001a28bc0bc82b51f7e28a2018c0110016006409780b9065e334c03180c908b2388a017c011001604bc00a8005006601b400f80b9065e334c0318e2e803f002c00c80710086034c09d875b13d100560198278800b07dc0f680010066001400f80150062061401f8573005d00c60fb8d66805f07b40fb8001000a007c01980150f2e1e8c01f85590ad600dc01e8d471aca31ac6b081db006200ba01fc0110f361f0c3cb87a3009a1c7c1218bf517be026c05b4037800207b40fb8005003e00cc2b5803d1b461e5c3d1803703b500f6008807b013602cc304825318b900de0058011006e15a40218511025e14cc29b87070bba06bc42a8f270e52011471f4015802200cc0d5871f0d2e1a6c2df8675030a15a401b809b002a1e5c2b585730f4618fc37181db005f14cc29b8044803f00040f681f7000a00cc0d5802f006e15a438f81850f2e007c3d18629068a1abc03f801503b615ac2b985330a6e19c4022865e805f00cc02681f70e3e06cc5f8802f1ada0a0c21f80c7096d00be0fb81ed1a9218bc112816d00c6328a00fc011000207b40fb800500661e5c3d1801f07de0fb420381db18e9007e0058011000207b40fb8005006606ac0218511003e31d401e82e6803f00443cd87c30f2e1e8c019804d03ee07b438f81b30a2204bc018809b003e214c42a885d1e4e1dcc01781db016e14c429985370e0e17742b58729008a392c608803e808b00443cf881f0f3a1f643cd884b03720de4036869e805f0044019804d0e3e06cc2888bf51a922fdc5f9801502de15a42b585731b4a36ac39087c5005e36a401fc283087e031c282402f80161e7c40f879d0fb21e5c1b5814102be14e40dc867b077e0edc1de88170556039409c401f8016004404d80310f3e207c3ce87d90f2e1e8c0f68001008604bc0d7801b0c5e05040af85a10abe076c00f85731b5606e4104810100b6015c6ba82291955001600580110066010c288812f1abe) (q (ReplayFast.packedGroup 5 0x400880070156013406880130646046c11385f709721384005802702760014145804b15d9002e083801d003200cc3e387c9014613a427980cb0fde4664067802e800f004c00780030002419c0058013003a3d7c12d833d08960aec18e870d0e9217dc27080ef0d1e18bc0ce806f0552214c42a885d0206032c2d98785006a4b740038a368017000400b8001000605f4005801320920cf4108832d0dba1af434281ed03f6080c160829d01fa18142cb80c9097a148c006400b8002005400f801d0016006c009832d0002336c147829b1b6207f408e82671886036c0ff4015803a006c00a8012803f007400d8013003e00560ea8014803f00742de401b82fa05ec2de400b803a002c0be817b01ea1cfa005c0010016005e13490488017000c00e82db0026002c1698015800208446e28bfb02ba3622009c1170001002600080130005001e0168486800700040018007002a05ac0ab8047041e412c00440158276001a004c001001200e436e8e5b105e216441585b3099a00ac00e8937002a0164156802903de22fc2fe81890a4228dc01282f31e4601d40cd8435039e06fc05783d721ea0a7c0188be4802b000400486dd064609f417c802905761baa003c0010006396c41a87d102d6412c003802900920c8c13582cf0001001e0278e5b1052032c02b89e88007000c00a8029000e04ec010816b0576345a003c015007e001c4f240158002001c001907b002a2bea003c01b000d0056000800320f61c34591815702d628f40ee801f2321000e0008015043205ac825800300020c8c00e8029009200fc3e688b510b20282001c001001200744d98a3d020e4b7401b813300061e343c882ad008601ac08f811d0b6621642fe84290a4200940f48189033600b42428031037d00560008323000e00548258afa802b0c8c003803f13c9001e00e802700321f1c3e580cb0fea00542718057000e28f200ac84d000100160008005009a02ac11382110972138421f8647042d001e82580018002001c1078156800f000403980068007007405c8002800f0054115800100e2005c0b88045000e014409d401580021dac3b780cb0f263e1402b805300e2005a001c01f061d0006001801d004601ac00080df0ed6032c3ff805700760052011c05b00e200744088519000600040118029007e005402a803b007a20242d087d100820064259832300a20522011c003002e008c02b91190075016e00182df02ad002e09e800a809f013c00540599f6e002a02bc30300150006000860280a709bc00540518016000412c40499f62002a022c2390015010e48b800a8023469c008403f8492004201ec1bd0021) (ReplayFast.packedGroup 1 0x3800300020ab40148027001204ec4f440018002001c05580130646007400c87cd10b2028400040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37408 : (runProg 6 (evenMask 217) (s37408,get4 s37408 0) p37408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h23 h40 h64 h76 h78 h79 h84 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1143,(R Z5269 u79 79),Z1143,Z1143⟩,⟨Z1939,(R Z6578 u40 40),Z1939,Z1939⟩,⟨Z2751,(R (R Z7765 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,(R Z5475 u22 22),Z1360,Z1360⟩,⟨Z2175,(R (R Z7015 u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨(R u90 Z505 90),Z4469,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1547,Z5703,Z1547,Z1547⟩,⟨(R u109 Z2326 109),(R Z7332 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4612,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R (R Z7556 u40 40) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1162 23),(R Z5287 u79 79),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1979,(R Z6742 u40 40),Z1979,Z1979⟩,⟨Z2780,(R (R Z7802 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z282 78),(R Z4215 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1403,(R Z5496 u22 22),Z1403,Z1403⟩,⟨(R u43 Z2218 43),Z7073,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4513,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u78 Z1565 78),Z5723,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7362 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3165⟩,⟨⟨(R Z988 u87 87),Z4666,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1793 43),Z5812,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,(R (R Z7617 u64 64) u128 128),Z2628,Z2628⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,(R Z5307 u79 79),Z1242,Z1242⟩,⟨Z2026,(R Z6823 u40 40),Z2026,Z2026⟩,⟨Z2819,(R Z7838 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u23 Z320 23),(R Z4244 u79 79),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1446,Z5661,Z1446,Z1446⟩,⟨(R u43 Z2243 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u109 Z663 109),Z4538,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5744,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2509 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u84 Z1032 84),Z4724,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1858 u40 40),Z5841,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2666,(R Z7674 u40 40),Z2666,Z2666⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1337 90),(R Z5457 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2087,(R Z6917 u16 16),Z2087,Z2087⟩,Z2869⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4346 u22 22),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1503,Z5682,Z1503,Z1503⟩,⟨(R Z2294 u76 76),(R Z7279 u40 40),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3052⟩,⟨⟨(R Z747 u16 16),Z4570,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1673 u128 128),Z5765,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2526 49),(R Z7474 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3337⟩,⟨⟨(R Z1089 u87 87),(R Z5251 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1886,(R (R Z6098 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u49 Z2700 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1149 23),(R Z5273 u79 79),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1953,(R Z6606 u40 40),Z1953,Z1953⟩,⟨Z2764,Z7772,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,(R Z5479 u22 22),Z1383,Z1383⟩,⟨Z2179,(R Z7023 u40 40),Z2179,Z2179⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4474,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u90 Z1552 90),Z5710,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2331 45),(R (R Z7337 u16 16) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4626,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1770,Z5794,Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1167 23),(R Z5292 u79 79),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1988,(R Z6764 u16 16),Z1988,Z1988⟩,⟨Z2784,Z7809,Z2784,Z2784⟩⟩,⟨⟨Z292,(R Z4222 u79 79),Z292,Z292⟩,⟨Z1410,(R Z5501 u22 22),Z1410,Z1410⟩,⟨(R u43 Z2225 43),(R Z7101 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2978⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4518,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1575,Z5728,Z1575,Z1575⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z7367 u16 16),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1020 84),Z4680,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1815 107),Z5823,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2640,(R (R Z7631 u64 64) u128 128),Z2640,Z2640⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1267,(R Z5444 u22 22),Z1267,Z1267⟩,⟨Z2038,(R Z6850 u40 40),Z2038,Z2038⟩,⟨(R Z2836 u87 87),(R (R Z7845 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4322 u22 22),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5666,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2247 43),(R Z7159 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u78 Z702 78),Z4546,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1646 u16 16),Z5750,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2513 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R u84 Z1036 84),(R (R Z5213 u22 22) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1864,Z5850,Z1864,Z1864⟩,⟨(R u84 Z2670 84),Z7683,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3615⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R u90 Z1343 90),(R Z5461 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2098 u72 72),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2876⟩,⟨⟨(R u65 Z434 65),(R Z4351 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,Z5688,Z1513,Z1513⟩,⟨(R u45 Z2301 45),(R Z7295 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z819 78),Z4574,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1678,Z5770,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3378⟩,⟨⟨Z1122,(R Z5255 u79 79),Z1122,Z1122⟩,⟨Z1890,(R Z6278 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1154 23),(R Z5278 u79 79),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1966 u40 40),(R (R Z6686 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2772,(R Z7782 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4195 u22 22) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1389,(R Z5484 u22 22),Z1389,Z1389⟩,⟨(R Z2204 u110 110),(R (R Z7036 u64 64) u128 128),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z2947⟩,⟨⟨(R u107 Z554 107),Z4492,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5714,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2337 45),(R Z7344 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 Z926 90),Z4636,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1775,Z5799,Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1173 23),(R Z5296 u79 79),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z1994 u110 110),(R Z6772 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2790,(R (R Z7816 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u8 Z302 8),(R Z4232 u79 79),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1420,Z5653,Z1420,Z1420⟩,⟨(R u107 Z2230 107),(R (R Z7117 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2984⟩,⟨⟨(R u45 Z633 45),Z4524,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1583 23),Z5734,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2491 49),(R Z7379 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3183⟩,⟨⟨(R u84 Z1024 84),Z4696,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u107 Z1828 107),Z5828,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u20 20),(R (R Z7651 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1281 90),(R Z5448 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2048 u111 111),(R (R Z6868 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2847,(R (R Z7851 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z356 8),(R Z4328 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1468,Z5670,Z1468,Z1468⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7166 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u78 Z709 78),Z4557,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5756,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u84 Z1040 84),(R (R Z5217 u22 22) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1875,Z5858,Z1875,Z1875⟩,⟨(R u84 Z2674 84),(R (R Z7696 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3862,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u90 Z1348 90),(R Z5466 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6958 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2885⟩,⟨⟨(R u12 Z463 12),(R Z4355 u22 22),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1517,Z5693,Z1517,Z1517⟩,⟨(R u45 Z2309 45),(R (R Z7314 u16 16) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5775,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7492,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩,⟨⟨Z1128,(R Z5260 u79 79),Z1128,Z1128⟩,⟨(R u45 Z1904 45),(R (R Z6346 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2725 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1158 23),(R Z5282 u79 79),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1972,(R Z6715 u16 16),Z1972,Z1972⟩,⟨Z2776,(R (R Z7793 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z247,(R Z4210 u79 79),Z247,Z247⟩,⟨Z1393,(R Z5491 u22 22),Z1393,Z1393⟩,⟨(R u43 Z2213 43),(R Z7059 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2958⟩,⟨⟨(R u12 Z568 12),Z4500,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u78 Z1561 78),Z5719,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2435,(R (R Z7356 u16 16) u40 40),Z2435,Z2435⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z960 u20 20),Z4644,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1781,Z5805,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5301 u79 79),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R Z2018 u40 40),(R Z6777 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2808 u63 63),(R (R Z7829 u64 64) u128 128),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4236 u79 79),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u90 Z1440 90),Z5657,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R Z639 u14 14),Z4528,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1599,Z5739,Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R Z7388 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u84 Z1028 84),Z4704,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1841,Z5833,Z1841,Z1841⟩,⟨Z2662,Z7664,Z2662,Z2662⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1287 90),(R Z5452 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2080,(R (R Z6883 u64 64) u128 128),Z2080,Z2080⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4332 u22 22),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1477,Z5676,Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z7184 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z4562,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1656,Z5761,Z1656,Z1656⟩,⟨Z2522,Z7463,Z2522,Z2522⟩,Z3325⟩,⟨⟨(R u23 Z1057 23),(R Z5247 u79 79),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1881,Z5866,Z1881,Z1881⟩,⟨(R u49 Z2687 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3868,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1355 90),(R Z5470 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6984,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u78 Z492 78),(R Z4359 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5698,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2322 109),(R Z7323 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4600,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z5780,Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3412⟩,⟨⟨Z1136,(R Z5264 u79 79),Z1136,Z1136⟩,⟨(R u109 Z1924 109),(R Z6470 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2736,(R Z7755 u40 40),Z2736,Z2736⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1145,(R Z5270 u79 79),Z1145,Z1145⟩,⟨Z1943,(R (R Z6597 u64 64) u128 128),Z1943,Z1943⟩,⟨(R Z2756 u22 22),(R (R Z7767 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1362,(R Z5476 u22 22),Z1362,Z1362⟩,⟨Z2176,(R Z7016 u40 40),Z2176,Z2176⟩,(R u113 Z2924 113)⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R u78 Z1548 78),Z5705,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2327 109),(R Z7333 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3105⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4614,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1756,Z5790,Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1163 23),(R Z5288 u79 79),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1981,Z6743,Z1981,Z1981⟩,⟨Z2781,(R Z7804 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z283,(R Z4216 u79 79),Z283,Z283⟩,⟨Z1407,(R Z5497 u22 22),Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2973⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4514,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1572,Z5725,Z1572,Z1572⟩,⟨Z2479,(R Z7363 u16 16),Z2479,Z2479⟩,Z3167⟩,⟨⟨(R u84 Z1016 84),Z4668,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u43 Z1801 43),Z5814,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2633,(R (R (R Z7622 u40 40) u64 64) u128 128),Z2633,Z2633⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1245 84),(R Z5308 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2028,(R (R Z6828 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u127 Z2821 127),(R (R (R Z7839 u40 40) u64 64) u128 128),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4246 u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u84 Z1448 84),Z5663,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2244 43),(R Z7152 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2993⟩,⟨⟨(R u109 Z664 109),Z4540,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1625,Z5745,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u84 Z1033 84),(R (R Z5210 u22 22) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1859 u40 40),Z5844,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u84 Z2667 84),(R Z7675 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1340 90),(R Z5458 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2089,(R Z6920 u16 16),Z2089,Z2089⟩,Z2870⟩,⟨⟨(R u1 Z414 1),(R Z4348 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,Z5683,Z1506,Z1506⟩,⟨(R u45 Z2297 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3056⟩,⟨⟨(R Z748 u16 16),Z4571,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1674 u128 128),Z5766,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2528 49),(R Z7475 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩,⟨⟨(R Z1090 u87 87),(R Z5252 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1887,(R (R Z6166 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1151 23),(R Z5274 u79 79),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1962,(R (R Z6650 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2769,(R (R Z7775 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3934,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1384,(R Z5481 u22 22),Z1384,Z1384⟩,⟨Z2201,(R Z7024 u40 40),Z2201,Z2201⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4476,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u78 Z1553 78),Z5711,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2332 45),(R Z7340 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u84 Z922 84),Z4628,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1771,Z5796,Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7583,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1168 23),(R Z5293 u79 79),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z1990 u110 110),(R Z6767 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2785,(R (R Z7811 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z293 78),(R Z4224 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1411,(R Z5503 u22 22),Z1411,Z1411⟩,⟨(R u107 Z2226 107),(R (R Z7106 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4520,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u23 Z1577 23),Z5729,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z7368 u16 16),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1021 84),Z4684,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1818 107),Z5824,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,(R (R Z7632 u64 64) u128 128),Z2645,Z2645⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1276 u26 26),(R Z5445 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2043 u111 111),(R (R Z6855 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2840,(R (R Z7847 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4323 u22 22),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u84 Z1457 84),Z5667,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2248 43),(R Z7160 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z703 78),Z4548,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1647 u64 64),Z5753,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2514 113),Z7432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R u84 Z1037 84),(R (R Z5214 u22 22) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1869,Z5853,Z1869,Z1869⟩,⟨Z2671,(R (R Z7684 u64 64) u128 128),Z2671,Z2671⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u90 Z1344 90),(R Z5462 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2099 u72 72),(R Z6940 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2878⟩,⟨⟨(R u65 Z440 65),(R Z4352 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1514,Z5689,Z1514,Z1514⟩,⟨(R u45 Z2303 45),(R Z7298 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4576,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5771,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩,⟨⟨Z1124,(R Z5256 u79 79),Z1124,Z1124⟩,⟨(R u45 Z1892 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z7735 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1155 23),(R Z5279 u79 79),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1967 u40 40),(R (R Z6697 u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2773,(R Z7785 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4196 u22 22) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,(R Z5485 u22 22),Z1390,Z1390⟩,⟨(R Z2206 u110 110),(R Z7053 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z2949⟩,⟨⟨(R u107 Z558 107),Z4494,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1558 90),Z5715,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7345 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u90 Z927 90),Z4638,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1778,Z5800,Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z7599 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,(R Z5298 u79 79),Z1201,Z1201⟩,⟨(R Z1995 u110 110),(R (R Z6773 u16 16) u40 40),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u23 Z2791 23),(R Z7819 u40 40),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R Z4233 u79 79),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u12 Z1423 12),Z5654,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2232 107),(R (R Z7127 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u45 Z634 45),Z4525,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,Z5735,Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1025 84),Z4698,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,Z5829,Z1833,Z1833⟩,⟨(R Z2654 u20 20),(R (R Z7659 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1283 90),(R Z5449 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2076,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2076,Z2076⟩,⟨Z2853,(R (R Z7852 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z359 8),(R Z4329 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1471,Z5673,Z1471,Z1471⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7169 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z711 78),Z4558,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5757,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z7444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩,⟨⟨(R u84 Z1041 84),(R (R Z5218 u22 22) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1876,Z5860,Z1876,Z1876⟩,⟨Z2675,Z7697,Z2675,Z2675⟩,Z3620⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3863,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u90 Z1349 90),(R Z5467 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6965 u40 40),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u12 Z474 12),(R Z4356 u22 22),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1519,Z5694,Z1519,Z1519⟩,⟨(R u45 Z2310 45),(R Z7320 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5776,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7493,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3397⟩,⟨⟨Z1131,(R Z5261 u79 79),Z1131,Z1131⟩,⟨(R u45 Z1905 45),(R (R Z6445 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),(R Z7742 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1159 23),(R Z5283 u79 79),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1973,(R Z6725 u40 40),Z1973,Z1973⟩,⟨Z2777,(R (R Z7795 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z251 8),(R Z4212 u79 79),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1397,(R Z5492 u22 22),Z1397,Z1397⟩,⟨(R u43 Z2214 43),(R Z7060 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2960⟩,⟨⟨(R u12 Z573 12),Z4505,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5720,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7358 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z970 84),Z4652,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1782,Z5808,Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z7607,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),(R Z5303 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2020 u40 40),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u127 Z2815 127),(R (R Z7831 u64 64) u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4238 u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5658,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2240 107),(R Z7139 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4532,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1602 127),Z5740,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2506 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u84 Z1029 84),Z4710,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1847,Z5835,Z1847,Z1847⟩,⟨(R u84 Z2663 84),(R Z7667 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1306,(R Z5454 u22 22),Z1306,Z1306⟩,⟨Z2081,(R Z6885 u16 16),Z2081,Z2081⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4334 u22 22),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1489,Z5677,Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4564,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1657,Z5762,Z1657,Z1657⟩,⟨(R u49 Z2523 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩,⟨⟨(R Z1067 u22 22),(R Z5248 u79 79),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1882,Z5869,Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z7705,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3641⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u90 Z1356 90),(R Z5471 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4360 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5699,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2323 109),(R Z7324 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1746,Z5781,Z1746,Z1746⟩,⟨(R u113 Z2557 113),Z7531,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3418⟩,⟨⟨Z1137,(R Z5265 u79 79),Z1137,Z1137⟩,⟨(R u109 Z1925 109),(R (R Z6490 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,(R Z7757 u40 40),Z2742,Z2742⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R Z5271 u79 79),Z1146,Z1146⟩,⟨Z1949,(R (R Z6598 u64 64) u128 128),Z1949,Z1949⟩,⟨(R Z2757 u22 22),(R (R Z7768 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1368,(R Z5477 u22 22),Z1368,Z1368⟩,⟨Z2177,(R (R Z7021 u64 64) u128 128),Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4471,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u90 Z1550 90),Z5708,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7334 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4616,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1768,Z5792,Z1768,Z1768⟩,⟨(R u49 Z2578 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1164 23),(R Z5289 u79 79),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1982,Z6744,Z1982,Z1982⟩,⟨Z2782,(R (R (R Z7807 u40 40) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u78 Z290 78),(R Z4218 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1408,(R Z5499 u22 22),Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R Z7089 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2975⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4515,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1573,Z5726,Z1573,Z1573⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R Z7364 u16 16) u40 40),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,Z3176⟩,⟨⟨(R u84 Z1018 84),Z4674,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u43 Z1802 43),Z5817,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2634,(R (R Z7626 u64 64) u128 128),Z2634,Z2634⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5310 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2029,(R (R Z6838 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u127 Z2827 127),(R (R (R Z7841 u40 40) u64 64) u128 128),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4248 u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5664,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2245 43),(R (R Z7157 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2999⟩,⟨⟨(R u78 Z698 78),Z4542,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1627,Z5747,Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z7415,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u84 Z1034 84),(R (R Z5211 u22 22) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1862 u40 40),Z5847,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2668,(R (R (R Z7677 u40 40) u64 64) u128 128),Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1341 90),(R Z5459 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2092,(R Z6924 u16 16),Z2092,Z2092⟩,Z2872⟩,⟨⟨(R u1 Z417 1),(R Z4349 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1507,Z5684,Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3061⟩,⟨⟨(R Z749 u16 16),Z4572,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1675 u128 128),Z5768,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2529 49),(R Z7477 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩,⟨⟨(R Z1091 u87 87),(R Z5253 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1888,(R Z6266 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R (R (R Z7722 u40 40) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1152 23),(R Z5275 u79 79),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z1964 u40 40),(R Z6659 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2770,(R Z7776 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4193 u22 22) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1385,(R Z5482 u22 22),Z1385,Z1385⟩,⟨(R Z2202 u110 110),(R (R (R Z7026 u40 40) u64 64) u128 128),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2942⟩,⟨⟨(R u43 Z525 43),Z4484,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u78 Z1555 78),Z5712,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2334 45),(R Z7341 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4630,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1772,Z5797,Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z7584,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1171 23),(R Z5294 u79 79),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R Z1991 u110 110),(R Z6770 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2786,Z7812,Z2786,Z2786⟩⟩,⟨⟨(R Z296 u72 72),(R Z4226 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R Z5504 u22 22),Z1413,Z1413⟩,⟨(R u107 Z2228 107),Z7110,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z618,Z4521,Z618,Z618⟩,⟨Z1578,Z5730,Z1578,Z1578⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1022 84),Z4688,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1819 107),Z5825,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u20 20),(R (R Z7642 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3553⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R Z1278 u26 26),(R Z5446 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2044 u111 111),(R (R Z6862 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2841,(R (R Z7848 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4324 u22 22),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1466,Z5668,Z1466,Z1466⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7161 u40 40),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u78 Z705 78),Z4554,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5754,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R u84 Z1038 84),(R (R Z5215 u22 22) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1870,Z5854,Z1870,Z1870⟩,⟨(R u84 Z2672 84),(R (R Z7686 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3617⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3860,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u90 Z1345 90),(R Z5464 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R Z2100 u72 72),(R (R Z6945 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2879⟩,⟨⟨Z455,(R Z4353 u22 22),Z455,Z455⟩,⟨Z1515,Z5690,Z1515,Z1515⟩,⟨(R u45 Z2306 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z830,Z4580,Z830,Z830⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5772,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3393⟩,⟨⟨Z1125,(R Z5258 u79 79),Z1125,Z1125⟩,⟨(R u45 Z1898 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),Z7738,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1156 23),(R Z5280 u79 79),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z1969 u40 40),(R (R Z6698 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2774,(R (R (R Z7786 u40 40) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),(R Z4206 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1391,(R Z5488 u22 22),Z1391,Z1391⟩,⟨(R u43 Z2211 43),(R Z7056 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2952⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4496,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u78 Z1559 78),Z5717,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7353 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z936,Z4640,Z936,Z936⟩,⟨Z1779,Z5802,Z1779,Z1779⟩,⟨(R u113 Z2605 113),Z7600,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5299 u79 79),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z1996,(R Z6775 u16 16),Z1996,Z1996⟩,⟨(R u23 Z2794 23),(R (R (R Z7822 u40 40) u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4234 u79 79),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u12 Z1432 12),Z5655,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2233 107),Z7129,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2986⟩,⟨⟨(R u45 Z637 45),Z4526,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u23 Z1586 23),Z5736,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2496 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3189⟩,⟨⟨(R u84 Z1026 84),Z4700,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1837,Z5830,Z1837,Z1837⟩,⟨Z2659,Z7662,Z2659,Z2659⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1284 90),(R Z5450 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2077,(R (R Z6877 u64 64) u128 128),Z2077,Z2077⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u8 Z365 8),(R Z4330 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1472,Z5674,Z1472,Z1472⟩,⟨(R u107 Z2269 107),(R (R Z7171 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4559,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1653,Z5758,Z1653,Z1653⟩,⟨(R u113 Z2519 113),(R Z7455 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3321⟩,⟨⟨Z1042,(R (R Z5219 u22 22) u79 79),Z1042,Z1042⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,⟨Z2681,Z7700,Z2681,Z2681⟩,Z3632⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3864,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1353 90),(R Z5468 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2890 u128 128)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4357 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1523,Z5695,Z1523,Z1523⟩,⟨(R u45 Z2311 45),(R Z7321 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3094⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4594,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5777,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3399⟩,⟨⟨Z1133,(R Z5262 u79 79),Z1133,Z1133⟩,⟨Z1913,(R (R Z6446 u64 64) u128 128),Z1913,Z1913⟩,⟨Z2731,(R (R Z7747 u64 64) u128 128),Z2731,Z2731⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1160 23),(R Z5285 u79 79),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1975,(R (R Z6730 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2778,(R (R Z7796 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4213 u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1398,(R Z5494 u22 22),Z1398,Z1398⟩,⟨(R u43 Z2216 43),(R Z7066 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2963⟩,⟨⟨(R u12 Z579 12),Z4507,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u90 Z1563 90),Z5721,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7359 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u84 Z971 84),Z4656,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1784,Z5809,Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z7608,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1238 84),(R Z5304 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2021 u40 40),(R (R Z6792 u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2816,(R (R Z7832 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4240 u79 79),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u90 Z1443 90),Z5659,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7144 u64 64) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4534,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u127 Z1605 127),Z5741,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2507 113),(R Z7393 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u84 Z1030 84),Z4712,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1851,Z5839,Z1851,Z1851⟩,⟨(R u84 Z2664 84),(R (R Z7672 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1334 90),(R Z5455 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2083,(R Z6895 u40 40),Z2083,Z2083⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4338 u22 22),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1490,Z5678,Z1490,Z1490⟩,⟨(R u107 Z2274 107),(R (R Z7264 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R (R u78 Z723 78) u110 110),Z4568,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z7468 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨Z1076,(R Z5249 u79 79),Z1076,Z1076⟩,⟨Z1884,(R (R Z6026 u64 64) u128 128),Z1884,Z1884⟩,⟨(R u49 Z2694 49),Z7707,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1358 90),(R Z5473 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7003 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z503 78),(R Z4361 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5700,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2324 109),(R Z7328 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1748,Z5783,Z1748,Z1748⟩,⟨(R u113 Z2558 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3432⟩,⟨⟨Z1140,(R Z5266 u79 79),Z1140,Z1140⟩,⟨(R u109 Z1930 109),(R (R Z6565 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,(R (R (R Z7758 u40 40) u64 64) u128 128),Z2745,Z2745⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1147,(R Z5272 u79 79),Z1147,Z1147⟩,⟨Z1950,(R (R Z6599 u64 64) u128 128),Z1950,Z1950⟩,⟨Z2762,Z7771,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z5478 u22 22),Z1371,Z1371⟩,⟨Z2178,(R Z7022 u40 40),Z2178,Z2178⟩,(R u113 Z2930 113)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4472,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5709,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2330 45),(R Z7335 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4624,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1769,Z5793,Z1769,Z1769⟩,⟨(R u49 Z2579 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1166 23),(R Z5290 u79 79),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1985,(R (R Z6747 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2783,Z7808,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z291 78),(R Z4220 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1409,(R Z5500 u22 22),Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R (R Z7094 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u12 Z589 12),Z4516,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u23 Z1574 23),Z5727,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z7365 u16 16),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,Z3178⟩,⟨⟨(R u84 Z1019 84),Z4676,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1807,Z5821,Z1807,Z1807⟩,⟨Z2639,(R (R Z7629 u64 64) u128 128),Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R Z5443 u22 22),Z1254,Z1254⟩,⟨Z2032,(R (R Z6847 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u127 Z2830 127),(R (R (R Z7842 u40 40) u64 64) u128 128),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4321 u22 22),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1452 90),Z5665,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7158 u40 40),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u78 Z699 78),Z4544,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1630,Z5748,Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R Z7417 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u84 Z1035 84),(R (R Z5212 u22 22) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1863 u40 40),Z5848,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u84 Z2669 84),(R (R Z7681 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1342 90),(R Z5460 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2097 u72 72),(R Z6929 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2873⟩,⟨⟨Z429,(R Z4350 u22 22),Z429,Z429⟩,⟨Z1510,Z5685,Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3067⟩,⟨⟨Z750,Z4573,Z750,Z750⟩,⟨(R Z1677 u128 128),Z5769,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2531 49),(R (R (R Z7478 u40 40) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3375⟩,⟨⟨(R Z1094 u87 87),(R Z5254 u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1889,(R (R Z6270 u16 16) u40 40),Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1153 23),(R Z5277 u79 79),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z1965 u40 40),(R Z6667 u40 40),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2771,(R (R Z7781 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4194 u22 22) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1387,(R Z5483 u22 22),Z1387,Z1387⟩,⟨(R Z2203 u110 110),(R (R Z7033 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z2946⟩,⟨⟨(R u43 Z531 43),Z4488,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1556 90),Z5713,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2335 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4632,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1774,Z5798,Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1172 23),(R Z5295 u79 79),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z1993 u110 110),(R Z6771 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2787,(R (R Z7814 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4228 u79 79),Z300,Z300⟩,⟨(R u12 Z1419 12),(R Z5506 u22 22),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2229 107),(R Z7112 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2983⟩,⟨⟨(R u45 Z631 45),Z4522,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1580 23),Z5732,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2490 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1023 84),Z4694,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u107 Z1827 107),Z5826,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u20 20),Z7648,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨(R Z1279 u26 26),(R Z5447 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2046 u111 111),(R Z6863 u40 40),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2844,(R (R Z7850 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z354 8),(R Z4326 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1467,Z5669,Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z708 78),Z4556,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5755,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z7436,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5216 u22 22) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1874,Z5855,Z1874,Z1874⟩,⟨(R u84 Z2673 84),(R (R Z7687 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3861,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u90 Z1346 90),(R Z5465 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2101 u72 72),(R Z6953 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2882⟩,⟨⟨Z459,(R Z4354 u22 22),Z459,Z459⟩,⟨Z1516,Z5691,Z1516,Z1516⟩,⟨(R u45 Z2308 45),(R Z7308 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3076⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4582,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5774,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3394⟩,⟨⟨Z1127,(R Z5259 u79 79),Z1127,Z1127⟩,⟨(R u45 Z1899 45),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),Z7739,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1157 23),(R Z5281 u79 79),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1970,(R (R Z6706 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2775,(R (R Z7790 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z239 65),(R Z4208 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R Z5489 u22 22),Z1392,Z1392⟩,⟨(R u43 Z2212 43),(R Z7058 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2957⟩,⟨⟨(R u12 Z567 12),Z4498,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1560,Z5718,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7354 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u23 Z954 23),Z4642,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1780,Z5803,Z1780,Z1780⟩,⟨(R u113 Z2613 113),Z7601,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1210 23),(R Z5300 u79 79),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R Z2017 u40 40),(R Z6776 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u23 Z2797 23),Z7825,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4235 u79 79),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5656,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2234 107),(R Z7131 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u45 Z638 45),Z4527,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u23 Z1589 23),Z5738,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2499 49),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3191⟩,⟨⟨(R u84 Z1027 84),Z4702,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1840,Z5832,Z1840,Z1840⟩,⟨(R u84 Z2661 84),Z7663,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1286 90),(R Z5451 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2078,(R (R Z6880 u64 64) u128 128),Z2078,Z2078⟩,(R Z2863 u40 40)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4331 u22 22),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1473,Z5675,Z1473,Z1473⟩,⟨(R u107 Z2270 107),(R (R Z7172 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4560,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1654,Z5759,Z1654,Z1654⟩,⟨(R u113 Z2521 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3323⟩,⟨⟨(R u23 Z1056 23),(R (R Z5220 u22 22) u79 79),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1880,Z5864,Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z7701,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3866,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1354 90),(R Z5469 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6981 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4358 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5696,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2312 45),(R Z7322 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z5779,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7506 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3410⟩,⟨⟨Z1134,(R Z5263 u79 79),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R (R Z6447 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R (R Z7753 u64 64) u128 128),Z2734,Z2734⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1161 23),(R Z5286 u79 79),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1976,(R Z6732 u16 16),Z1976,Z1976⟩,⟨Z2779,Z7798,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z281 78),(R Z4214 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1399,(R Z5495 u22 22),Z1399,Z1399⟩,⟨(R u43 Z2217 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u12 Z585 12),Z4508,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5722,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3158⟩,⟨⟨(R u84 Z972 84),Z4664,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u43 Z1789 43),Z5811,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7611 u64 64) u128 128),Z2626,Z2626⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1240 84),(R Z5305 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2025,(R (R Z6817 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u127 Z2818 127),(R (R (R Z7836 u40 40) u64 64) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4242 u79 79),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u84 Z1444 84),Z5660,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2242,Z7150,Z2242,Z2242⟩,(R u90 Z2991 90)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4536,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 Z1611 127),Z5743,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2508 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u84 Z1031 84),Z4716,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,Z5840,Z1853,Z1853⟩,⟨Z2665,(R Z7673 u40 40),Z2665,Z2665⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1336 90),(R Z5456 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2086,(R (R Z6900 u64 64) u128 128),Z2086,Z2086⟩,Z2867⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4340 u22 22),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1492,Z5681,Z1492,Z1492⟩,⟨(R u107 Z2276 107),(R Z7266 u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z746 u16 16),Z4569,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1672,Z5764,Z1672,Z1672⟩,⟨(R u49 Z2525 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩,⟨⟨Z1077,(R Z5250 u79 79),Z1077,Z1077⟩,⟨Z1885,(R Z6078 u40 40),Z1885,Z1885⟩,⟨(R u49 Z2699 49),Z7708,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1359 90),(R Z5474 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2155,(R (R Z7008 u64 64) u128 128),Z2155,Z2155⟩,Z2916⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4363 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1546 90),Z5702,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u109 Z2325 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z883,Z4610,Z883,Z883⟩,⟨Z1754,Z5784,Z1754,Z1754⟩,⟨Z2574,(R (R Z7545 u64 64) u128 128),Z2574,Z2574⟩,Z3433⟩,⟨⟨Z1142,(R Z5268 u79 79),Z1142,Z1142⟩,⟨(R u109 Z1931 109),(R (R Z6567 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R (R Z7762 u64 64) u128 128),Z2748,Z2748⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37408 ok37408)
