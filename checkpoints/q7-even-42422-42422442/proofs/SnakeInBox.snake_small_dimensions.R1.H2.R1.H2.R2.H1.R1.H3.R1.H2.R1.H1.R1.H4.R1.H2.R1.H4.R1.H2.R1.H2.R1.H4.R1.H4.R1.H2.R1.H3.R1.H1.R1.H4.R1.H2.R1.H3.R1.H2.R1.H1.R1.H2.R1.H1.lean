import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 1153049059096592422) (lf 57349)) (node (lf 15100813457) (lf 7822176171160722800656) (lf 15100813457) (lf 15100813457)) (node (lf 1581247) (lf 8855446056262632734764) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 855758700152324104) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 954852740864573456) (lf 1062950679075455026) (lf 92918464454791)) (node (lf 128104984289417) (lf 7084306412609045069848) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974511) (lf 765693304540315668) (lf 1974511) (lf 1974511))) (node (node (lf 149534722342920) (lf 107213658980392) (lf 1153049061109858372) (lf 149534722342920)) (node (lf 1071961176731369614) (lf 8855193846986918133790) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855446076609906933904) (lf 116009483894820) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1693419988130267224) (lf 882802294725836848) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275853246472) (lf 1080969474624847936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015777091763) (lf 8264961092519480180776) (lf 105015777091763) (lf 105015777091763)) (node (lf 614427) (lf 1152999579059339272) (lf 614427) (lf 614427)) (node (lf 3309861) (lf 1153014974101405732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3309923) (lf 114360618287146) (lf 1335443)) (node (lf 774711505958748292) (lf 7822239221555506102288) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223028284) (lf 8855301946572114755638) (lf 175926223028284) (lf 175926223028284)) (node (lf 66528037642313) (lf 1153049057083326472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 107764488110140) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 819738700165857304) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 8855446067257749012544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1657386792527921200) (lf 140749837598740) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14027202705) (lf 878304194132918326) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 8264961087021922041886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098997070630109380) (lf 1044951123033391140) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140753999085758) (lf 104465953980478) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 7969822190145161576596) (lf 131954482479180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 900812289551695912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818520) (lf 140748226887688) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211569) (lf 101166076100644) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 8560090987698906873904) (lf 11074183301)) (node (lf 15503646887) (lf 8855301925681393827856) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 8855446061760190873654) (lf 1663171) (lf 1663171)) (node (lf 1080992019110232232) (lf 765690006005432334) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1417355) (lf 878301993499017246) (lf 140753059119208) (lf 1417355)) (node (lf 11879686315) (lf 7822284261949826400280) (lf 11879686315) (lf 11879686315)) (node (lf 1495254456089550922) (lf 1008916275747618888) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 141303419314353) (lf 801730904363253796) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5704425491) (lf 864793387331960867) (lf 5704425491) (lf 5704425491)) (node (lf 8855301943827363070096) (lf 8855301933377975222302) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023641) (lf 1098994318964588586) (lf 2023641) (lf 2023641)) (node (lf 3326211) (lf 1044939577892864062) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 131952335061104) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 8264961094718503436332) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876131) (lf 6567788562548890320904) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 936856485638996004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 936853187909369904) (lf 11208417415)) (node (lf 92919941079177) (lf 1008885489422041104) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912860231) (lf 954865381221695546) (lf 6912860231) (lf 6912860231)) (node (lf 62129722466349) (lf 87970862825492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365067) (lf 1080953531370700830) (lf 140753058463804) (lf 87420906365067)) (node (lf 12819243151) (lf 8855364980474223640600) (lf 12819243151) (lf 12819243151)) (node (lf 1071971074416623758) (lf 950349690455752712) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443662549) (lf 1098969579281874982) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 102265521111098) (lf 3691241495) (lf 3691241495)) (node (lf 3422855189) (lf 8855446048566051340318) (lf 3422855189) (lf 3422855189)) (node (lf 6510288921) (lf 17181376595) (lf 6510288921) (lf 6510288921)) (node (lf 3522833) (lf 6272640672762163413028) (lf 3522833) (lf 3522833))) (node (node (lf 855771900802187414) (lf 6346391609265000529936) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4094124077) (lf 864785694508711980) (lf 4094124077) (lf 4094124077)) (node (lf 7047258149) (lf 8560081958509419560968) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 8560081975002093977638) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 936845490925207594) (lf 1106053)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 12819325111) (lf 7379535399074901999670) (lf 12819325111) (lf 12819325111)) (node (lf 16040927463) (lf 1071931485487333384) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111943) (lf 1080971122617221136) (lf 114361155158066) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 6862963498122637312024) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013061) (lf 927847081589702720) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911055) (lf 792714902304587796) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 878304193461829676) (lf 1071986467645800556) (lf 9731956873)) (node (lf 35737416605737) (lf 7084324430306089467934) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 14161477792) (lf 1728707) (lf 1728707)) (node (lf 17181868268) (lf 1071953479075741744) (lf 17181868268) (lf 17181868268))) (node (node (lf 101715631349911) (lf 109964249628744) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 7379535391378320605224) (lf 105015777091751) (lf 105015777091751)) (node (lf 1663131) (lf 738678308946083848) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 936845490522554404) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 140748897353770) (lf 2483101701)) (node (lf 1026915284114751620) (lf 7084387473004291375120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389089) (lf 7822320307239519846454) (lf 106115691389089) (lf 106115691389089)) (node (lf 108807751488355205487820872) (lf 792721504877281294) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2885804043) (lf 107212584878104) (lf 134152767569980) (lf 2885804043)) (node (lf 26941055131685) (lf 819738703118647320) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 954873077803089992) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 1044916484390223892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252850312) (lf 900827140072210486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953460909) (lf 7379535385880762466334) (lf 12953460909) (lf 12953460909)) (node (lf 729159) (lf 116009617293350) (lf 729159) (lf 729159)) (node (lf 2105537) (lf 130854233047150) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 1008919579315667022) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 954855485617045544) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345375905) (lf 6567779555349635563528) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391797) (lf 1098979475154960420) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1044936280431722544) (lf 1006706695)) (node (lf 26940786663461) (lf 7822320286348798918672) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 864793388137316410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 101164599705614) (lf 7315742763) (lf 7315742763))) (node (node (lf 1417349) (lf 878307491057238046) (lf 1044939574134423612) (lf 1417349)) (node (lf 15906218155) (lf 900803493458673688) (lf 15906218155) (lf 15906218155)) (node (lf 12322848423038629232654) (lf 116556286296140) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8892402629997261095088) (lf 114360216453156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268876947) (lf 900827140340645946) (lf 10268876947) (lf 10268876947)) (node (lf 7718002739) (lf 7822320294045380313118) (lf 7718002739) (lf 7718002739)) (node (lf 1728663) (lf 950367285326413872) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 140750643003460) (lf 3178761) (lf 3178761))) (node (node (lf 1319061) (lf 6346364587667236257808) (lf 1319061) (lf 1319061)) (node (lf 67624059232307) (lf 7379535393577343860780) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 936839991085285384) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 1098992669294493732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852209159) (lf 878288798419763216) (lf 936856486444302384) (lf 40133852209159)) (node (lf 128104984289447) (lf 6715326495137909162008) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 7822347331036307374138) (lf 15503794375) (lf 15503794375)) (node (lf 15906726061) (lf 1098966279941685268) (lf 15906726061) (lf 15906726061))) (node (node (lf 113810124972175) (lf 774711505823563816) (lf 140753461166140) (lf 113810124972175)) (node (lf 11476983951) (lf 954846691940007960) (lf 11476983951) (lf 11476983951)) (node (lf 114912858284177) (lf 950340894765252622) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121147507) (lf 101166479573034) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282175639) (lf 900825483422752832) (lf 12282175639) (lf 12282175639)) (node (lf 7852236837) (lf 6862963506918730334248) (lf 7852236837) (lf 7852236837)) (node (lf 15101272277) (lf 14161674300) (lf 15101272277) (lf 15101272277)) (node (lf 3473689) (lf 747687702123823140) (lf 3473689) (lf 3473689))) (node (node (lf 10805829785) (lf 7379409277394614468624) (lf 10805829785) (lf 10805829785)) (node (lf 35738356244535) (lf 927836086473424940) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564549) (lf 936846588155150344) (lf 7852564549) (lf 7852564549)) (node (lf 3539277) (lf 8560090982201348735014) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 801734196187250730) (lf 1597573)) (node (lf 1351843) (lf 7600833256674315042832) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 8264979114614571089974) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 8560145008904202862600) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 878288798956634136) (lf 1098976173398392882) (lf 110512261111941)) (node (lf 10994736881380184383522) (lf 7600833261072361553944) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119310502109321) (lf 105561169952832) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 801722101559345172) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015049) (lf 878307491996762156) (lf 1153052362329145452) (lf 97316511015049)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 127557510103144) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181868268) (lf 97867272781874) (lf 17181868268) (lf 17181868268))) (node (node (lf 101715094446217) (lf 1008916280780783688) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 8264979106917989695528) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 801728703729385480) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 1153018272636338212) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 1062963872678117418) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 8264979093723850162192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197695649) (lf 954863182198439990) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608430249) (lf 855771899660582926) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1400971) (lf 1080953530968047640) (lf 140750240546878) (lf 1400971)) (node (lf 59926403964965) (lf 7600896311467144855576) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214667) (lf 7822347338732888768584) (lf 5302214667) (lf 5302214667)) (node (lf 132507191877809) (lf 1153025968144105492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 954863187500105782) (lf 12013707411) (lf 12013707411)) (node (lf 11879653521) (lf 8264979101420431556638) (lf 11879653521) (lf 11879653521)) (node (lf 974931) (lf 116010826154026) (lf 974931) (lf 974931)) (node (lf 17248821441) (lf 107762877497404) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302683) (lf 1080980469741125716) (lf 1302683) (lf 1302683)) (node (lf 105565532897448) (lf 8265096200508301541416) (lf 105565532897448) (lf 105565532897448)) (node (lf 140752589553824) (lf 7231862342004387381256) (lf 140752589553824) (lf 140752589553824)) (node (lf 3408183) (lf 114360215633956) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 855780690384879664) (lf 4764852231)) (node (lf 57727649128487) (lf 1008885487811264528) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276696404162) (lf 8855301948771138011194) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726091) (lf 1062927584633257998) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270731) (lf 107212987531294) (lf 1098986069003108412) (lf 43431850270731)) (node (lf 1062946280693907620) (lf 8855337958876459368472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858300559) (lf 8265096221399022469198) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 140748495519780) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295441557) (lf 927848738104918074) (lf 14295441557) (lf 14295441557)) (node (lf 837769598262853778) (lf 954849988058906654) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108004269683425430) (lf 1098994319367241776) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3326217) (lf 134154378543220) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 7379382255796850196496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550665754) (lf 8855274919476792344620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 765686707470549000) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 8781713118765142343716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 878304191582781456) (lf 1098992670099800112) (lf 40134926016521)) (node (lf 101716705222821) (lf 711652309108768792) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152620) (lf 738671706776043540) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892706443) (lf 837761900606865448) (lf 1062963874020294718) (lf 13892706443)) (node (lf 16040419471) (lf 6346436652957855711262) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353737) (lf 1098994317085540366) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023655) (lf 1044928582776586282) (lf 2023655) (lf 2023655))) (node (node (lf 12282224791) (lf 927847087293972544) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460931465236) (lf 7600833269868454576168) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 15101272217) (lf 116012436930622) (lf 15101272217) (lf 15101272217)) (node (lf 3408159) (lf 1153012775078117412) (lf 3408159) (lf 3408159))) (node (node (lf 88521357598865) (lf 8264852992934283558928) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691405495) (lf 94566053675052) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443580645) (lf 855785093397463048) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 140749837746214) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 114361558712362) (lf 1597575)) (node (lf 1351717) (lf 774698308798349328) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 864791189114060854) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1062963870396416008) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 878301993096364056) (lf 1153025970157371442) (lf 110512261243017)) (node (lf 11611234443) (lf 774702706844860440) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 927847084408291392) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722695729) (lf 1153019371074240532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879456905) (lf 954870334929666092) (lf 11879456905) (lf 11879456905)) (node (lf 62125695639569) (lf 7084369466302363254814) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771141) (lf 950356289404665892) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577847487) (lf 1062947379332612146) (lf 16577847487) (lf 16577847487))) (node (node (lf 119309428072601) (lf 116559171977292) (lf 119309428072601) (lf 119309428072601)) (node (lf 135801968418983) (lf 7600923341861002149928) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 114359947821064) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 936846590034198564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 8781713122063677227050) (lf 13221568645)) (node (lf 11342766215) (lf 864770298393133072) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 8265069186607118663734) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 6272631653468280750094) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 756694358199435294) (lf 129756332228716) (lf 13624270987)) (node (lf 59927477755949) (lf 837753101628162072) (lf 59927477755949) (lf 59927477755949)) (node (lf 1053955576127045770) (lf 8265096218100487585864) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419347153) (lf 140751448211476) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 1080963977066709046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 864777994974527518) (lf 106114751766673) (lf 106114751766673)) (node (lf 974871) (lf 116012436766762) (lf 974871) (lf 974871)) (node (lf 3219847) (lf 130852622024764) (lf 3219847) (lf 3219847))) (node (node (lf 10671579283) (lf 1080987066810892384) (lf 10671579283) (lf 10671579283)) (node (lf 105565532782744) (lf 6863008545114027376684) (lf 105565532782744) (lf 105565532782744)) (node (lf 1892581) (lf 9002749773083725561864) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 1098968476816998436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 1062946276330930224) (lf 13355786375)) (node (lf 57727112224777) (lf 8265096187314162008080) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 7822320309438543102010) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 747685509006147604) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 1008893184392323102) (lf 130855843250236) (lf 9961593089371192508422)) (node (lf 16040468651) (lf 1080947480969445400) (lf 16040468651) (lf 16040468651)) (node (lf 131405532717199) (lf 8855446078252865290324) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131123) (lf 91270203015206) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 8929061901273685835922) (lf 8265069173412979130398) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901717) (lf 116011631575108) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 140753058922600) (lf 3408145) (lf 3408145))) (node (node (lf 88521357582479) (lf 8264825971336519286800) (lf 88521357582479) (lf 88521357582479)) (node (lf 102816283967642) (lf 7600923344060025405484) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (node (lf 3375433) (lf 765703200144965670) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605869319544422404) (lf 900827137522073616) (lf 9003074054247129382960) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 8855148807692109463576) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527523827993837576) (lf 1008908579166224442) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13503521126143666995278) (lf 9002749779680795328532) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892837519) (lf 107213658619944) (lf 8781713133058793504830) (lf 13892837519)) (node (lf 16040583311) (lf 7379454321087469649950) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898670280) (lf 950357387842568212) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1693419988264583272) (lf 801737501433020464) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261021641035644936) (lf 954868679756505152) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578662) (lf 774711502937882664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 17181573203) (lf 1007709) (lf 1007709)) (node (lf 3522847) (lf 765702100633337892) (lf 3522847) (lf 3522847))) (node (node (lf 10805780625) (lf 6715371526736136437776) (lf 10805780625) (lf 10805780625)) (node (lf 12953575607) (lf 927836089292013612) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 1062950676256882696) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 140748628918310) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 6567833617236861780010) (lf 90119)) (node (lf 15101075617) (lf 8264898028930557345808) (lf 15101075617) (lf 15101075617)) (node (lf 12953575583) (lf 1008900882584829996) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 114358336585736) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 954870333050617872) (lf 1098979476094484530) (lf 110510650499207)) (node (lf 128105521160329) (lf 7600815246673852039192) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 936842190913880084) (lf 16175194319) (lf 16175194319))) (node (node (lf 149536802742286) (lf 819749701120606252) (lf 1062977069367787624) (lf 149536802742286)) (node (lf 1071961176731336846) (lf 756691606870229022) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1080987069898621072) (lf 116009886548010) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8255332411) (lf 114361021759536) (lf 8255332411) (lf 8255332411))) (node (node (lf 88520954929301) (lf 1080971125838446656) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957927) (lf 8855256902879259574312) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 828743704423596040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326245) (lf 6567833613938326896676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1044928579018129450) (lf 1597587)) (node (lf 1026915284316102818) (lf 8264961079325340647440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047702576) (lf 864791192066850870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642281) (lf 936830095883141134) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767399558) (lf 900809545872900120) (lf 13960151100) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 7822239225953552613400) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 1008911877701107776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192107241) (lf 855765297222090772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97317584773257) (lf 864791194952532022) (lf 97317584773257) (lf 97317584773257)) (node (lf 11216124835161333661712) (lf 8855256897381701435422) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 972894631594852500) (lf 1062965521542905892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16510730430) (lf 13960151200) (lf 16510730430) (lf 16510730430))) (node (node (lf 7969822186296669536392) (lf 10939727948) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 7600959370658021179432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441489) (lf 6125057697579801018376) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244337) (lf 114361558663204) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 101166881407024) (lf 13221666949)) (node (lf 15503515783) (lf 864770301345923088) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 1008906380142968886) (lf 1613893) (lf 1613893)) (node (lf 1080992018976014504) (lf 8707628892800135020558) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187973) (lf 837759151492251678) (lf 140753327554668) (lf 1187973)) (node (lf 130304007577771) (lf 8265006119719660945432) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495254456089550916) (lf 1080973869785677896) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 132506789224625) (lf 101166076919844) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677893637) (lf 864793393975787578) (lf 1677893637) (lf 1677893637)) (node (lf 1466419) (lf 864777997927317534) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 140751649718314) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 140750240350270) (lf 3350935) (lf 3350935))) (node (node (lf 10805797013) (lf 131954482544752) (lf 10805797013) (lf 10805797013)) (node (lf 67624193466427) (lf 8855256905078282829868) (lf 67624193466427) (lf 67624193466427)) (node (lf 1925351) (lf 828753600028393480) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 1044949473765949476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 734170311808974864) (lf 8560145030894435418160) (lf 13356032135)) (node (lf 128104447402149) (lf 1080943083460100112) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181895) (lf 1008908577555447866) (lf 5302181895) (lf 5302181895)) (node (lf 13429734148749317144620) (lf 114359947919380) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87420906365063) (lf 1080971123556745246) (lf 1071986461069115452) (lf 87420906365063)) (node (lf 16040583345) (lf 927825094175735832) (lf 16040583345) (lf 16040583345)) (node (lf 1071970524325265550) (lf 950352988990685192) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443547861) (lf 140748629737510) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 107214866939962) (lf 10268893331) (lf 10268893331)) (node (lf 7852154917) (lf 1008893186003435550) (lf 7852154917) (lf 7852154917)) (node (lf 8120901705) (lf 17181597880) (lf 8120901705) (lf 8120901705)) (node (lf 3375385) (lf 6494001601647080685604) (lf 3375385) (lf 3375385))) (node (node (lf 855771900802187406) (lf 6715326490739862650896) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362575917) (lf 900814488574951468) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 8707655911099364409352) (lf 7852630117) (lf 7852630117)) (node (lf 3391821) (lf 1153018272770555942) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8707655929791062081578) (lf 1138821)) (node (lf 319523) (lf 6862963493724590800912) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 837769591349788726) (lf 12819325087) (lf 12819325087)) (node (lf 16577798375) (lf 1098953083654209544) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 89619862323216) (lf 1044932977064640562) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 7084324427007554584600) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 954868679756578880) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958119) (lf 936845489448812564) (lf 1958119) (lf 1958119))) (node (node (lf 10805715087) (lf 864785690750451747) (lf 140753327751276) (lf 10805715087)) (node (lf 26941055115281) (lf 7379472335485979164702) (lf 26941055115281) (lf 26941055115281)) (node (lf 1990867) (lf 14161281084) (lf 1990867) (lf 1990867)) (node (lf 2097396) (lf 1098975076840013872) (lf 2097396) (lf 2097396))) (node (node (lf 101715094462601) (lf 927851485340483656) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 837761894768394280) (lf 105015777091735) (lf 105015777091735)) (node (lf 14094516378) (lf 747685508200841224) (lf 14094516378) (lf 14094516378)) (node (lf 3309863) (lf 8560081973902582349860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 1153025969620500522) (lf 4630585349)) (node (lf 1368103) (lf 7379535378184181071888) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 8265042165009354391606) (lf 141300197744825) (lf 141300197744825)) (node (lf 108807456308923179341512744) (lf 801728704132038670) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9814001136677396004875) (lf 927848735823216664) (lf 17181376572) (lf 9814001136677396004875)) (node (lf 33538393350187) (lf 7084387477402337886232) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 1008916274136842312) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074449) (lf 1062930883168141332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 100066497495094) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 837756397210255390) (lf 11879686289) (lf 11879686289)) (node (lf 974937) (lf 116012436733990) (lf 974937) (lf 974937)) (node (lf 17248952545) (lf 134152767930484) (lf 17248952545) (lf 17248952545))) (node (node (lf 2080595987) (lf 113262784872526) (lf 2080595987) (lf 2080595987)) (node (lf 101717107875993) (lf 1008898681950797864) (lf 101717107875993) (lf 101717107875993)) (node (lf 140752589619408) (lf 828752500516749320) (lf 140752589619408) (lf 140752589619408)) (node (lf 3506485) (lf 140749837729828) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1062950678941237296) (lf 2617319431)) (node (lf 22542605918217) (lf 8265042144118633463824) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 7600923351756606799930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 114361558482958) (lf 7449960491) (lf 7449960491))) (node (node (lf 94567664795780) (lf 900809546275553310) (lf 140750239547452) (lf 94567664795780)) (node (lf 11879686309) (lf 7600959361861928157208) (lf 11879686309) (lf 11879686309)) (node (lf 12322920488879339945998) (lf 1080987063388209228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 1044925284241702948) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235091) (lf 102265520750650) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816619585683) (lf 8265042151815214858270) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023623) (lf 116012436815920) (lf 2023623) (lf 2023623)) (node (lf 3211529) (lf 127557308776552) (lf 3211529) (lf 3211529))) (node (node (lf 10738679956) (lf 6715299469142098378768) (lf 10738679956) (lf 10738679956)) (node (lf 34638576115755) (lf 7600896322462261133356) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 140751448342564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 819744752043212816) (lf 1044949474571255856) (lf 13745036271621)) (node (lf 101716168335497) (lf 6862900447727854010392) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 8265069188806141919290) (lf 13490512007) (lf 13490512007)) (node (lf 16175177957) (lf 140748226986004) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892722831) (lf 878296496611885096) (lf 140753863868476) (lf 13892722831)) (node (lf 16040419495) (lf 8855446045267516456984) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353743) (lf 950352989393338382) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 93469226270762) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 900827140743299136) (lf 10671546515) (lf 10671546515)) (node (lf 7852236821) (lf 7084324435803647606824) (lf 7852236821) (lf 7852236821)) (node (lf 14564368585) (lf 129756532932668) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 7010510435711887654948) (lf 3490073) (lf 3490073))) (node (node (lf 10805829777) (lf 711647911062257680) (lf 10805829777) (lf 10805829777)) (node (lf 35738356244511) (lf 954857684640301100) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852564517) (lf 8560090965708674318344) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 101166210318374) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 8560090984400371990570) (lf 1138823)) (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 8855274924974350483510) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 936856483759947784) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001391241) (lf 774708756306296856) (lf 140749434224690) (lf 92919001391241)) (node (lf 10994736873683535806474) (lf 7822194189957278826520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 7822347334334842257472) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 7010564470111323176980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059465) (lf 900827139401121836) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695672337) (lf 8855211861385427648542) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 134154579869812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001711) (lf 855781796473192498) (lf 17249001711) (lf 17249001711))) (node (node (lf 119309428007061) (lf 1080973874818842696) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642841255) (lf 8855274917277769089064) (lf 105015642841255) (lf 105015642841255)) (node (lf 794719) (lf 101165808287752) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 828760198977306660) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122437) (lf 3244397) (lf 1071971071932874794) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 8855274904083629555728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231119008) (lf 1008906378532192310) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388457) (lf 114359947870222) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1663115) (lf 1080971123154092056) (lf 114362364133444) (lf 1663115)) (node (lf 59927477723179) (lf 7822257240352062128152) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772278987) (lf 8265069196502723313736) (lf 15772278987) (lf 15772278987)) (node (lf 141303419347177) (lf 936856484565254164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403111059) (lf 954870335600754742) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 8855274911780210950174) (lf 16174686377) (lf 16174686377)) (node (lf 778311) (lf 116009885728810) (lf 778311) (lf 778311)) (node (lf 3162371) (lf 13959954492) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 1080980471888609364) (lf 1269907) (lf 1269907)) (node (lf 105565532897432) (lf 8855392010868080934952) (lf 105565532897432) (lf 105565532897432)) (node (lf 1153045214162190496) (lf 936838891573641224) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424567) (lf 1044925280483246116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 882802288551755824) (lf 9597689991)) (node (lf 57727112241161) (lf 79172890886160) (lf 57727112241161) (lf 57727112241161)) (node (lf 954873085387358340) (lf 864793391090106426) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726059) (lf 140747018305550) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204103) (lf 927848736225869854) (lf 140750642249788) (lf 17043571204103)) (node (lf 11879669927) (lf 900803496411463704) (lf 11879669927) (lf 11879669927)) (node (lf 131405666967751) (lf 8855446074954330406990) (lf 131405666967751) (lf 131405666967751)) (node (lf 1108019665060905138) (lf 792724804620124198) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117108257235077) (lf 954865381221548067) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376620322978) (lf 1008893184392658974) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 116010422599730) (lf 1777753) (lf 1777753)) (node (lf 3391755) (lf 17181573280) (lf 3391755) (lf 3391755))) (node (node (lf 10551960982613777399822) (lf 684626313297985552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 104466155454634) (lf 837764096744439852) (lf 104466155454634) (lf 104466155454634)) (node (lf 1990819) (lf 936842190108573704) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 9003074047650059616292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926082057) (lf 864780748316999696) (lf 140751448440880) (lf 40134926082057)) (node (lf 97318121808009) (lf 7600770210677578252312) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 8855392020763685584954) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 7010501419716539875348) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 1071971073275052094) (lf 10671480967)) (node (lf 12819161231) (lf 6715371534432717832222) (lf 12819161231) (lf 12819161231)) (node (lf 123709085524113) (lf 950349691261059092) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023607) (lf 1062942981286101034) (lf 2023607) (lf 2023607))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 1387172460931350548) (lf 7822194198753371848744) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 14564270233) (lf 116012436979780) (lf 14564270233) (lf 14564270233)) (node (lf 3440927) (lf 6494019616045590200356) (lf 3440927) (lf 3440927))) (node (node (lf 106113677910169) (lf 8855148803294062952464) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 7822347323339725979692) (lf 12953575611) (lf 12953575611)) (node (lf 15638241477) (lf 882806691161735176) (lf 15638241477) (lf 15638241477)) (node (lf 3490127) (lf 855775192826740774) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1044936280029069354) (lf 1204363)) (node (lf 3020234789) (lf 6863008529720864587792) (lf 3020234789) (lf 3020234789)) (node (lf 35738356260913) (lf 7600923349557583544374) (lf 35738356260913) (lf 35738356260913)) (node (lf 66528037642343) (lf 1071971069651173384) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6198790635083801870468) (lf 837759151089598488) (lf 140751448457266) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 6863008534118911098904) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 8265096213702441074752) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657386792662171752) (lf 101165002358804) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14026940553) (lf 1008900885470511148) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446929) (lf 7379517371482252951582) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 950357388916310052) (lf 119311307415701) (lf 119311307415701)) (node (lf 17181884654) (lf 1098976176351641650) (lf 17181884654) (lf 17181884654))) (node (node (lf 119309428007049) (lf 116561319460940) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322663) (lf 7822284270745919422504) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348696) (lf 1044923083607834632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 8560090981101837107236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3211631) (lf 1153051258388316202) (lf 1220741)) (node (lf 15503532199) (lf 7600923328666862616592) (lf 15503532199) (lf 15503532199)) (node (lf 614467) (lf 8265096208204882935862) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 738668408241160206) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 774708756708950046) (lf 130855843856494) (lf 13624500363)) (node (lf 59927477723173) (lf 7379562404179991855128) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285601153092) (lf 8855392028460266979400) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419347121) (lf 747687708834709540) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220629) (lf 1080971125167358006) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 7600923336363444011038) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038938879508502) (lf 1044951123436044330) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3227907) (lf 134151156957244) (lf 3227907) (lf 3227907))) (node (node (lf 10671579275) (lf 1080987068958376032) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 7084369473998944649260) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1153011673687425032) (lf 1925349) (lf 1925349)) (node (lf 3195197) (lf 140748494700580) (lf 3195197) (lf 3195197)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1071953475719888944) (lf 10134610055)) (node (lf 57727649128457) (lf 8855391997673941401616) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 1071986469458493610) (lf 792721505279934484) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9961593097067841052682) (lf 1008895937332641822) (lf 134154378182716) (lf 9961593097067841052682)) (node (lf 12819243175) (lf 83570937397272) (lf 12819243175) (lf 12819243175)) (node (lf 1071971074416656582) (lf 1008922872817385556) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679253) (lf 114360350670886) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 4094058533) (lf 8855364983772758523934) (lf 4094058533) (lf 4094058533)) (node (lf 5973385241) (lf 13960151123) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 1071986464424575084) (lf 3440913) (lf 3440913))) (node (node (lf 105014166282391) (lf 8855121781696298680336) (lf 105014166282391) (lf 105014166282391)) (node (lf 855786745484361882) (lf 7822284272944942678060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 792708305234821128) (lf 7315726437) (lf 7315726437)) (node (lf 3408201) (lf 8560054953404329705510) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869320014209030) (lf 89619861962768) (lf 1153051258790969392) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 711652312061558808) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098123534344) (lf 1080966173204283450) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175194347) (lf 1153011674492731412) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600770206283894702214) (lf 927848736896958504) (lf 1044949475913433156) (lf 7600770206283894702214)) (node (lf 855780697633505422) (lf 756691603917439006) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1008921229322158224) (lf 116008409333780) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583256) (lf 101166882226224) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578646) (lf 6863008542915004121128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 3178789) (lf 936842191987621924) (lf 3178789) (lf 3178789))) (node (node (lf 12953329817) (lf 6862945479326081286160) (lf 12953329817) (lf 12953329817)) (node (lf 106115691372703) (lf 8265096202707324796972) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676901) (lf 1071957875511640072) (lf 15906676901) (lf 15906676901)) (node (lf 3473749) (lf 8560145025396877279270) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 828759099868315690) (lf 548871)) (node (lf 123705863905425) (lf 8855193839290336739344) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325111) (lf 1080958476622889004) (lf 12819325111) (lf 12819325111)) (node (lf 7047274535) (lf 1044909887320457224) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325703) (lf 1008895936393117712) (lf 140749837844530) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 8264898033328603856920) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 8855337980866691924032) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943823) (lf 8707628896098669903892) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225005488064806920) (lf 878301994438541356) (lf 1071984268622545000) (lf 1225005488064806920)) (node (lf 1071961176328683662) (lf 6715389548831227346974) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 696403) (lf 116010289201200) (lf 696403) (lf 696403)) (node (lf 8255266875) (lf 1044931881311469616) (lf 8255266875) (lf 8255266875))) (node (node (lf 101715094462613) (lf 105564055994432) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 819747499211669544) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 666607515668217864) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 1062942977796046890) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 8855256889685120040976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028272) (lf 900819986133090358) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129453998121) (lf 738678309348737038) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399556) (lf 900827138058944536) (lf 127555697705020) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 8264961083723387158552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 1080969471739166784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 141303419363565) (lf 882786895388966932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114909770817673) (lf 878307492667850806) (lf 114909770817673) (lf 114909770817673)) (node (lf 91882494649641645356941328) (lf 819742001653530654) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1098997070630109332) (lf 140751649669156) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105585) (lf 127555698163816) (lf 2105585) (lf 2105585))) (node (node (lf 7969822190145161576584) (lf 13087211596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361651826838) (lf 7822320299542938452008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622460577) (lf 6272631650169745866760) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 1044936279626416164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 855785096081817648) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 900799095412162576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 1080963974181027894) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 792711603769704462) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021445) (lf 878304192522305566) (lf 140753461772398) (lf 11611021445)) (node (lf 11611234469) (lf 8855301930079440338968) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 1008922871206674508) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 90170691387428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46730922074117) (lf 878307492936286266) (lf 46730922074117) (lf 46730922074117)) (node (lf 3959873587) (lf 900806791993557022) (lf 3959873587) (lf 3959873587)) (node (lf 1728711) (lf 116010826203184) (lf 1728711) (lf 1728711)) (node (lf 3514795) (lf 114362363936836) (lf 3514795) (lf 3514795))) (node (node (lf 1319067) (lf 5829855753602429288464) (lf 1319067) (lf 1319067)) (node (lf 33539064487979) (lf 819749698234925100) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 747672308961034248) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 1062963872275464228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 878285499884830736) (lf 8707718983484380266544) (lf 7305658333200028598407)) (node (lf 101716705222823) (lf 6198817661073102192664) (lf 101716705222823) (lf 101716705222823)) (node (lf 98531217785703672605851654) (lf 1080966172667117626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429720636300764741676) (lf 1044923084413141012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956871) (lf 89620801847326) (lf 1099008059235991612) (lf 9731956871)) (node (lf 16040468623) (lf 8265096191712208519192) (lf 16040468623) (lf 16040468623)) (node (lf 123709085573321) (lf 950356287525617672) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 792727003643379754) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671562903) (lf 900825483422728227) (lf 10671562903) (lf 10671562903)) (node (lf 7852154901) (lf 1080950780041494558) (lf 7852154901) (lf 7852154901)) (node (lf 5973286937) (lf 116011227922492) (lf 5973286937) (lf 5973286937)) (node (lf 3408153) (lf 6567788577942053109796) (lf 3408153) (lf 3408153))) (node (node (lf 855771900802154638) (lf 6862900443329807499280) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1423172670715281452) (lf 8265042159511796252716) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7315693637) (lf 1153018270757289992) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 828760199111524390) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1153018273038991402) (lf 1204357)) (node (lf 352291) (lf 7084324422609508073488) (lf 352291) (lf 352291)) (node (lf 1564859) (lf 7600896327959819272246) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 140746615652360) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 107212048367632) (lf 1062947375842558002) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 7379472332187444281368) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 1008911876090331200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 8707655917696434176020) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 864785697394393132) (lf 1153051262549065832) (lf 11879456911)) (node (lf 62125695672361) (lf 774706002426953758) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728659) (lf 13959954515) (lf 1728659) (lf 1728659)) (node (lf 2097388) (lf 140749300826160) (lf 2097388) (lf 2097388))) (node (node (lf 88520954912905) (lf 954873085252239432) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505339063) (lf 7600896320263237877800) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 765699906710355976) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 8707655926492527198244) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 936856486041649194) (lf 2483200005)) (node (lf 10846928731713944436742) (lf 837748700628860944) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115288670369) (lf 8855337975369133785142) (lf 106115288670369) (lf 106115288670369)) (node (lf 108807751456828358694338600) (lf 101165808336910) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171595) (lf 1008895936929988632) (lf 114361961480254) (lf 1171595)) (node (lf 59926672416811) (lf 7379535382582227583000) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181279307) (lf 1080973869248512072) (lf 7181279307) (lf 7181279307)) (node (lf 132507192074417) (lf 1098959680723976212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 107214598144054) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 7600896314765679738910) (lf 16174686381) (lf 16174686381)) (node (lf 729111) (lf 950356289807319082) (lf 729111) (lf 729111)) (node (lf 17248821441) (lf 17181376672) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595979) (lf 1008922875703066708) (lf 2080595979) (lf 2080595979)) (node (lf 106115288604825) (lf 1080956277062467624) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709555343520) (lf 738665109706276872) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522869) (lf 855774093315112996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 1098979475960266800) (lf 4764803079)) (node (lf 57727112241189) (lf 900799098364952592) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 7822284280641524072506) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181262891) (lf 140749837549582) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 900827138461597726) (lf 114362363183164) (lf 1171471)) (node (lf 15906250925) (lf 7822320290746845429784) (lf 15906250925) (lf 15906250925)) (node (lf 12322920488879339913230) (lf 123153356161100) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 1062939682751217700) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 107214866579514) (lf 14295408787) (lf 14295408787)) (node (lf 133603213631667) (lf 8855337962174994251806) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 1044951123838697520) (lf 1630359) (lf 1630359)) (node (lf 3227913) (lf 129756332032108) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 6862873421732043227152) (lf 1302559) (lf 1302559)) (node (lf 67623924949035) (lf 7822257251347178405932) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 1153012773199069192) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 8707908128071660404772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 878301992559493136) (lf 1062963873080770608) (lf 22541666230281)) (node (lf 128105521160359) (lf 7084261376612771282968) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 8855364999165921312826) (lf 13893165191) (lf 13893165191)) (node (lf 16175177901) (lf 6567779561946705330196) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671480971) (lf 819747502097350696) (lf 936856487383826494) (lf 10671480971)) (node (lf 12819193999) (lf 1008889887468552216) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573265) (lf 950356287928270862) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023667) (lf 855777398426681386) (lf 2023667) (lf 2023667))) (node (node (lf 12282159251) (lf 105564055633984) (lf 12282159251) (lf 12282159251)) (node (lf 7852040213) (lf 7379472340983537303592) (lf 7852040213) (lf 7852040213)) (node (lf 14564368537) (lf 134154579509308) (lf 14564368537) (lf 14564368537)) (node (lf 3522841) (lf 936839992964333604) (lf 3522841) (lf 3522841))) (node (node (lf 12953329823) (lf 7600770206279531741200) (lf 12953329823) (lf 12953329823)) (node (lf 35738356211743) (lf 1008900880974053420) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778560549) (lf 9002812823478508863496) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 114361558679590) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1153019372550635562) (lf 1204359)) (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 837769594302578742) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 8560172030501967134728) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 8560145031993947045938) (lf 110511187435657)) (node (lf 10994736881380117200906) (lf 8264916047727113371672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668971721) (lf 8265069192104676802624) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856946225) (lf 936846588960456724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114909770817679) (lf 94568939356204) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737416572945) (lf 774706005379743774) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 17181597856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001663) (lf 114361155977266) (lf 17249001663) (lf 17249001663))) (node (node (lf 101715631349897) (lf 109962102505544) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642841239) (lf 7379562412976084877352) (lf 105015642841239) (lf 105015642841239)) (node (lf 778319) (lf 87970057519112) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 801730897652367396) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 140751448391722) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 837748703581650960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231053472) (lf 1080963973643862070) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108474212521) (lf 1062937482520002574) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403045515) (lf 89620399194136) (lf 140750643200068) (lf 10403045515)) (node (lf 33538393350181) (lf 8264979098121896673304) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 8855365006862502707272) (lf 13893197963) (lf 13893197963)) (node (lf 132507057856721) (lf 1062963871201722388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 837756400163045406) (lf 16174686353) (lf 16174686353)) (node (lf 974919) (lf 950363986388828202) (lf 974919) (lf 974919)) (node (lf 3187075) (lf 127554087092284) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 116559172272212) (lf 1269899) (lf 1269899)) (node (lf 101717040758936) (lf 8855446054063609479208) (lf 101717040758936) (lf 101717040758936)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 1062939679261163556) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 114361020940336) (lf 10134560903)) (node (lf 26940786647049) (lf 7822347307946563190800) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026930679425286276) (lf 900822185156345914) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 1153049057485979662) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 127557308317756) (lf 43432789811215)) (node (lf 12819243179) (lf 954846689524023320) (lf 12819243179) (lf 12819243179)) (node (lf 114912858267791) (lf 1008919574282502222) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 801732003874881574) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 954865386523361338) (lf 14295408773) (lf 14295408773)) (node (lf 1089971177395601554) (lf 1080950779504328734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288981) (lf 1098994319501459506) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 1062977066146562152) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777367054) (lf 7600743184681767469072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 104466155454618) (lf 7379562415175108132908) (lf 104466155454618) (lf 104466155454618)) (node (lf 1597603) (lf 8560054936911655288840) (lf 1597603) (lf 1597603)) (node (lf 3342661) (lf 1153051257985663012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 878307490117713936) (lf 8707908134668730171440) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 7822131139562495524888) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098123534404) (lf 954865383637680186) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13503521126143666995278) (lf 936838892378947604) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124955783) (lf 878307491728326696) (lf 8707908142365311565886) (lf 113810124955783)) (node (lf 16040583335) (lf 6862945487022662680606) (lf 16040583335) (lf 16040583335)) (node (lf 132505178546321) (lf 950352989795991572) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577781943) (lf 1071950180540858410) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 954868679756480547) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 1008925627771322520) (lf 1062965523690389572) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3473695) (lf 6567806592340562624548) (lf 3473695) (lf 3473695))) (node (node (lf 123705863954577) (lf 711647914015047696) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691405471) (lf 8265069181109560524844) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241445) (lf 114361558433800) (lf 15638241445) (lf 15638241445)) (node (lf 3539279) (lf 1044926379994873894) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1062950678538584106) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 7084369458605781860368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 7822284278442500816950) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642341) (lf 1098992667415445512) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379382255801213173892) (lf 878304192119652376) (lf 1153055656971763762) (lf 7379382255801213173892)) (node (lf 102815948431499) (lf 7084369463003828371480) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 8855392024062220468288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1657386792662171696) (lf 114361558532116) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11879587985) (lf 107213927415852) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132547092496) (lf 819741998700740638) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771093) (lf 116009483075620) (lf 134704738771093) (lf 134704738771093)) (node (lf 17181884606) (lf 140749435043890) (lf 17181884606) (lf 17181884606))) (node (node (lf 6789122479188201341064) (lf 123156241842252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348696) (lf 1062937482117349384) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506477) (lf 9002812838871671652388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1351813) (lf 3342703) (lf 801737494722134064) (lf 1351813)) (node (lf 100616656707719) (lf 7822284257551779889168) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 8855392018564662329398) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 936838891976294414) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187979) (lf 878296495940796446) (lf 134154378739828) (lf 1187979)) (node (lf 11068532865974057410602) (lf 864774696439644184) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1495245658989871172) (lf 954873080219074632) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 132507057660081) (lf 765702107344224292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677893651) (lf 100066497855542) (lf 1677893651) (lf 1677893651)) (node (lf 132503030800529) (lf 7822284265248361283614) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777875) (lf 1062965521945559082) (lf 1777875) (lf 1777875)) (node (lf 3252619) (lf 17181179964) (lf 3252619) (lf 3252619))) (node (node (lf 12550660251) (lf 123156242038880) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 819749695282135084) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990885) (lf 6272640657369000624136) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8560145024297365651492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1098975073886765104) (lf 11208351879)) (node (lf 97318121824421) (lf 954842293893496848) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 8855337977568157040698) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 801728704534691860) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067841052678) (lf 1008893184392585246) (lf 17181573180) (lf 9961593097067841052678)) (node (lf 11879637135) (lf 7822347312344609701912) (lf 11879637135) (lf 11879637135)) (node (lf 936862535504150670) (lf 1080980466855444564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131109) (lf 1044926383753330726) (lf 8121131109) (lf 8121131109))) (node (node (lf 3691192343) (lf 1080966176089964602) (lf 3691192343) (lf 3691192343)) (node (lf 4094058517) (lf 8265096195010743402526) (lf 4094058517) (lf 4094058517)) (node (lf 6510288969) (lf 129756533555308) (lf 6510288969) (lf 6510288969)) (node (lf 3457297) (lf 1099008062188847212) (lf 3457297) (lf 3457297))) (node (node (lf 105014166282383) (lf 684626316250775568) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575931) (lf 8265006130714777223212) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 7231916385199915925512) (lf 7852597349) (lf 7852597349)) (node (lf 3424585) (lf 828759099599880230) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605869320014209028) (lf 107212048007184) (lf 1153052358302613552) (lf 79791760605869320014209028)) (node (lf 101716705222793) (lf 6346436649659320827928) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101532535098123517960) (lf 900825483691229248) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175194343) (lf 6567788569145960087572) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 954870334661230632) (lf 1062963874422947908) (lf 1187857)) (node (lf 1071961176731369638) (lf 7600815249972386922526) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1080978823360086160) (lf 1044951121959649300) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13872496543863466164312) (lf 96767761154096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261056275853262868) (lf 1008911880586788928) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512780695877238806) (lf 7084369471799921393704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778315) (lf 639585917903945736) (lf 778315) (lf 778315)) (node (lf 3195173) (lf 8560054952304818077732) (lf 3195173) (lf 3195173))) (node (node (lf 15100813465) (lf 7084306408210998558736) (lf 15100813465) (lf 15100813465)) (node (lf 12953575607) (lf 8855392013067104190508) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 1098979473275912200) (lf 16443547845) (lf 16443547845)) (node (lf 3490133) (lf 936856485773213734) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 792726996932493354) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 756683910288834576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911309471) (lf 7084387493895012302902) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927719) (lf 1062924286098374664) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 1008913528579162128) (lf 855781789896507442) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 6715389545532692463640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 900825486644019264) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958123) (lf 1153014973027663892) (lf 1958123) (lf 1958123))) (node (node (lf 149536802742280) (lf 837764099630121004) (lf 140753059315816) (lf 149536802742280)) (node (lf 1450033) (lf 6862963501421172195358) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 116010423418930) (lf 1745107) (lf 1745107)) (node (lf 17248985325) (lf 1062946279820984368) (lf 17248985325) (lf 17248985325))) (node (node (lf 88520954929289) (lf 107215269593152) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669491) (lf 7084387486198430908456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 936830095480487944) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 792723698397610020) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1071950177185005610) (lf 1409359877)) (node (lf 1026913085091496068) (lf 819734305072136208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 175926223011888) (lf 7600959378354602573878) (lf 175926223011888) (lf 175926223011888)) (node (lf 66527500509225) (lf 765699907113009166) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 89620398833688) (lf 129754720993340) (lf 1138699)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 927851479636213832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192107217) (lf 114359141892116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844690577) (lf 900819991971561526) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879686313) (lf 7084387480700872769566) (lf 11879686313) (lf 11879686313)) (node (lf 1098995421161226388) (lf 950352991003951142) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105569) (lf 129754721419372) (lf 2105569) (lf 2105569))) (node (node (lf 7969822190145161560200) (lf 954876383787122766) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653868811560468630) (lf 8265042157312772997160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441441) (lf 6493992579054663139336) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375413) (lf 1062950678135930916) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3506545) (lf 114361558761520) (lf 1105927)) (node (lf 1384489) (lf 7600959357463881646096) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 7379562422871689527354) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742795) (lf 1153018271159943182) (lf 7315742795) (lf 7315742795))) (node (node (lf 1417361) (lf 864780749256523806) (lf 114361960480828) (lf 1417361)) (node (lf 130303739125925) (lf 864774699392434200) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339946054) (lf 1080980466318344268) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9445818464107210014896) (lf 882795697656070180) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5704458261) (lf 900822190994817082) (lf 5704458261) (lf 5704458261)) (node (lf 7717969971) (lf 7600959365160463040542) (lf 7717969971) (lf 7717969971)) (node (lf 2023635) (lf 116010288382000) (lf 2023635) (lf 2023635)) (node (lf 3547567) (lf 1062957274937262148) (lf 3547567) (lf 3547567))) (node (node (lf 1269909) (lf 6198790635077291409424) (lf 1269909) (lf 1269909)) (node (lf 33539064487963) (lf 7084387488397454164012) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892547) (lf 7010510420318724866056) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 1071971071530221604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 734173610343907344) (lf 8781505959779352690736) (lf 1122313)) (node (lf 97318121824393) (lf 6346391613663047041048) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 102262635069498) (lf 13893181639) (lf 13893181639)) (node (lf 16175177963) (lf 1062937482922655764) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671497359) (lf 107212987891742) (lf 140753326932028) (lf 10671497359)) (node (lf 12819194023) (lf 8855392002071987912728) (lf 12819194023) (lf 12819194023)) (node (lf 132505178595529) (lf 1044951121154342920) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 801734202898137130) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 900825489529700416) (lf 10268893319) (lf 10268893319)) (node (lf 4093943829) (lf 6715389554328785485864) (lf 4093943829) (lf 4093943829)) (node (lf 8120901657) (lf 116011630624828) (lf 8120901657) (lf 8120901657)) (node (lf 3424537) (lf 828753601907441700) (lf 3424537) (lf 3424537))) (node (node (lf 855771350710796430) (lf 7084261372214724771856) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 900814491527741484) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 801715504489578504) (lf 7315693605) (lf 7315693605)) (node (lf 3490125) (lf 801731997163995174) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 828760199379959850) (lf 1335429)) (node (lf 417827) (lf 774698305845559312) (lf 417827) (lf 417827)) (node (lf 12819325087) (lf 7822257256844736544822) (lf 12819325087) (lf 12819325087)) (node (lf 15638257831) (lf 936853185225015304) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 734173610880778264) (lf 1071954575231516722) (lf 110511187370117)) (node (lf 1400875) (lf 774702703892070424) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1080969471202000960) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958095) (lf 828760197903564820) (lf 1958095) (lf 1958095))) (node (node (lf 14026940559) (lf 864785690951942188) (lf 1153052362060709992) (lf 14026940559)) (node (lf 35737416605713) (lf 7822194193255813709854) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 14161674400) (lf 1744981) (lf 1744981)) (node (lf 1999084) (lf 101167016443954) (lf 1999084) (lf 1999084))) (node (node (lf 101715631349909) (lf 1008916278633300040) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 7822257249148155150376) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 792721504474628104) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 9002803831672416895012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 1044949474168602666) (lf 4630683653)) (node (lf 10847144912192706764834) (lf 7822257235954015617040) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197695665) (lf 900819989085880374) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404873) (lf 87970460172302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269899) (lf 1008913529116033048) (lf 1044939579503476798) (lf 1269899)) (node (lf 33538124898341) (lf 837753098675372056) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996939) (lf 109959216463944) (lf 5167996939) (lf 5167996939)) (node (lf 141303419363537) (lf 140747420958740) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 7822257243650597011486) (lf 12953460905) (lf 12953460905)) (node (lf 680007) (lf 950357389318963242) (lf 680007) (lf 680007)) (node (lf 17248952545) (lf 104464342564924) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959676955) (lf 1008922877850550356) (lf 3959676955) (lf 3959676955)) (node (lf 864792845495894168) (lf 92367030419496) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 140752589619360) (lf 7010501413119470108680) (lf 140752589619360) (lf 140752589619360)) (node (lf 3359031) (lf 882795691481989156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 140749837828144) (lf 2617368583)) (node (lf 26940786663433) (lf 954842291477512208) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 8265006138411358617658) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 114358739238926) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 89620801486878) (lf 1062957271447273532) (lf 17043571204107)) (node (lf 15906218149) (lf 8265042148516679974936) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967755) (lf 131949449314380) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 1098968479770247204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876933) (lf 927843788759089210) (lf 10268876933) (lf 10268876933)) (node (lf 133603213598867) (lf 900806794946347038) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023575) (lf 1062965522348212272) (lf 2023575) (lf 2023575)) (node (lf 3293449) (lf 130855843659886) (lf 3293449) (lf 3293449))) (node (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94902964506261946789871642) (lf 8264979109117012951084) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925283) (lf 828755799051681800) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 1153049058962374692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 837759150552727568) (lf 1071971072335527984) (lf 40133852274697)) (node (lf 128104447402121) (lf 7379409281792660979736) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 927843785873408058) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 828752501322055700) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 878301994170105896) (lf 1044949475510779966) (lf 113810124955787)) (node (lf 16040583339) (lf 1080947481506611224) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595473) (lf 116008006680590) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880247) (lf 114360619106346) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 107215269232704) (lf 10671546503) (lf 10671546503)) (node (lf 1387141673934684180) (lf 774711499985092648) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 15101272265) (lf 17181597756) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007))) (node (node (lf 15100813471) (lf 7822131135164449013776) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148511) (lf 1080958476085723180) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906709733) (lf 101164197052424) (lf 15906709733) (lf 15906709733)) (node (lf 3440975) (lf 1044936279760633894) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 101166478753834) (lf 1335431)) (node (lf 1466531) (lf 8855211853688846254096) (lf 1466531) (lf 1466531)) (node (lf 1564831) (lf 7379562420672666271798) (lf 1564831) (lf 1564831)) (node (lf 9076870068535266164902) (lf 1044949471886901256) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 819744752580083736) (lf 9002866889763781591090) (lf 110512261177481)) (node (lf 12550774955) (lf 8855211858086892765208) (lf 12550774955) (lf 12550774955)) (node (lf 119311039013001) (lf 8855365002464456196160) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856913457) (lf 9002812830075578630164) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715081) (lf 954857689941966892) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446953) (lf 6863008537417445982238) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 950352990869733412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936127) (lf 1044932980823097394) (lf 17248936127) (lf 17248936127))) (node (node (lf 119307817394313) (lf 109964249989192) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505322675) (lf 864783492532666408) (lf 135802505322675) (lf 135802505322675)) (node (lf 778271) (lf 855771899257929736) (lf 778271) (lf 778271)) (node (lf 3326251) (lf 7010564478907416199204) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 8707908131370195288106) (lf 11074084997)) (node (lf 12282306727) (lf 7379562399781945344016) (lf 12282306727) (lf 12282306727)) (node (lf 1597507) (lf 100063611813942) (lf 1597507) (lf 1597507)) (node (lf 132506789159081) (lf 140748226936846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 107212585238552) (lf 127557308973160) (lf 11476787339)) (node (lf 59926672416805) (lf 8855274908481676066840) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 927851482454802504) (lf 15772246155) (lf 15772246155)) (node (lf 132507057856689) (lf 1098992668220751892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013756563) (lf 1008913531129298998) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766697) (lf 7379562407478526738462) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 950367284923760682) (lf 581655) (lf 581655)) (node (lf 3195139) (lf 129753110380604) (lf 3195139) (lf 3195139))) (node (node (lf 1532059) (lf 116561319755860) (lf 1532059) (lf 1532059)) (node (lf 864792845495894168) (lf 1008898683561574440) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 1071946878650122276) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 1044931877553012784) (lf 11208302727)) (node (lf 57727649128485) (lf 927820696129224720) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 7600959380553625829434) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 738678309751390228) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 954870333990141982) (lf 129756331606076) (lf 43432789794827)) (node (lf 11879669903) (lf 1008889885857775640) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967695) (lf 1080977168320561230) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 101166211137574) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954846693886673028) (lf 954865381221621818) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089973376418857106) (lf 86869472280606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385289) (lf 14161477692) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 1099005863165591656) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572064459407374) (lf 7822104113566684741648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 104466155389082) (lf 864785691555921964) (lf 104466155389082) (lf 104466155389082)) (node (lf 8929278100447367282850) (lf 8707628889501600137224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 1153055656032239652) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 900809545336029200) (lf 1153049059767681072) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 8264852997332330070040) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460469257547055112) (lf 8855446063959214129210) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1648379043718709350) (lf 8560027921910960783380) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 13892706439) (lf 900827139132686376) (lf 8781695118660283990078) (lf 13892706439)) (node (lf 16040386703) (lf 7084306415907579953182) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353681) (lf 950356288330924052) (lf 132506252353681) (lf 132506252353681)) (node (lf 13872496543863466164312) (lf 140748898172970) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13745439023113) (lf 954868685058244672) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 8855211866882985787432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 129756533751916) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 828755800930730020) (lf 3490079) (lf 3490079))) (node (node (lf 123708011454623) (lf 6346436645261274316816) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 8855364991469339918380) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 1044936277747367944) (lf 16443613413) (lf 16443613413)) (node (lf 3375445) (lf 1062940778772791334) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 882798990016872490) (lf 1597579)) (node (lf 95119098552453) (lf 7379517363785671557136) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 8265006136212335362102) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500738633) (lf 140751448113160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454313395251101828) (lf 864780748853870616) (lf 104465953177660) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 7379517368183718068248) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 954868682172563520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657386792662138928) (lf 1098979474081218580) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14027071633) (lf 837769597188259894) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333661736) (lf 7822239229252087496734) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704470204565) (lf 116012436717604) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181819070) (lf 12349341756) (lf 17181819070) (lf 17181819070))) (node (node (lf 7969714099905612644488) (lf 123158389325900) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818524) (lf 1098966279136378888) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178801) (lf 1153019372147982372) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1613957) (lf 3375473) (lf 936846590839504944) (lf 1613957)) (node (lf 12282290311) (lf 8265006115321614434320) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 954863184614424630) (lf 1630403) (lf 1630403)) (node (lf 1049465172316979368) (lf 8707601871202370748430) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11611021451) (lf 819744752982736926) (lf 17181573304) (lf 11611021451)) (node (lf 11068532865974057410596) (lf 7600923333064909127704) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1495254455082893380) (lf 8855446071655795523656) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 141303419314385) (lf 792723705108496420) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46730922074131) (lf 107214598504502) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607889) (lf 8265006123018195828766) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777863) (lf 1071972721200316458) (lf 1777863) (lf 1777863)) (node (lf 3293443) (lf 114361961283646) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 123158389522528) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 7822239236948668891180) (lf 34638710399019) (lf 34638710399019)) (node (lf 1876163) (lf 6494001586253917896712) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 1153025969217847332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 140749300006960) (lf 13355835527)) (node (lf 101716168335525) (lf 8855446040869469945872) (lf 101716168335525) (lf 101716168335525)) (node (lf 6912811079) (lf 900822188109135930) (lf 6912811079) (lf 6912811079)) (node (lf 62129722712141) (lf 101165808386068) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593097067773902854) (lf 1008913529518686238) (lf 1062977062656868412) (lf 9961593097067773902854)) (node (lf 16040468647) (lf 8265069170114444247064) (lf 16040468647) (lf 16040468647)) (node (lf 1071971074416656526) (lf 1080987063925211232) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131093) (lf 1062940782262845478) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080563219) (lf 1080971125435793466) (lf 2080563219) (lf 2080563219)) (node (lf 7852236851) (lf 8855392005370522796062) (lf 7852236851) (lf 7852236851)) (node (lf 8120967257) (lf 134154580066420) (lf 8120967257) (lf 8120967257)) (node (lf 3490065) (lf 140753461575790) (lf 3490065) (lf 3490065))) (node (node (lf 720663361889681550) (lf 6198817656675055681552) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738222026797) (lf 8855301941074556616748) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 936845488643506184) (lf 7047258181) (lf 7047258181)) (node (lf 3457353) (lf 792724797909237798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 84122371432583) (lf 927848735286345744) (lf 101167015624754) (lf 84122371432583)) (node (lf 128105521225897) (lf 6862945483724127797272) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614661) (lf 7600959383852160712768) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194319) (lf 6494019607249497178132) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 1008913530189774888) (lf 140751448604740) (lf 26939175854089)) (node (lf 1071953479747289230) (lf 8264898036627138740254) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080987069898670224) (lf 1062965520469164052) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1693419988264484952) (lf 855780696961564720) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261056275853262856) (lf 1008913531800387648) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512784544503480342) (lf 819747496258879528) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 680011) (lf 936826796945555464) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 8707628904894762926116) (lf 3227941) (lf 3227941))) (node (node (lf 12953329809) (lf 7379454313390888255504) (lf 12953329809) (lf 12953329809)) (node (lf 12953575583) (lf 954857687056285740) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 140749837500424) (lf 16443547813) (lf 16443547813)) (node (lf 3539285) (lf 1044949473900167206) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p38062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194c05882c905490d1e1a3877c9c27085c36883991c2609123c4c2170f11475632591d0a30315048c051d181520a4a8dac3990aa1464e00291b52325473e8db877aa39b085c36783548fa7202c3e951cb8e6a1dea8e4c2170b7a0d528e3c4690949469630585d6a3470c9c338516f85820a928a6c6931bd11e3e349878ea22f11ac0124e1d887214442254e1b842e00541aa4e13802a0d626f4c6450cc520de41b8e1c9b9315ac2a84837800a20dc6d94d878bde18ea41bc3691c05018e0318244905f010c8b74829909620a2411c1c1037e009240fc86110991cce39980068e6f1cdc00347bb82fe1d1e3a3876c8f1f1914301878e844f0844113478f8cc616dc417885b1035089e2fa82268e8717ec365c211044d116602f8550869310f422c434790ba1e82117c5ff04530844111400584521b2c0028211068e374c70183c51bd21e3c6fa42299bea1d0c36580050776084411785ff0452003402091af1b0e1eec6f4422f8e861b2c00282111c3a08bc6f48e030f1e0dac6e9881f1b0d08be13c8e170bba097c6e486050e86091c365800504220d241a283651b0e010411485fb0c0238647098439103e374c324822f0b6e1e1c42e881c903f445c36580050776084405882a48e871b2c0028211058a374c3a18de91bea380c3c7c3bb077e383c1c0835306a21b3c0988e1d06d6361a3c4c131235d1d0e1628dd30d9600141e28e028e731d0c41b473590b61e12365c20b1b921b2c12f8df48d9708341a38dd28bc708442f1434787ca1e243658e1c800b084400283470bc70a9c39c4347800a08441a385fb044e010470191cf1b0d0d1e0028211068e00141f28e1d0f121b2c6e98e190bc6468c6ef85f51c2e1a648a6882f0e6a1e3c8e447918422011430082268f13084439cc03d04411b2e1088e0306be0dac6f48d87008204c411385bd052e0d5a1f2c2110bfe0d1e01e8226863f182431d40059bea1e24162878907ca09e470b825f1b92181418f8de9048e374c8e591c9068e1e4439c87870462001440f8e190bb61b2a40fc31f1bd2380c1af91cc8f130c7c6f487890082361c3ddc35d1c051e2618f8de9042208a42ff8e1d06be380a39ec73d0f111b2e6bf86490f2e16dc3a1882287cb0a9c8d18ddf042200f411485fb07ca386218fd1a31bbe08448d28d8700821b2c11485f50bf6385c70c8699103e0c7c1f2c2b91c050c7e123831f0f421ce43dd83e51c0535fe3248290903f46946c3821100821b2c11485bd222a468c6ef8e03083637d41c08e0e8d9746946c381310082091c10891c71ba647446fa825f04f2472c6e48e1706ea472430291150f221e4c2e886cb0d9e1ce439e8e1d0f0e207c2ee8231233e00140238d7f0b6e009432581c11c360be41eb51d38ca2162a8e4c2a7239147468e391a51b0e04c4108835106ea37d48e5cdd3054e091c8e551c7a34a361c0988211058e0a5c8d7870ea34f0c7c3c2885b0f3d46968d28dd3058a469c8de51a5a38e0dd48e891a5042217fc3678229001a0d528e8d1a31bbe0a9c6fa82791c2e474470c86490bb61a64148878f0e6a20bc8a651d19c06473e1b591cd9c3a1c1c70f51c7848e471c1538df52397097c13c8dc91c2e181411787870e721e448e4c2910c920b3c70c51c79bea091c8d18ddf0422097c13c8dc91c2e181411787870e721e4401e82290bf6386432482ad0521471642e8790a38706dc1ea51c18bfe46f610891bca37f084411451bd807a08a28ddc43d008a180422a51b9842217d411151b790b61e3a8dac1c91b31468e1658211234546ce00a846b02ae15cc25251b18ad614923e8c84b0fa146be3678356a35b09c48d5c2110441089610880450c0208923bfc84b0efd46a632c80bb0549468e8d18d871bea09c411191a78bfe469670e836b1c05468e020822104e237d28d0c5690b59467e106804f046146763ab919b90c21dba8ccc5f30c71465e2fc8708a32b1b3c37251939b66380c1b38d86a31f085c0d981b706ad39de8c78e7706d63eca8c8c36906da36128c7c36906da3aa28c6c04b0c0a08c28c5c9dd0dbe275a8c4c0bb0b1502d629e80b5230f02e42c55185884a460e42888530f8546062d3871aa2f345e457c8b4f0c462d328bfc8450fbd45f62b784f30b5945ee0719174a2f345e45818621160145e6312862716c9190e35f86418c8616e432051778a0e15a42a84db584a209246da51758362077a8b9c48f090215428b8d14903ce129e0dd80248943129c29f84a0a2df10f428f85fd08b145b61088601045145ae32a858aa2d312cc2c551678ae6068a8b2c1b3036a00928b1c57303494586407915f90be1fe28aec4ab09791fce25a84e28e8b1d143f9515b852e0f5a8acc4e522af119c27051558de61c8c8a9c2f107ad45460bf914f8ede21843b141a78dea175a0cec1a70a8606728a6c6490cc5452e301864b0cf145260b581b903cd451e2f88638a28b0f7421051438b8616e48a0c0c70ce144fe334866f0bad44f60de81e0a2770fa489cc34506f544de04c84a2a26b0d141ee8370a267159c37d513187da4492897c15103f244b60cf81a101260ec2895c5930aaa16342ce512983620782893c58f0b3d44960b081d0a247163c25e51218b2615842d0511f8b1e44762c9911b8ac2166a88cc0af0166162a88bc5cf0b760104114511582620d52889c2090439) (ReplayFast.packedGroup 6 0x2dcc2b78b6d036e4b0457892ab14fa056c0e5813b0ff216445b747f996f2159c0be876510be1fe42828515088a2dba959c40923c94aae292857125534a1c292cb7516f22dac2af859325822bc42928a7d02b64aa45b4920b0ede218495552a9a5822bc42928a7d02b62de42af8593036e072c09d817d0ece214c40892a88a4b4b045788b6b0b264acc5b483eb035e14942b68b730b1a48d48a24525835e2dac1f58b790abe164c8a287c324c648d442985390b1a21445b986fb0a0e054436a8524a56706dc95952c1a4ee088295fc1d1257b47cc21252bb812a458a95cd15f109d4ade36f86faa363141c8d847b990be1ee295ac505088a144a7a1c03301952d9e957837a8f5f21843d7422184422de45b386eb1e86080c0fd8b7514fa157c394870b25171b5490e9132a5131c7438f8687255948762c9885110a620442d04f4384423d0c5ba92890e6215c41da8f2c9e8708845b387291a2a1c2c38691f10bee2bc47a181cb2566162c09d8a7d0ca24874338928b16d13d0e1108b67036e2da41f784011e854ace0e5813b16f2157c90b8b73241b14142c6912b0dbe4832958c6fb255f207c3d7480190c2200429d52ad8dda1bc42eb528b87ee4a2c354871ea3e307b492d84030a9e1c72110cb6b044247c40fe83b7040227dc95685a90e5e2ddc1a0831b208d4ab65b38b6b044247c40f78af107da07f41db8a7d16f21bac858840d16d249543b78861109a44cc930c6d50e1547c65b38b7523e229f40ae8b790b262dac375926115e20fb495688610ede1ebc892925506f606a45b492a186864a82956c55f11d3164c47452ab901a4aa62ce858f16dd49869308b6723e229f40ae83b716f2157c1108b6b0dd607ac4fb872516ee0d0418d912120864a9e40a8811102e214c42b876722660dac0be528fa43e1092930cb6723e229f45bc855f0b262dac375928f15e20fb438586d522662134428886110a61dbc408926122494a3e5b391f1076e08845b581eb251e2da41f48417216147c611081f913ee2dac5b381e915e20fb45bc85930abe0584931842506362ddc39291f0a54b141c0a892a38ada149294cc6d50df547c65b38b790b26157c375870b0daa1bec5b788510b1e214c95151ef89e215bc2d5422184420edc79691ef0e5e2de45bb929922fa2db432086211e4947be5ba8b6716d647bc57883ed16f2165c1108a7d0ace05849318425076e3cb48f886eb254a06a4898876f0e4a1c5c4308b771e52213434b86fea54b0fb42cb81610396497c09d886102fa1dbc3b3912510a615ec951c8110b394a8620683d4844308845ba92958ae24a1a110cb6716d647bc5788b790b2e157c11081a922621dbc43088e9901a1682110cb6b16ce2de48f78af107da165c0b0855f24c6108437588e9252a072c430803b0f5e08841d8837b253f0d6c761529d82764a6e2c686df240d4a664fb8b6b16ee0d0418d8efaa3df2d9c5b59299076e47bc5b483e9082e3c823e4c7cb0f914a660b2841722514a56406912b25294a5e1d88f2c8fe321143f85295a42e2dca949c0ad01954a46037817ea51f2dac4fb840b0e3e48e43408341209d4a363759138a5170fdc21a51ef96d6103c0de913d23de078c2a783b724b2039c17289f724723bea944c7310b5d44f6207913ca50f1c9c2d752858ac64a0e31086fea50307bc93b43fb83620fea2cdc55d0b35485620283d507ae0d3490a52498a0e492293fc06f232549f688c8024a4f701fc93cc0bd242149de0b88411225149d60768024a4e711147a252718cce1c22937c1b9004949b61fa913ca46b1efc3e38861102e1dbc40a923503a11de63e58778a4d70da47cf47b390a61eca934c17d24cf2044932c8530ecd47d68fa81d0a4c71efc3e38861102e1dbc40a81d124c315ec2ce525f8ec648640be525d88061c7290ec15d07de487292dc4032251488e911876ea43b15842c981af248607423bbc777243a108a92cc40f0e45495e2838524a4ab0584905525380ce05fa928c1712479493e292813b02f949362838520a497205c40a524982a21492923c2010b5d49160988350a487453c0be524195e248fe0ad920aa47b07ac8944721882e029634087208147028c00480a4a477105c38e523986361a045bb52378ce61a7a91ac52d0b3948ce06a8b7124631034917c68f0e4548b61a29092a4571a1c34585d6a453104c38e52278a0a051c28b52258d021c6a33ec345210d19ee33d867d0bad488e430880c87f70fec0b881e0a2f705bc8bd41bb837603840ef52038ab614149015221a256108490fc815243b205c3e3521b8a0a156c0ad814702fa1d8c3b2886110be1dbc3fc81d10af6145a90cc13b0395485e0a881caa42b0a8c2eb5213880e05c489e5211829e0524012520f88ce1292906d1610a2d482e2cb83eb035e0742904c47d0fb71fe442f87daa40f14142aa8517240b458489552038a2e05f43fc885f0ec94806206871ca3ff182438d51fd902e1dda8fdc3451e1d47e637d91f7902a205c42b51f5884247ce3b788610f7d0e860b486f3074147c61f68f20a3df059489e421d806208728f6c56b0a4547ae2b3817ea3d301dc3c2c78510b61d228f3c6150c2615428f2c6f30e39018e109861500c5478e3928720826f172c2e7813706ad478642b91df902e1daa8eec5f10c75476e2f991730c7d47662f78670a3af)) (q (ReplayFast.packedGroup 6 0x4d4c506806d03de2c243ec8e1ea6a70804880c4f70e5e16c20c0cbe1151608845ef86230e4e4404506834100da0c640c08de520ee15bc24c85aaa2032f841108bdf0c462444100924722fa15a45ea864117b601cc7108bd7088a4d4c880534b83de4d2c0bf53538072114a9a8c03901354d3e0b8841103cd4d3606a8bd9082648ba9a5c15b16114d260d783e7263d4d1e0f58b09268b056c9a1c14702f94d060ad815d16121d9c5dd533f88d2154299ec025267705ac8ba50b7921a244409d8155029a05f40ac815b161207ac8bd90b6a66b073c2c084c8a65f119c27484a4a49f12ac25d511b8ac242fe2c9817f24ce446a3ddc56122561eec40c50b78376009240ac0e7037a102c0f581e281c70ee40714767882a4942290c0330135038e07185410a4215d41108bd517c2189c3b3932f121a244438d93390e121a8c35390b68ecf2a2c1108bd500e62f8431387250c823c946fb90b7024a028a290cbe117ba1d9c2b58bdb0b1a148454547678ad62f6c5ee822115162f842b0912b102a205c42b872517be088e311932081c72a2c5ee80e3044608845f090bf17b61c945ef86230b3b141c2b0859d102a204440b885310ae1d9c927459d8ac2164c2ce92038b1e2f5a85fca8b17ba038c111872517c208845ef86230b1a15842c993350b393fc62e2863a844708845f0890d24062f6c53e822326762f7c31190c11f5618ec3078ff1049637fc24c90be94fb141c3718a7ca3ff1bc48ff533ba4062f6c486891126761c6c385870d0dc64cc299dc90d12221c2c99cc6e30dc219ea99bc6eb25fa2eea99ac815102e215c990c6df0e014bde0a392f6a4071634290c1470dbe480c990815b17764bf458440e384422a2c5f08bdd17aa189c29080e317b54cce0e58155029a4cb2290cbd517c22a2c110852122554cc633392aca65f2f841108bd50c4e1904860532d817a0092995c4670aa14ca61b68fa0a643057490153118a2235423f3c3190d3d1f7e40b87e68ed71f6c23a4521902a204440b885310ae1d9c9884479a5721c02071c50700e6159c99085390a6a05fc3b4876b108a205c3ef885708f21c0422186d50a41038607080e300494c462b380730c4e4c42993c16522794c962c9859ca64713d404a819f0a9a1292990c5070ace189c99086ff0a6e215442b8845102e1f7c3b5847902f2110c09d8522a643159c039862702fe478437f524f8dfe1c0429c86d5249d4c7e2cb815b03a1210e3e187c510a6211442888430dfe1a7c98ec6e7263719cc38d5319a306107a98bd26502fd4bd609d9256903f14b497a47eb903e1faa3eec8530fb94c569338178a6271d9c42987c308414c46979817ea61f05940f88095033d4c363929224a617105c8fa52fb8d024bea984d1f70dfd449628685508edf21843b79124a60f1bcc339930588261c8a892d125177648a63799228a6071bac37f53018cba1c3297fc62700e2111423e52fd882a479297dc4170e3d14562828514a5f314842268670a5934b2421352f78dbe480a95fc597257d4bd62cb84250f7e1f0c43088530ede21440e892f38a721bfa978c64f25594bbe2229100a5a71a848f7c85110a621023ecc59723de13ac9778bd517b22f5c3ec80d508ba12ac43092d2a5df47bc2758bd525862f62976c0d517b14bae2228474a5d3019c04a8a0d0632041239fc00710161cfa973c15b02f94b961248efaa547141c95152e38daa1c02970c40d23e94b7e036817ea5bb141409d8516a24b165c89283e723e94b6e0ce92d9833e05a41d852d78a9a067a96ad17f0ed12dde5bb88548ffb205c3fe47618f961d820c0c221014606046f252d38fd61322968c8610fd54b3e18b8315142d06060368071151905e60c0852d02f11db63b6859509961f2c3fa52cd8e5e47ba965c7af0f7d4b260be92c7a4ca1f0a961c6270ac601c422e847aa4e3206491cc7c9084d47d639291e38d021c7a5bbc69f16d721144214b698b1649c425c4af18496376253ec44d0a4127de03384a491d7139c8ab43f98b2e47d2110c8eb07f2080c11086f311d60fe45b592c316d207bc10081fd15e227dc53e83eb02b6482c3b788610f7e109491c831b16ee104c8f152c587d6056c8f9c42123e6482a961c22111d64b0620492a98e4e4792920c409037a45545ba439f8ace0e7a5b9d2b90df523ae475822107fb0ff45b94b7582e22dc60de81e691d72dd495488eb16e22da25bcc0cd02012dc611086f316d61c8c5b88b7907d62bc40d8817103ce48ce17b83b9074933b632e870e96f32de45b88a7d0abe164c1fc85a1101a205443088170ede1f1c212923913ee07ac9204b7196f2157c2c983f903f207a44fb8af107d606bc2d0880d0d1e21845b8876f01aa074a475c221255206dc379872307ae195c5ba88eb19da0ee434782eb05420e942a484b90b1533b611091e50e4a06dc37987230ce62de45b5855f0b260fe40fc81e913ee0d04578923924661684406868f22aa21845b88ced0fd6132c955c4a90b1547e62af912b0dbe47e2954c41304410e7e0be91e10df50e761ce854f073d14960ad920287f3149411083f916e71bcc3fc4b6f82a22dba1fcc52507f208825b7c1690ada06823fcc7290e3914969558a7d16f2159c9608af102b62dac3fc8b6924161dbc430876302fa14949548569028e2dca5b6c0e502511fe629292a90ad2) (q (ReplayFast.packedGroup 6 0x481c5ee817715162f849b58bd70b1e2f6c034911aa4df05640ad8b09037649bc0ef53238ce6133297fc54322e949ce0d481b703622f1c58483ef03a1187e2919257068f17f422a4325a572144a0bbc325024a398c0bb91a117b645f45ea803b17ae114c9394325824a05dc8d0932282ef04945ee817725fe2c245f0890d12223c8c731933526ce2f6a0bbc17717c2049407180fd048e3c8c6cc828304ee09f404b8f4b1d923c0c5ea861f005a1884889834706494dc625584c882ef04945ee817725fe2c249b18bdb121a244479193671cc54dbe2c084c8a6cf45ec0aa814d004a0ecc0b881baa5ff2a2c2b0815b25fe05f20bbc125121a244409d8f2302ee2c240d8917b018602f41d9802502e204e41c081e082ef2a2c0bb813b00ce2f740929369178e480c9b3536d8bc2444a9b4c1b703954d9e5458561264a20348cd812501c606bc0e780cd066204a29b1cbdd26bf2f849a3d207266b16345458561217b4c94407915f265142de0b581389bd31f6c23b43c987921d4a3a6c73f10051bf62f98454888f08dc1814233846e0e92092ca8b17c2159c0f5820116122f740ad936b102249940bf8a8b17c208045ee823326d61bf45ed812503d62c24034c15b0ace243c485880d101e20448cd92d10fc6499485b817d004e04f43a68bdf09ea13bc5ea8bd917ae01a422e84ab0b1e44bc26380d70e7620cc8ae84c1088e37a23a6c8090ace356c5ea856b0e9a495c5dd86d526ad356e404936f26ee110c3d1c6d50a4d1d362b5925717ae1b549b146fd95162f842b3820117ba1634992881124ca4d1a119c233151607ac584815b04022f745f084718ace117e22f817e846708cc99a820117ba2a2c5f08567217a168436a8d5b00ce2a2c0f58b0902b6165c5f0856701fa038c123890d1222203440892d1101249940be802726be1a4419e9047064a1e8c3a684710dce4d9a238c6fd100201342388076a6bf1b545f0856717be4ddc9ab8bd5177615ac9b18bd6a17b2a2c0f58b0902b608045ee8be10ace117c85e90b702fa149c1b688451f4508ce54581eb1612056c1008bdd17c2159c97f817f046605f297fca8b1ffb2f842b3845fa4ca4dd2119d33504022f7409d83b324064db436a83751516019c9b48bd500d208045ee8be10ace03f40718247264a204440487dd26ee2f7c19e937126e64bfc8348ffd064a1e8c39e935f0466117c23a537397aa110c9b9861926f31bf429a8474a6ef1884380536d80ce4da41008bdd0a4e480c9b6537590221682474d19b11d14db62218bd500ce2a2c1008bdd17c2159c0719325102220243ee936f17be4dc49b9861926d94dce19e91bb050d4dc611b80e2a6df1f74404862126db11d429a86fea6d7159c2d0536984022f745458be10ace15ac92b8bd70daa163c992880d10224b44404936307654d9e3929365a6721c6a9b1c6fb0e0214d430c932f17b212ac98384c6a6c312ac2635335951608045ee8be10ace2f6c2c69325101e457c99193298dbe145a991d20717b54bfe2398700a5f311c437f52cf895212f2931c0e716e9486e221921aa46b17cc228521b828e1452903c14715154746013813f236701dc39b874aa31b119c24e516f89ba2f628b6c0350072148a8aac0590aa145360b680248fc312ec26392d10fc144be2ca9334a24f141c97c4db58b26449a6bfc56d225d21862c9926290bf164c91a485d801246ca42dc5732645214e2ab92fe90a31634903484b8b2e486a422c03d22d920f6202915490730dac994483186124b3a10ec5ed043920b62ed914c904308548b7481d8416474240dc24f1b69205e129918c8f9708346bf41d38b2e074a116c20b045916862c985a08463082c1184235841608d2149c20d05250a461068290852b083414a444988721122225c439089513262ca84c88a2f141428b45138a0a144a2cfc5930b3d075e2cb81d6839f165c0e741d58b2e0752266c5950999131e2ca84c68997165426547ad8f961eb23afc8170ebd1cee425873a8e9b212c3a647d790ba1f5a39bc85d0e6d1f3e42e87ce8efb21743be480b90ba20c23f2c8450fc91e6e422879a8ebb21143ae453b90a614ea404c85310a11d0642f87408157217c05547e390be1f8a3d4c85f0f511e6642f87988ea721843a947b790c21eda3dec7bd1079201e3de882c8fab1ef43ea4465901611923aac80b0ea91d3e405874e8b6f216c2db473390b61cca402c85b107116de40d85b6900720842db47d7903a16da2c1c8090b051d4e40285828e83201c2c1453b900614ea232c7d708c902ae3a980aa800f1d04003473b8e76001a9afc6050467082c119459b8b26166a9aec16103a3165c0e8535b8d9e04d41c28354a6b306c40f4816503c14d5e3759132a263165c898530f8ae64c3a92dc1ed24b5491610b9244a3db141c8f64e138c26384a8eac20d23a946be2ff91949b67085c8d74451887a114222bc43d08ad1b4e28586d28273143409c424584260912293c5070a4d148e28385228973110425c4453887a114a22ac43d08a90a9610a82a4800b00146d94357842e0d5a1acc21706b10d5610b835486a3085c1a84353842e0d4a88ac21722292dd62038b7487f707b41fd51d7842a475a8d4c21523514d560fc80c3017a1f6601292110303058c0cf40e381c62a2c1108be103024d4c506806d259a028c3978da10e5e) (ReplayFast.packedGroup 6 0x1a9c009800b013a3662901c1a903622c24901939e9ffb2a2c0348a0d24e62f54037934d17ba4e8c09d8ffd02f14e8e2838523274300fc9c15273a41249ca9cfc15b264a20348cd91f507ce07429b1d325101e457c28b86df17c14826545856717c105ee0bd936324114e7622184bca6c70244991476d82b603543b6817ca4132f6c5ef817b17c24d8c5ea8621151601a4506806f17ae051c2228591241214529b1c0910ade4a1a9afcb730a2d05ee5ef8069141a2a2c5ee934d17c2168440888090fba49949398bd500de05ea939c069141a2a2c5ee934d17c21684406919b17ae4d7c0d481b11612056c939535f8b42204440492650ad6141c2c584a926be1b549c7813b23da113c9c1535f8b42203c3f1924d2247110c891534da6c62f6a939d273039e1dae3b58bbaa69700fc22a53478d06136a99bd26513ed4c5e07a91749bd313ac5eb8bd9088a11746f485128ed71bcc9a645a589e215bc2d641e182e210440f040b58daa144a048ca8b0ed62f542b28069141a01bc04880b50b4a2f7427581ef17b22c2422e80d502b6243e98b89f68b4b2a2c3b58bd50aca16842d28be100d216641039337121e2f6c545876b17aa1594506806f102220243ee926502f204ec3b886fa921f2a2c3b58bd50aca01a4506806f012202d49af8bdd09d607bc5eb8bd91612111422e80d502b611dc3ee89f69217110c09d85228fb704ec0bc47718aca1b5429384430b3b167423b476b8b4a024405a8069151613c42738bdd040e2f645eb8561036212ac2c79325101a20443d792d124ca2f843b88bdb0ed604ec0be853702ba13245dd80cd269d1dae2b5890d1222495c99c92fd0e3e2eec1f3840f02ba1daa3b8cbe1012202d4278934717b91696392809081571bcc20a8722812302440f780ab17b6141c5458be10ace2f5c05a80910b4a16a40348a0d1612056c9cd8bc7035e038c5ec84e517aa01bc9a58763233607441f78bbb0e6f1a3c1e6c6f30e35038e0ad8567095603540e787730eea202493287f102fa132409d85352532495a055c09103de2f5c2c88a8b17c2159c05a809117be01a450687db1612024405a85a9273a151c034939b178e06bc545815b0b2e1b9c5eb85910a0a2f842b38a0d01c6091c487890b095603540e787710ee61dd43a092650f6614ec3f8846108c6132c33986f30e3e2eec1f3937f06fe0dec0be806b046204b41e6878701561cda9cec09103de2f5c2c88a8b17c2159c05a80910b522f7c0348a0d1612056c9ce87db97b213945ea806f088a188436f87daa73b2f5c25580d5272d4e6e0db9390a733014c04e512f81aa44ba0bbc1b702ed4e5e38e871b07ce19cc0ea84cb24eb1fc43ba4091816a01a45068a8b01222f54280806f24e94e46386870b0b1617dc3288670a4eb2f7454585610b4220449328069040e06c407c9390812301a410381b115162f742b080b501c6243448885a1102249949cc939700ce0244243808926fe2eec0b8934f0de615442869274a7332f74545856b17c22f6c9c0c56127014e5e5ee80b5151615842d0881124ca20244078069040e06c427f8bd708ce163c5f09397177605749ab930302fa1b5430c813b0946495c221939517b54e5e9a784150de6135c3915395a2be4e4e36f8512a7234dfc9a78bbaa71f05f49c6c5390df54e2e30c84a29c3f160425e40b5816a1c9c70f538585420f5a9c1d1190195387e0348a0d151616ac2b78bd500de387a9b9c72724514dae2b485aa9c3f2f5c5ea85ab1c3e15a45ed844526f643fa97ad37f23c24c0a5bcc68f09bd1f6e23e87db0a2527de3b987ef225d1e8e9bf91e126ad167629b817e816b2f7403480b5040e2a2c2b085a100d228345ea8a8b00de06c42b08811103249943b0937f17762de49a7417b8c4211f423d84430a6e14d40bd86f702761e8a05acbe100d2081c0d88a8b17ba15842d0880d10224b44404926517ae02d45ed856b13ee18642ce49f7951615ac28389f726d6154425286e700ce1bec0bc921b8daa4bd24fbc54d13ee4dca05acbdd151615842d0880f22be203496881b124364e149c1938b093e14f42a085430b16105c0f380b50e4613668b584d909714e2e5ee8a8b0ac21684408926501c6019c141826f26fe2eec9c4c171082e1bcc1d253878daa1c229c2cbdd151615842d0881124ca1284033814702f14dae9b59370a4372f5c2c78a8b0ac2486a9c1c54d08b61514233858b17b212a4264936b819a4daa9c0c14724194dc622d846726e14dfe0ae817ea6fb11742645371a6e22f629bdc03908a54dce0ac817ea6d7105c0f3514d82e645329b3c0eb025145868b08512a683111428a84bb267b1f943fd476ba51a2f1a0bbc71b099e162a092c51522be203c99240e98b2211143b5851480d30494545817700d213cc5ea856501d22f5c27b8bdf09da2f645f08621267a4d040be533d88ba1da48bf8475088a2f6c991c569250d49be263869b0e8b1d1442340e989e604ec0a38bdb0ad2148c92b86e301861152034c12515162f745f0936b101a4b4403481590a6e05740ad8bbb1612105437981e5019a03a45ec8471a6461c8a034ca8b17c22f742b0936b102249940be8be102ee04940718a8b121a2444034806701020234089926f08e22f72034ca8b268205dc092890d122201a45849335a2f6030c08780bd2679481e0b5802480d3)))) (q (q (ReplayFast.packedGroup 6 0x2da2a1bc5cb0ce150d60d994338972162aa18d1fd0f6950be0d981caa85b06c40e553398b22111499c542b9cc20d6c72b47fd85e21c8a1b8c5170ffa0dc2a14c63709ea1282a13c0c7237d0cbe197842908624ecaa12c2a9056e0ad48125423855e0ac482c54218b8a1b92a0fc041075b17fc8df432f865e0eb2a0ec00b0036055a9d9d3b70ff21c3436693b2875b0eb439484348a4b1634292541b8dbe30ea572c55f15c9506633682d0a487056c921931ea82f010c1a44ae58ab2159c57254158b22145a242c495090a1542a09c60d0c161542a02c58d0a2d2ba6574856119b50eb62159405075a5046a05870ca81f17fc37252b9a572145aa06c7e309810eb61d483aca7af17c49eb5405875201041d6c3ad248a50062158f1d08560f9ca029400a4d70834154821ca13b0abc15a900c9faf3f5c84e926b212542761af83631f753f5e7eb909d21d54f3e9f593cea7df19b406553eba7d60d7c9f7540b8bf60b3c8df54098b1a4d7aa03c15d251950161ad8ed0a80749a488f53f182ba05f29e7cf3b27e23c6a1d6c3ad036e4f3aa00cf2f08563cf29ffc55927fb1b7c2c8935e8a2b111428a53fb8df64fe68fb9324a7ef159c40492650dfe14e40be53f58da244529f9c6cf22294fc61ad8ecea7df0da476053eba7d63c429f6c4eb0b614fae1b18ec4a13b0d6c84e53cf8076055c09893ce853f0a7c2eb53e98076055a9f3c15d073d1ff63fe87aaa7cb477c0be53e38ade16ba9f0d1c50f414f7e1f6816110c210829eec099075605a48b153afa75e4c929edc44f02aa47b29a0c5572681001e3ea8006a7b301b408240b7816e00929ebc5ef0e214ed69da870aa7ab056c9dfd3bf22554f4e1bd87af0ec54f4602b8520a79f0fcc1ea53cd86aa006c00680ca87ef4edc394870d0bee06dc1fb871f07ae1fe432782150a8e4ab4220858aa797488c89553c9888a43329e3c54f03cd4f16037862125e94f0e1f793c1835e20348cd935ca77f20449329342a77b188c11046358c6218d42eb53bba76e1ca438685f70ff24bc6978871ea7731b549dbc7290e154ed61ea870d0d9e4ece2fb86e4a763193c2eb53afa3ee4d5a939c0d524e6132a9d6c2a307ad4eae06a81cea7530954827537d8faa1e0a9b8c6890d0a175a5efd257249a1c240a98bdd8bf21152111c71b0e3a19cc1f38bdf099901a65ee8223252a01a299ec0d526f94ce6289933d09852f8640486fe97bf1fd43bc81d297bb088c0fe806897af4dc40e74bbb8ef22162488c1510ada187a486c66b08a9088e111806902a22f741118be10abe01a42b692570daa2eec486891117ae163c3929339264a1c6c40886e710121bea5eac54b09492eee034822302a201a41118bdf0ada2f74291925717c2110c36a855f17762f5431093a326e94e9e0428167033d2eee5ee8bdf04462f842af80690ada495c36a8bd70b1e4c944088809274a088404c86fb0dd62eec1d5816922cd4e963118700a74720243ee9378a73f07e404a819ca66319ac998539389561d4a9a6c5410a9e067a987c03f08a54bb62fe8456a2df11749b041258b1a15542228124a17b079c5edc0ed01e60092111c22317aa2f745ed858d0aaa2f5c222932525da203a5ecc4090e452f1e11c80649613024c0ce41bb82ca06ec8bd9210941b0d34369476f8c020d223b5c6eb23f1088e1118bdd17b616342aa8069261e023c04a876b17c21dbc09d90bc8edf01a49b480cb015a28345e3858d0aaa2c240d79325101a1c943b74a0d82ca45d23b5c069011e025450680670b1a15540f48b0917ae4c94406881925a21d843b5916f09ce2f6406a8100a2df28340658101016602b48b753218b1a155499288190ec20402987d34d0c6e2f6c987929d17c14c3e03485732642067c42d8165261d4c869908068a6c71fc4409534d97b616342aa934d02764d8a9b8c53709914d369a6937100d111e636f84790a2d4dc62b992daa69b01a45ed932183d207e4987cb09141a2f5c2aa858d264a2034968876b101e1f8c0348573261e139c5ec84ab22ba1304221865d09461afc386530f8aaa1634992880d25a21dac40780690ae6127c22192eda72a2f828b7c0d522dd1dae23392ed26e1088e5ef80690ae62f745ed858d0aaa1dac5f09325253a2034408919b10124da45e3930f033e02641118220a61f01a40b4816517762c24974c3ef224706bc9ae4de982ce1f623b5cbdd17be2f6c6f48a0d0b1a155403481e9264a2c2440c87610ed613fc89180670132088418c8106a247119c5ee8be10aaa163499288111012203c0348573272a110c251861926411dae5ed8bdd17be2f846f48a0d0aaa163499288190ec22044404880f22be1f8c40692d100d2448c04c82210c464c0c3b592e8a2472f5c5ed8de9141a01a42b9858d0aaa448c9b8849f08864e4a891c0690ae6033406a8bd908ce137424f84a9224549ce2c081cea413119c27f520387ce3ff633987229bd301a42b9858d0aaa07e404a8be1264a20343d7929d033e4da4987815902d22f1c5848bbb16d30fbc9464a8b8c9e19c20bdc4430daa4932048c725245101a60488069141a2a2c904817b16d24b343978be117aa16bc2d8806f0ad22f6c5eb85910dbe37a25b4d20902f62a2c5ee920300d22834545934d1ffa15ac5ea920912222434048817b0a8201bc28387250e364ce433f870916d2) (q (ReplayFast.packedGroup 6 0x1a548824fe1916e18844524f6f8b1e526a6f0c4410a12162a6e5d4951375368e27a8fe09037368c6f0881b1ede09546e554df887a10fc2b984a2a9bb15cc21e843f0c6e44daa6dc509087e533637994cca9b3110428494d7836e162a194c56d0651535622085090362162aa69c7e510253f8621e843f012a15cc24f4de19b4637847c5824b1fc1534613a91b8a99f119472e54cd82d21542161c2c30ce1532e9578b68a99325bc222897a904302c4410518d89da08042d844e789ce463228fc51f08ad488e91181d2a98f23a40ea54c58012004c06554c3807e53062fc8348a97f085c10a83d8902f082c40b54bd82324f42a5dc057013552e64308424a96f047410354b5a4e244aaa59c1af263d5276137949ca9631d3c3c054af8b8619c29ddc29b053252949dd8244a95b183ca5454ab8c220912a54c6b31b0d529e24c809ea94b171c1218024a947183c12254a180ae014c17f549f8ef646dc8ea549d8c1e523602b8244a7c3192414953d7822e081a191d3e106450f2623784f8878f0f1c1e453bb8032175a9d9c04b21014ce60548292a5ab192c14951f18d2e473e301862aa12b013c840508b809e08c2840c6070461410605680faa007013c30282309fd3167c2d085770a5213227f3c62b1fcb201c3c64f9b80a603ea7c1d1cf05250de62b885ae86ef0de429c83769eeb095c12c8dd89ecb0aa4747c029222539f673e8e8f06ce3e4a73ec35d06b639ba4ccc0d511d2074a482c99b13320092481cfa706c242022d2c1fd0b491fe62ab93388f1f15742d047038bb61e3a299c52f0a661c0c0d78752886b05442b6852324ae17f406180bd08aa02546f4819e876b00e42f9849308a90b1e32985fb058e19c219fc6230c422e9a0ffc72903fe1c32194c1510a4507fe0ff93bb08821fe42a3858b087a17342df85410e521c7c9d9852312061aa4194867086773e946fb824b1fdd0cde2af83370b410ce65b58812866f4b5440941ff866e07fc7b14337842a007410987f90a8e1ca438f890506720a9c3fc86f10e520cdc19d93d707690ce610a82130e520ce421a810b05f507fe73e8729067e07fa7b1c00f003a032a73ec5cf0b821ca4338870c9b830a9c06543b5876a3d8c10a821707a61ca41fe8dc11cfa23b447891f1291a22e273ec2110426085c12b82511ec937061da8215042e0f4c1088e7d1b823e0c7ca8f750652241a73ec215042e0f4c1da88f104423e6c73e832920793e6e10b83b50e52426273ec215042e0efc19490029b833d8c0078213042e005c1268dc11fce026c7f281911cf93d8e10a821707a608441098f9b1fd2422c84a9013055e0efc48388f104920ca48204dbf8bf217f43884da39b7e095c128825b1b4536fe7b18259049a36fa7b1cf631b4d39f61b38e7c9bd7366c76e824b1d9537066f58259049a37026f5cfe9049637aa7bacf97077e3dd2a4dc55f27f5526648f89212559525e12682511f0d1a8e3518d86a92b26fc3108990a0570f14815548b8ec220621dac7f90a8e1504394871f27660ed410a93bb088210f42c5852305b2240e39481c308690ed639483fd292a0d0c1e987f90a82151c9d983b52776240c00e82130e3e0ca4482c435038a522a1dac441087a162c29181c302a210cc21a83b5066e24241a289049207240c1a28906a917522c17d54958e521c7c3fc870d0a824ecc8cb864f054e1a0433853d7a7ae18eaa49c32f076952461a29084a32f1b8c8cb924c8f5b1ffc3d68372a7f34fe437f4f6384a63d8aa47c273235552361f79098879f06bc5b483ef079d522e26c858a8f7317ec11443cf8f621ee41e754898ad216baa43c49d0506127aa42c55f2649520e33586e30e115206265947f8aee4c92390c5410e4151f61f391e2a8f7163c992547981ea03bc012547781fe38daa3ac2e9050d51ce2b0806f0b42499c9bf4007800e112aa38c619279551be02080450a450236046803d050d51b638693650e1551ae08f9072a4372024932921aa8d3157c90e9282a8cf082c107837ca5ab2dac34e447d8ace1884037817f25aa11f2a32c56702f94f162b393c4a437159c90d9356a8c70a8c25c5461888611f290dd21b02f94f9e37593e6a8bf44fc386545d852e0b42a2dd14928b6079c8b8858908da1372a2dc54d02de1374a2cc4b50049515e32884b8a8ab15ac252545382720092a28c5c30c71502e01d803f0a450386a2380e0a6cb4cc49b253338bde0a1a401d1652665038607084a7a88e07940f1816f094d15fe89494470362150c0b781e30a4602b401f802488cb00f4a05404d8afe12ac256880110060134232544f8b7a0d4aa22c62b2857201c3c154299df23bf41e28ee4a80306f40f153cb8a861534251535da7964d728e5d1cb046110ae2e586e48753025ca14432f865e0ea4215944e9cbb3974a15836106ba3b1272ece5d1e220d9c760442b885610a4a2281cb036650441a89400a89f1ca49d95411807a5042953d2a726494cb6061932ca89b4df422450b7837242da808d011055240f2a25c16b24d951260f6942ca88f05ac89441ff83fe10d2a22d369085210c40db93b4a88718ac03b94418e9e20aaa1fc4d709fd50f625584caa87719b4386543196d250c49745439852e0f4a903c16f240d497607381e29d270d6c749472d8e5a16bc2a0925c8b6715bc27985b296e72dcc2894b6982c2) (ReplayFast.packedGroup 6 0x2024932938ea59f100465092cf2b3256749d186d52b36100465092cf2b32567436f93a38abe163c6429325102205a48b08c9d27460ca2aced2cf080232845a0959902d2157c2c785732b3a141c0a892492b3e1b545209325101a20448cd92d110121bec37385390a6a4cac8978c96ab3b100464e86df259e10046508b412b32157c2c79325101a203c408919b22be2024a0a85130276110c37d86f90a7214d430c959d2b3f07e49ee92d8ab3b1bcc2b98a412412023c043959d18a206bc0e8956307ce48bc64b559d9302260c8b2840929fd482625192090941566661095970daa5664acdd2a51939566661095992a2a3212abec58f2af956662b995970daa492436f8c9cab2f1bac7b753a38ada0544488844322da4e8c0d1862707562e7a111c0d5044555f699288111012564a9fdc58f27f54b3e2008ca10abe2d04562815b223e2034408919b10124994abe8c212ad64b9c0bf8c9d0276019cacb8c852ad63274283855f223e204493292e70276203c3f1880d25a2466c2c786f32b321b542938443259e3144a5983e70e461a3c339916f192d56662af911f102249940ad817f1012203c3f1880d25a2466c2c786fb0df214d423992cf18a252cc1f387230d1e19cc9b08c96a59f06dc967858aab2f141c6508b41158a157c4c1898114fa15ac92b86d50dc21bec37c86e70c32565c62894b307ce5572acbc1b726d210241eb858b040e46243918657265e12e2abec401158a2d04650911f10224994404880f0fc620348cd815b0abe4dfc9ab94f725d24b9c03386d50c32314409d93690e1e081c32e811f2afa321425094c30ad6486aabec58f2af95656375855f27fa32eaac9c6eb0df5564602b809ea2c311148b09324ab1f137c27184670a0556362c5916b2b1546268c483d6ab171a3c25c5589aad631caac3d1bb0a4d5616a869354aa4b02f42b992bb012a15340b38de92a3a5494109821102420a12ac1c6d525495606957928caaff06dca19c3d705460a84a1951278e1e15ac893557d88e6130aabdcab728622a9aabcd115239a55de2de85cb0ce21c3aabac5610b1e4b9cab9d267223955c60a889112adf45b40cf556d8dbe545aab5d5010a724bdaab4c56f09ca483a98ec7c30f8a20245b586fb263a1a72ab3d5392a9d207e0d783eb103e5542aa7c7272a9d5596418830f0441558e25580d5039e558693a84c8aabf4b4c37f555da4561c8aaadd04f1df5556618b83110441555e21292cb06f554fea9f8f1ea58b0f74962555587c60c3c213555387da056c3d19357109a21648cd87c903aa03fc2125551835e0fac95f554f881a4e6c2a3871caa9b551479b52f78b224bdaaa5c14d02aa0092aa4c1b7080a456aa06c425257e1f042bd85812819551e77e905f0b524152aa2d0e70b52435a827d0470b52413a8a7c3eb02b652cc8a791eaaa87430c2d490b8aa83159c37f553fa14616a4855553d8e4e1c72a9dc68108260c0a9f4d3e90395402e7c69423201554e62068e42aa6f0c9c11b914d05320bea721c1b722b538fe7288e3f055e390aa9ac2a50b7646faa99c43f0a121542a1ac01b0a1a50d2a98c6610d3954be2839118830315b40a58180864b156419254af9b0e17bca57552d85be0b6c3914de98a8637a2a95c0e5047e547a896c5410a9e1bcc89647ad8f5a5052a94c1630271549ea528244a73f059c0324bc781ca11ac5e352d98ae6025496c939eaa4b539c2b9809501864d542e085c9069218ec9e555238f7208a42ff8708aa43414c82e85111d114b5e29f92d6aa3f11ac03254e7812a539ca6f551d894a127ca8dc5f30691542e2b6950aa56f014c019809e8e8b15cc0cf81a101320ec203ec559256d01eea1e87450d3d000603d800100f91be637c852b0e01545e2c885592a2d546636f8559062e188c5bbcb772749545e3108445064b0c9438052b18dd64ac45b455158dd62dcaa89c169012654461d581a4a8e3110ca38423388261bcc0b483ab0465543e07887f2918322fc4608024aa1b059c043819eaa170ca492486e326952dce2b18591088a1b7c5b9523b8b5e150491d442b8b7610aaa84c71d251215048cb550787be5416188841eaa074da401d94fea8c74da420691c3026206dc283858b28c61a3c39186f30dda0d52a31c1b707ae02f4a3155018ace051c9fe54ffa2b60f5c15080caa9fb03ac34784e0a9f70f7c20f54f98b221452a13c16f025e0092046c637012e0ea4143808d0c02509aa4cc6f3293110d60fc8434879f0d141e752df8ace4b7a3d1c5670f454cd608f9334837707ac0dd52838aba4a0a97ac56725e903a62ab80e8a6ef15749bb42c38ca60b0aa52c21329493d9612a8f64a8470aa4a114ae995ca2ba2a7bc56726054dfe2b3937e8a3f17f428f54bd84ce52f2351c6090d45523e01b948e843b082410e41f382ca07ca396c5690a450de60fe837883ef07dc3964a7d8ad629f28bdc1eb22f553d63bb81d2a8b3138426f846d28b153ce0d881e9039549b632085031e9507ce0f9926c9b93141c6e454f182e206c40f394ef8a0e53b62c584d9817213628bec20122f91f8625587e0a9d73c8420d8efaa4bb07ac0d8925ca9d31cc4a444401880207faa70c43d087e171c2df856b29c1539e2e385bf0c7e368c31d54e58ad24932a71c43d087e171c2df856f09e6538624e849f012e18eaa4ad10320d6))) (q (ReplayFast.packedGroup 6 0x1eaeab58c9a8edb1c3438586e1227d1d1e04b84a48a6310041f386f30e461a3c33991f52c36159c3a383eb1cee14c423b8c95027615dc2c8876d2c3a28fc9f285838de61c8c3478c9523ea11dc4bf897d0ce608dc2c187ab0dc617ec38747ab866247d491586e124d91d1e20083e70de61c8c347867323ea586c0ad856712b6256463b8c6b095655acb0e95f5027605543b6946514621d8c3a392d110b2132c9b080cd08b614d422e86ff18b6188c53e8dc9172208dc1989537237e1eaaafac3e7080247d463b86f30e461a3c63584ab2c3625644ad86870ce6159cb1096272c462e4431195f4ac4f25644ad8401189e28c4acb831b01aa316c310807aac4708dc63b8c6b095619cc19887ab2beb589433095e5818e2f3a3d5c6190c420a1c04b8c5a8a6310041f386f30e461a3c33991f52c36159c2cb83eb035e11dc64a84ab282a587473b813b0f561db451f853127cb2e7431196232c4914c611b813b08ee25fc4be867307ce0cc42c182190a621b54936d26d03861c3c16395e4a4db0cc40aa88032bea1c3a298c53107860dca3d5c15b27ca1eaa2c1c3310956588c2c196249cef1004b0d83e70de61c8c339868f07d632548fa8477282a5874255897f12fa1a1c2b381cd1cee2e7431196252c46081cacb926cac4b1a6c93788410a6a2f82b11c6612ac7031c03454158956159ca8086df028e14d4a0a84c723331fc43fd4e7787ce10048fa83eb0de61c8c3478c9512fe25f40d7868b0d0e586c0ad96210ea628fcacb956319051d4e11b84770ce60cc42c187530daa39dc8d891990a4d1d4e0638752ac43561c2ff91ef8dc248aa3a9c0690cc21d4c31085831906561c2ff93db237d1d4e37c91ef0d35160e30c8621050e025c6414531895614bc42686fb0a6a14c426387f10b0514be25592d10ea614bc9b0561f87da3042b0ecc9b07d631c2b0dcac307d62ad2b0cd5ab0c4e0fac6415597a7b6565c0da91652c2f4534af55597a7b615ac283858b2232565c25c4fa9a1520d9c7d44e7d9cfa3e8483f83611d3558562c284e2ac27479c12256118b7e171c31c560fa82618e2b06c5c10b9218eab05c2c5283d58262ac935e96cf0d745b3476f808a1dba977c62125dd4e569ca87eca76b36fc22844318b22111431386df064910a60db9609086210a49da5609a6d2577ca4956078b76170c31d560580821b2ab01c5f70585580633086a0abbf06dc1f895df27d1413682683691f0957fe24c8640a6cf13a49b355fda33652caafdc0412b6d57e60988356abef1bd4377913eab7f149c8d895bf269557d6072823923ae0beaaf9c5c10b9e19c2a74c20329d157c607b8064a0f3439483c82b51fa557be246916d08a957b60e3858aa1771a5485d55eb88d63722a1bc5bd286d57a615a8fd4abcf194c1524fbf86b63ea2261c7290e1912fe25f857709853ac68658eb106ce3efaaf2c2fd29de0bea5ddd35717764ba2af1cab528622a92750cea121560d9c7d555e1838a162aad6c7072b7e56b297ac06d0c464bd25d2c62317491bf624586fcabbf04c41ea55dd8e6a08b2aedc1b707ad51de6d094771e195766235808909450e7e0ad839eabaf08e414355d581aa1322ae9c053013557462ff82cb0451573e1ce83a502da0d5aae6c23f0749572e16095b4ab9317f4ae3c03f06910e5e0ad93aa872b0e5c1ca8550ab8b36cc72e55c3a352162aae0c23705f556fe2fb85f90a4d56f62ac8563197156ee23584a4ab73058488f926728c956de2fd91beab6b02c406555b390224994973429d853a0f5aad8c5ff0d95561e8d89586a01b40a480682b51f0156be23684e2ab5b46c422a8526ab57316c3138b90aac71174ab155a9852e0bf2ad3c6270b22111419255a581ee0092a39c6eb28e5568e1b38fcaab3b157c2c7959cab4330240378a1aab2f4534995559585523b42abec5bf2a560092a78c6df282951ce2af86faa77311a430b5253839e03349298128a75f0b641eb52cf8cfe1c6c3edd3310e1911de96784770ee232843ed813b02a24a6c64e47db8abe163c0f4935902ca4c944088809082a3084375874500fa542c64e477182ca496a23bd2cf277226046508983158a4ebc6428477184251cc52081eb22f61dc409d8125193a05544014771a59e4ee45628ca1275e321423b8c2128e629040f5855f0b1e4c940ae86eb101a1ebc4c1898116e632742bf936907ce4a3462844778abe163c6429325102249943b38a4100de1f6c642858f0ece29040378477193a157c992881124ca1f74404911b0ee24e3223bc55f0b1e4c9440887dd088a11dc29b911aa75f4b3c9dc8ca10abe2b14a788c21275e04ecacc53af8dd6157c2c79501193a46c436a93aea9e34b3c9dc8ca1158a53c4ab58c9d27b6053496781b102e2260c4c08415217953c62af858f264a55ac4088c9d101246c436a86fb0dce1054a788722a7730fecabe93b915d6310437594492a0233640aa95a0a7734ee4acb94492b2a0fec0f68939127630f40aa8403284d56561fd850f289204ec09295951859567636f9160aafb55f4575959d19b24f6ca2495a1a7720fec620815d137226ec0f69357109a1ebca1383e707ea4a3463b559d87f63104acdc6eb2a0155f69dc957cab330574a0154278362509c894557d8abe163ca24813b2afa5662a13c1e3015a509aaccc3fb154e4e8e2af93251022) (q (ReplayFast.packedGroup 6 0x131c3f087ed0cba457c05a8708a5830c44a98518d846e0a1a0bdc0e3231a19fc4ed817b2ace27320bdc72702f6275cab6963313a105ee1f581af0ad24dac27283dd228a27441fc87c30ac6188429b817aa4df1f248a2518d8e4e46328c0c4010a62038c4e7917d04024d4c55d8ac50c4249bc55f92c109da4604560526fa2fa2aec9a98ac50c420804255845d0e4e4a1c9808541263649ba3f4c7e924694af60d783eb257a074ab19c56f09ca16aab18c2d12c5f19742605561aac207523f5c56324021fac37d53ed8de6104c9f653798a261fec8af917f109e4de2b16c6230df158ae37583ed230b461437d5189a3120f5cb14c659097157d618d8426a3332acc558844524024664289533d90124e328c0c44523014b0610095f4a40312ac99e479b857a1e6c3e240e381c61c9c385870d0bee06dca5f94d925820ecc6b19200ac431884a7b55a187ae195c34782a105b213f425c858b1a9635c420d8d68870b0e142a855898e56478e20691e2aaa735b46a882b91af5550e29a9360a93315bc23384e5093d445e21f9116a82b49943e1936586220f8c213534987c63c7a991d53927051fa608187610fd14c763ab8102a403162c32892ad2401243e88c84b88da719cc9b040e381c61b4c487932322fa1c9c385870d0daa17dc9a4865d0e4e159c18d9553263a10941f3953d0e3e193ca4c534996ce4dcc50d5323921e1a44393870b0e1a1b542fb932326ca1c9cb10936b0dc24d2427e536582b64784aa9937318114d26437887126e22d9c38d86f314354c8e34892470a821c6c8a0c64f228128ee79693730765243e48792cd16ce4d22487c90f0e4e1c2c386932316ce28ec56f9349a6e6304a991d62110de21c49b28a329477056c5b38a3b2aaa1f0c93291eb26e6568251dd3731771243e100935326465622369d2c501c511f62fc85ef0939038e3698943128a056c2b38727282a28a4ab58c4d0a0e15a4a44936b232e243c628847d2602311c2728c4b0956038c06a81a9272e162c37992ad07661944aa1490fa59a1cbc9b584eb121d1b4e369956b28624dcc60e46d3a82a1c9c9b593492c521b4c272943126e6306a369c72726d615a48cb850702b628ecb15847d12d6259ca1886d3182d58ae3938569232e4dac283887310ea50c450e86d38de654f438d84d326e20e5437086d2ac5358a496684e5192d58a6b14867f14754d262b49415035e038ca189373143928ee0ad8567147631fca18806f2692306ab14c15b0ace2904642943100de30849a4c17f0de61d8ca9e919b26915056393856722fa08049a9918d248e52242a0871b0ce658a4980962b282a55b463f562b9902324c31084ab2c4958a664e9415192d05ee40487dd0e0205ec23a56278f861092982c6f32609029637984130149588e060914c9b0303546c05621aad628ba9f6c72b014948d633084c0a33b467408151819e8a48d47a5467f8e5619fc27593ed230216aab0fc67b0e561c6ab0ed14d0de657aa23ec47d23c2110c36a94e4ac37110c25d51e18ace01bc310817f23c21be2487c15b1452311c625806f01aa117448755f589da4682af2c2a91f75578e18b8623103d57760b083f8ab171a9417f550187d6587a9c8c535098d2b0e2218445075230aa3d5c0bd01864532072c0e504720cc48eb82fe8a63100429887ab07664e445618aa507da54e42068a9507c6427a9c8c7ab08020ecc29881b72a0255ac5b38935126e30ec283946d2a7210349c88c4117820f541f18661214e1c1ca1b91152b7d2d9e1f6815b215e2d9c21055018a621eac20081b712fa25fc60f86eb2a02326c283840d0b1646241ea83d7054612e434787230a821bb4956911527a71b8c92b4b678dd6056c5b3836b06be4f4ca324b678dd6056c9ab8b67073d51b6392946ca4db1c9438547ab8a6206dc20087ab1586102437987231cee0f5c32b8aeb2a921a3c16c82a1152a12e418883e31a8e162a3d5c531036e1eacab5926d08121bcc39183d70cae552434782d9054212e42c5850719b22fec18883e31a8d1eae2008531036e10141eb87ab0a0e0a8415186f30e46562c2c553e58dc619bc387526d8a6239de39292b28a6310042988e77189e2ad44ad89591822056c1f687db18ee42bc212831b0622579451850af8dd6159c3df87c30f5e2024932837b26ae0d940be47db8e4a1f6c9864e778a6239dcaf14f21a61a1c943768353210939de2988401258a1d4ea188c1e8b074c3439293310e1114c620081cd0a621bcc20980910e461a3c3a985830802313c55a8531012231dc37984130e461a3c343956b18e2141c73b81a90b1653b425c80bb215e0ee45c88f21215a0c5c0939044a15f08dc19882fa9cef1bcc20987230d1e024463b8401189e056c2b3895912b6074495f8773062e49945c8817d02765884b114adf8e4a50ea2c1c1af0a62160c9628e7713b245143df919b0de6104c0e9872301aa1a3c56f4e778802160c962809107ba14c42098e770772427a73bc6f308261c8c34780fd06ea091c11b90c71fe613e423780971c02000402595dd0e91160e2008531039a2b0c2b386f308264c3439184770ce61a3c3458c95282a326c73b85830ea7081c27f8f3e8b07104c2c187529cef0ee45ce90ad0c4613e48578a7d0c751d4e379930d08ee104c391868f192a12ac345867312fe25f4b10875327c9) (ReplayFast.packedGroup 6 0x288c1d886eb07da0584a368e7d14be0d0c18b95568f530eec1ee834506a641fa31cc57324921b8436a8a7d27b6141c443888502d21bcc6e495eb08d2459442185d70b1628c432c840907ad145e0ac80b508624f6c0a885070fc2288ca189323146110c60ac80b51496145c501950b08622962228c5f908a1145e0ac8a4b016a542c52c82332a2a288a1b9c56326f10dbe0b483ab03450c960fc815125b1056605a836f012a15cc0fc840102b24b64a738151029e0c941d892bb0a9a547427a9524864b02d4200836f03f2056496c81510276539c19280950ae605a41b985590b221b7c28b915f109e1be430c8e4d0c721ea40db94bf2a564d5231cc0c70c711ea65c893a518ed18e62c885170ffe1f241f583dd0f5a107c12b955917690dce37980b506de10040fc815925b205440a7813b064a2ec406391ab17f60dcc1f18309043631c40db84091f0e4ebc391437387ba2ec45fd83090436216c3e087c50f522dac1b986d50d523364311960082b30c9405a836f012a15cc0fc840127ba246c0ac813b0292053c31c85590b221b7c9fe85170dce1bac8af8935126e213c37c8619018e02f49aa8bc1222e37a442e95d90aa2048441794c32aa518e604a857303f226b44d780bd26aa37a45e34159880202d4192836f03f24f7448d80950ae6031c9b4819f269a18e4584950102b22b0c375807d27fe213442c87af0f924a341bd8bcf18ee0d74a824ac38ae607e404a93dd2a1a24d449b9354923707e40a88d7f018e4da431c81592a020f3c4ac8935123626e494692cb2a0d0f3e194843d08690dbe05a8b7302a256f409d8325079e2b0c1b786df27fa1bac61595a717012b0e1e78325016a2dcc0a895bd0276100456185910dbe145c3ff915f0f92213c37c833f17ca39dc56f8ba697cb2ed4ad38cbe974f1b7c5d395ab2b4e58641ee8be50612107a561c3cf064a02d45b98151029e031c65c8bb10c4e1bcc5fd90b523560f8c10d8e770c823eca1e7c325016a2dcc0a8814f08a656f409d81f923020dbc9fe86eb209e1c945618f4886df56f465c8c3b06de031c5fd436f82c20fb4375836f18e206dc1e786fb250a1b543d8d26d19b10f3e42687af25420dea1b7c3e302c20fb49468345079e1ec43d787a90f7e0dbc154841ea30308cc05a4b73816a07e49b480c7064a1004896950b2b7a2dcc29890b50dbe2e9cad38be518b60c2442d87c310124e940488cbe974f2e9cab68091176942d665c8bfb18e22ec410d86270612216c3e187c510122dac37c86d50d52580466c46a98e4a1c6ca918f910d521c225b9d50116124c3482786eb02c22dcc03e958118b5413e615956d18812c26a808bfb18e230ec0b0928d0f5e1efca83930d19b10c9605a81f908020c945848151193616442ac813b0dbe145c8af884f012a4ffc37c86eb0c32307c9ee8b9d0c463284726c4f50e4a1284a0b882f0cd61c22584c0950ae625fc4be81f92b090c96200832501692a8e1198b9c864b320c551813b02a2053c64d845327fe164436f84452ada1bac1928ca1183e189c3928b9d075642d2551c1f91906542c64d85910dbe11145b983250dd6189c60f85311739216e1f594fa8fc305a404c83ab22cd18e60fc92d90c6e216a298c3ab1611131e09d93fe82ef15b492486d5108502d6200853102ee02d20bdc31b0c42207a0bbc17702f6038c26387270fc22a8c8c0863927c6559c3938ab715620c6c06a937315360ecc1f6904f1c9a0b848585181a59a56245564aa38e4e19fcb1986388fc3038c0bd8177098e1f8433f92e10ac62acc2c886df23311f8626387e12ada559c55947e1898e559c55b44c7a862210c36f9373154505de393870b0daa4dac263817702f603f407188430fc24b34ab38727156e2ac444d889d063603549b995090766556c1708e4c8fc3229445187e0908706bc1f583dd0da614b41fc44eb89565752263c17701c613ac393936b09ca131c31cd5671559131ea1884c682ef15a40bd80fd01c611bc0bb863909fa1fae39385aa8c73038c0bd817708de1cbca4186390daa1b8442187eb036e5364a5f946c8fd72ac444d889d0fd61b9cb0f48438ac61b4e1f581af07ba45141fc933d0f8518e6397856929ca495c3848155121905de2b1872702ee0c6c3108843084a0f9ca9e870d0dce1974aaf41778ad21c9c8cb936b09d6141c45988b10c722adc0db81770b1612cc956463987764dccabd44eb8e5e13ac9b5417b81c64604071817b158216442ac8727088a18e433f86d3157d18e6560846f158a1c2c38693b50bee18e4977417b81c605ec8c0cabb259a559c9b98add955650c454e417b81c61c9c9b5889f114203f4237817b0fc351b427e417b88de038c3938569232e05ec562862126e60ecc8608639a3fe18e2369d395240105ee966872f09d62aec9b58ac1088a4ed487f40b5880214c4071918102f602d44ea86d32ace1f82369c727259a27442b1845d15ba275c8c58591088a2dcc28986e70fee1c6c96886d295bb2194431946c8fc32734a189373139502d6071917d04024d4c3939287291215042a9871b0ce602d45658acd0fda1f8455647eda6a6031caa747e18fc24d8429a937300fa532c54f47e18fde1ecc5b484c7a6e62a7a05ac0b50c421f84255845d2c4a131c32e87ef0e12202497147e1aada2b7205acae115ce12ac22e8591088a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c26605823317152b0eb168317144748e442c49ad8a5a4e32475c68f2609221629c8be090bb14b499e484f81aa50f240fc317084d1ffe1f591448f630c5421247ad87624aea3cdc55f27bd1c0618d83112a72284a354d539068118e63108ba486e706dca81421b888a0dfa0bdc3dd083d02d609d936880f701ec05a81598e4e0de203dc0b506e61b54952807b0c7232e40ac821b0d5231c40bd87b08d53056405a83730daa4a9431c821b0d5230ec1f681612a722fec1878ced28191aa60db807b02b2086c07e86f32566102439295a10e4518e636f837380f6056410d80b506e61bac1f686390d52542c3ff46a9aa7222142b19185061e542c5fd463987da18e21b9c07b016a1aa41b9950b18750dce354807b1856158c2c8844506fe0dcc8af8621109e310437d86e726191aa635480b504361c04119884317211c0603d8159043602d4123831510ba316cad585632b4e01c438087ad18e11aa637980b508122c24391807b02b2086c05a86a92a162e9a354c7230ce61564ad386a923ea32fa1bfc5590b22144a03dc07b02b2086c05a879b06fe288c0b086d5254a1b7c63889af135a554418d858319b10dfe1bf815904361e6c187831b0436210c5e78adf18ed1ffe4218c7086ff02d40ac821b00f61e6ca80881f158618e40b086eb230a109495f885d0a521efc0d4895912b62e4463887ff23361ebc04c93db02a231ac0ea837f06f6119c347950f019a08ac1a188ea8c73058437585590b224d7c31c86fa9587210c608479b816a1e6c36a92a500f6056410d953914460fb40b086df17f60c3c2128c1f257d288e36a92a5283523ae9cf952900491e6e3cd807b02b2086ca9c8a2311d605841f686eb081a10943df87af06f60d0c8e14a2381fa2dca3cdc21b02b254e43cd88eb861e0c6c9708c008f37156403d8159043658aca9c840d036e2f04561866107ae0a3c1f1879b2aa9207e03d8159043602d418a8a232a0210943df919b11d61b54952881f18e24ba461d481f8daa540421287c310121efc8cd8559103e4ba4981895912b6188c2c18c76903f24dc49a8c11103e160c3118c4091d70c54a8084250f8620243df919b10ba2ddc37c8c110c46058463b81d5019a03544758c6a9447056410d831500f602d451186d5254a2f6461d83ed02c254e421292bf17f6307e3e0857b0b021f8c91a92e119b12f6636f8a2295874b846204a2380f6288c123840100f60ec40ac821b01fa1034a9c8ac307da2dce61d850727b64e0a561c315048e03f485890450e4a0d02511c55902b2086c18a840d2a72288c39186e7230a1bec1f6885917821f24aaa4a238ce62ddc34083ed2a32310203dc0b500f61b549528a230dbe2f62511c0b500f61b549528ac302b2086c18a8b7318e24af440f80cd01aa188c6688a2311d633625b9c6df00f72b0c10d80b516e601ec4218b9118e205443f0407b82b2086c18a807b10bb2174296955080f7056410d831516e62b0c37980b50ae605a463885071b924cac22d8c6b01aa12ac26487f50f9210941f3807b0e452dce561821b16e602d242ec3eb10b901ee18a867316ee0fac340868f18ee01ec6354b7390862dcc1198b9096e74c1442186730d02546463b4ac38de602d40b48573036e1024561850716e52f962559234958710243798723016a086c0ac8ac3174e2f661198bb0974f19cc18a86810d1e3364668807b8c46035403d4b77862a10945d387c30a5a14a45bb4ba7862a10948c287c30a7214d45bbc8090ffe1be43118a229587102405a86f30ae605a40ac821b15860e945bb8b0984662c225bbc723036e0c5416f8d4516e74caca194ac388121bcc39180b507562b0c584c7230436056407e84010d0254e434782210682559427f83e320a92b0e339815904360c54a8c8a2301aa50f43fa8aa38ec2040a511c6810d1e334a48dc6df10852216a858cb890bb554429c918490b71bd499f47ff81aa12acab047ef862a2ed23a9c2c52b69086e0ac80fd08021ffc10d87530ab21fba3a9c15908021ffc10d80fd0ea61fbe64d850727b64c8a3a9c401016a05643ff821b25c211dc3a98c1f0dd606dc07e859100fa213c3f1840d2a720f5403493cd246a142c95547538ae6216c37984090e4619cc55186a98c460c645bb44eb854e4e0a10dc401189e086c64d8753016a05443ff85732492100442d815902d21bcc3f084eb173a1fbc354880915be1be431184768437100405a87ff0ae6216c627855904364ac460f421b880202d462782330de602d42ac84010ffe15cc42d8159173a086c3548adf08ee0c649d2862310aa2dac983869e8d5303f403483e1061648a4383872508ee0d0433090588437086c56f870f08ee197418c93a50c464b4a10dc0fd00d20f8410d830b0d520d0482e485b8daa1b7c9248c9a8fff05642008c830ac625fc4be80b52a16326c2c884450dbe0dcc28986210fee3284968872524024b3c64a44eb8a0e3724995845b09d632523d6c855065245fca3045178de62f62218c56d02a224448b6836e82b3056428b8a2302c2100451f83ed0dd610c452c807d27fe18e642688590f5e1f241bd835d0841145e37980b502b210c452c8401147e08cc5018517146239dc2048a5f0e4619cca8c451782b210c452c86df0802210c51f4431816a10c40ac8887110a100451f832902a2145c50187910c72) (ReplayFast.packedGroup 6 0x147e21a833f0126000423787251b424c34373912d24f63d24021851f121a1c2293dc56308e64c243c74f41a4864b9c2bd9572976b53ac78f4b9387c610825c7d2ef15ad19d633a87bd8f7a1e3221ac7251e5a02441d9433f80023d04991833f086a0ec498d443588de19aa19fcf41086a4c8c000856308de2e3c94a8bb517220cfc1fcc1af07d60fe25c7c78f1022206440487c917264ddc93d86d507d64a9436f8b8e97271ffc5c9527b90321f2421280c72ab13d0621a8f4107624c627a0c7250de63d0438d51ff88ba1e3c7acc80d25a24d827a0cf530d4e1c32614c07b1755221640688112336202497981d087f30f748a283f9110a1f0a564cf5910211b4e02091aa886b4c8c000862708de10d493d86411e4a0ec4335d29518524ac221ac0010c4e11bc33586411e4a0ec47a080010c4e11bc33586411e4a0ec420980010c4e11bc3358641264647fc18b8f051e4a0ec43798169252a309439186730da6256c56486df086a31c2369c6d30f1d47fe000862726464a548ff522f87ce48ba8ffc95d12be31dc3c78435102231cc7acc80916e519ae3928f5923fe18fc33585f10e114cae331880b10754c8e1dc80011e5a1c9498d4f4187d6104c7a0531b88de190479286272633031c9a48220811b1c94796400180024a54046527b9cee1c9494b4181812a060493d952f00493d7e04a8f5ea51b4d9490f912aa4f715cca054c25842e084c1d34001800202346148c25178e2b3a612c08d000230a46128bc7a6d205440a78573036e52fc05e8149222e547408784f529b254949088de92a3e49ec5e383b0a4f70e0c9464c29836e52fc9b494d924f530960468001036e52fc9b481510276536493d92b118521ed46124c298abe163c992880f22be1ed4a788c28a56306dc73b84090de60f5c39182f105b204a434784f89ebf059c5e34ef78c461a7a61dc53900f91eb66628c330e8f156436f92b08c7313d4986854f0e8e1eb20bbc2e52609000677b8177011a18e40008f5f2862210c49a89370dbe10d461d4f5fab3e4f740a888430dbe3364af18bb09def05dc65dc07b18c52b2663b8b9115860f8c1958bce82ef05dc31c43258dca4f3a0bbc08d064a05dc1f581af15921ed442187ff0dbe217c2c78c3095930fac20983dd1e5d0c96046832500021ed456493dd181e304c89588190f922e269b280c717712b262af92d9027648343d2c55f171e31cc3d28c0e8da72b244094325864a0f3c9ee87b5123d18e6046800117121b4c4c8898f086a50c4ade863918551b4e2af863928621b4c36a86df254a30a231cccbb07d6104c11986410da63d0436a86df254a18e265dc6d30daa1b7c9528cba9713316c62e855f0f6a30245c487a5a60a188c18b86730b420cd619c869e800305d407e8691066a02448fa87250d024c347968f0d1ebe44b41d88191048e368400087490e9e1cd43d293b306423b8c173825f2b2a3bda5c4cc0904662e22564cb6b25b928ee03d8ac8811b02343938a3a941b1b84506408da57e0232980c24f27650236046807b26022b5a5d6c3170c462eb2980c07b25df4b14631408d811a4afe2069369036e4afa5ecd54b23610236046855f15a31684451c8190f921ffa046c8a315a202349778ab68f6b157c1f693df17b20d7c3da52ef8abe168440c87c926ca4b8e0638a88847b08f4a8f52dd8c460c5c34f52d388ce53f2041c083259705cca954ad19146157c9658ad0a59f085c10a83d2a5974da40db813b25ce4994408911d0af6490c1f392bf87aa04c4a3193e895a34b1456852bd808256c2568c08d0abe2b442d0525391d631a25b3c6e119a52b462af881124ca4b9c40c87c915a22d9c09d80c724a64aee9b281471799494e53e91b123da1b8421e93651772241c6694ad18276257c4ae8b67028e304c639930514fa0cf68f791b0811b1c9479683b307721bcc19e808d07121c72566c55f24a60c1c1988f23076e4c143399531277a1a7a451cacf11462b3456880c7151a0f8c1888efd254304847994acd91464a84566936902764b9c9328811223e44aca318ca8959b2b348cd880d223e4b1462a4acd82b6482c62e8acd223e31525bcc0cd16f12b3640c87c9018e4d945e448a3a542228c5668acf80f632aa566c58d2256203440788112336457c9329345159a1b7c96e9368959b2ab49748091153d228e95088a3159e4b145b38c5b1cee30aa451c8a3159a4b145b38c591cee30a2451c8a3258a1684408881924ca1f24973813b018e4da45e483e30e4a51f421048a3914a228ca36525382b6494a950c55f0ace2b3a946c6f308121c8c1d382eb07b549b62cc807aa49304ec29852398602480602e82448ef31fd43bc81cea3fb01ec647519d8966136a3a3c54b0a8218dc3a35199953a2b148c5c6eb28d14606375949aa2db056c8a881cea16b305c9748c46a163014c012504f87da058495f5045846e54ea726d19d03a535fe09d93f69a8b1f24211483190625594aac8a0499db4b1c21347778eee0742669d22b2609334611b86f308260e9265cc6270df1325620283b2975b4c6437c4ba1974232b43138bac9743188c3108ba098d710348e14c1f86360354a7a4ba7a7b6585caa547b58dd605841bd87b5249647f45d34be187da564c8c1842097b3564c42688572336492c5d3d131174b15ec9924b778f7a1e0a5b9c6df0df1)) (q (ReplayFast.packedGroup 6 0x14c22cdc58d10ae492c2cd46398e4619cc8b7868f19250dfe2cc809303020004046959d06ea2f941bf823317350dfeace8c9d0c42157c2c7932510262dac94b41818b32024c237950b0119024e0008b93011a00040c08093012a31f42c7837f07623cb439292b117290dfe000808d0302025463e858f0126259c04883cf17290606046800106fe31f431c927b18321bac0c091f9191506064b6896f1ebe060231cc0010c72323c046857312da2e5c96d813b178e0f3c6454bc78abe163436f92b92c5918e6046922f27ba18e21bfc08d00022f7c93d92bf25c602342c7855f00024c9440687af06fe04ec979929b16d22f1c62652f3a53630721bfc55f0b1e4c944088809101a1ebc04680010e8a0dfc04686eb00022f1c5b4807d18990dfe4088809101e457c60e86df06fe51c437c52e3982e320437586df1edd4afe000808d17be49ec0468151011a15b400092570daa3dbc3758923079d4ac660b86eb2b063dba93dd3dd2a2614c42b6813b253632025efcbdf0b1e000493d92b117293bde64e8ef717354ac600087ad0abe163c992881316d602342b992db02764a6c0008b9b0c464a5e9719562972b157c5ca8c8519021b7c99291f72c5949ee046856d02a24b6a5efc58f0abe023400080910c72305c3758bdf19024ff43a3813b26d2311a5efc7250ada2f7c36a949aa45f1c94048929697cb024460e4ba7878a3bc23f6c823270a009221ac62326050f8637385390a6a1bac0e88c1907ce1c8c339868f26c2306a09bc6f307ce1c8c34783e1157d02360468137086914ee5b492af29ed04de00081370b321c9c3f6807b2912322c624874726e6306209bc0011726157c09b8abd0b1e51ec406880f1022204c3d787e322be20245b58be51576025c5d38ac10dbe0dfcac980c708862a7403486610a76186425084e912062afa5d3c097113e22849ed92bf15562da454e86f3259654bc8b28ba703952f960008b93026e2af42af947b10262dac40687af0c424afc5558b69153a558c330853ba60e1a6a1f0d30722dd04de0008b9307c204dc29d84e90abe168440787e3000249ec0638069028e322c6498acd8b1e2f92481c4ab098114ee2af800124f604ec0a39369018e14ea09bd2bf026e157c2d0881124ca202453e93db0ad6056c000921b25ce04ec06391b123da01a48df86d50dc211fc37d86e71b92240c0b695c4920704ec1d98c1906a63cb433095ad120504de95f8001026e085c108896d0b1e3c54764836106c64e8a09bc69129c2157c53e93db0b423c8c40883b324ca1bcc973813b018e565c0e591bf026e39721f0c00117260f842af80010b42204c5b5881124ca2024406919b25ce04ec9b480c700d24e046458c81189a1984310928529661a6c37392028a77157c2d0881316d62044932880d233600046458c4d035e2b321f0c0011726157c2d0880d23362044348853b09f20f8229dd2650abe4b9c09d93691ab6311c85a94b30de648ba1f0d26502b6157c79192e702fe0ecc09d80672562031c6ad8069188e0f8479944358a76000421a87aca5d7227c450959d28da2b028fecc1725d630725d0c1b7297d023604683b90d2247f42cc917d00f61c9c3208ba1218147f60008b930abe00041dc869123fa2a0455e86230b1e3c949928f230c8212542458811101258b436a86df249a2b028fecf2d0abe00049798b97223e204493292e702764da4063806923fa198479587071e4d4bce2af86910002188c79292f324f6031c03494af1e4e19840a38c8aa5e719049ed8a7d0d9618ec76186f10c12183c3918ed707ce092c7a08d9302760ed48f652ef8ce6145a971c30d2c0149ee9739265102249ec8958c8aa3fb0d941b68f0f1d8646ac114800d0b7a0d5a771c2b11dd50236000853b1dc60edc04687aca20350c46284ee38a7600045f0c0910f592e4e03d8c8c8f5b11dc647466ba3561e440aa85268a7700042cc910123f9147e76882491dc510c636a959287f311144cf433fa5f214ea000c7ad0a3e00042b1846f252a0cfc03d84310c420fe43359369018e05445f68cc518660f8c36f8be087f301ec1fc8c62886301ec665433f8f5a0cfc000856308de10c4a3485a10a721bac40688111032466c40487c924164ddc36a92a50dbe2e4c33580c726ca2efa5c9c233181d10c63d6833f0a3e00042378431172619ac3da8c349727158c5688b92a5771f1c92585a097271ed41198c128a2b319442186d50dbe4a9466344318f5a0cfc28f80010ac611bc2c7878f101e20648af87c9086219ac9b481b7018e542c486813b07aa14541f38b9317f910c63c788190f9211bc3ff87b52b3a304c2188c72a4f7447c03d4b8fa7ee1f0a3d6c51f257e1eb2486c1312af11eb619f83310f5a01ec48683b3171e3cb2486c7ad12192e3e3938b8e921b01ec4864da18dbe212a486d373171d1eb600085630f5a36841d9957b1df62434a3485390dd621848a28a9a9b43368420993051dfe19cc1f58ab70c420cd43c74da19b421ffc896c7c724961e3a6d0cab706224b8a3d6c0010ac6056c3d683b31df624347a08861027610840e581b306a20d74787490d88363c7a3d6d3050ce61a3c06392c50ac61e3c408881924ca1f24973813b0f5a356c95d47ad98da47fc632451fa5c2147c19f84352202000423787251e5a0eac98685410a9e01ecab887ad18c5) (q (ReplayFast.packedGroup 6 0xcf42c7932510321f243ff846117124c6a230c3b30abe4c3479091f50dce0f9c19e858f264a204440c88090f921bec1af8420867b302c9628aa083a304dc0e685990802081c1d9840d023e047485190ad0836411a09bc401026e07e40e8833d0abe11842c7932510262dac408880907c216641199305012219cc34787ad0a5e1b7c5c38c97274a06bc7ff89fc8a5f28f45cd83191ded11861f08599191644ac36f8811101208cc0488b972c5a1eb21f0c169254a15b437186e129b60cfe3798413184a334a19ec401026e07e40e8855f1972163c992880d1022466c9688809067a4ed49948c07035e0f848fc433d880204dc0fc81d10abe32e42c79325101a466c408880925a24a9436a9593180e06bc1f086fa83a3157c2cc81d1043639dc28b87ad0ce60cf42c7932510262daca9c823300d249f4a98830d13f90cf62cc8e770f5a05a42af8c8b22561b7c4088809274a2e5c1d58cd0843754e420692e123864f34367957683a306dca8593db275d04de200855f0b3207341038a0d026e4cf40d7821b17ca50c42c79325101a20448cd92d110120cf4379833f15821b7c8fc89ad0a6a07441f387230ce61a3c9b08abe867f157c2c7932510224994404880d25a2466c0d7859702b64e049ce81cf02fe25d44bc813d028601249f19305192619cc25593610a5e118406b85350a661c1437f86fb0bba1d3219ed3b527022a7210dd33d0abe2f94a18858f178e4c94ace821b101a30741f392d10de618e209bca0d039a166420082070abe04dc53e856b067e0cf44508abd113e163c992880f0fc64f8c6698abf0dc212aca30433d8802283409b833f0de615ac53e81cd0b32081c2af815b067a447c406881123364b444049265273a05fc09d8067236247b436a86e1087a1bec37c85350c324cbc36e94b307ce1c8c339936112e248aa36ec94319a50cf62008a0d026e0cfc2af85a112da25bc53e881124ca4e7409d833d26090cfe56e855f1972163c992881124ca202440692d1233615ac0ad921b273a301c09d81af23620f8494c4137941a1664200855f067e1b7455e8abb25d62aac2c787ad035e4c94310880d110a4b4409b46dd88021664506833f0de6157c2cb815b17c2163c88f880d1022466c9689265273a05fc09e814301221eb46ad8969188e25940d781cf00924c14339868f18fe480c25580d70a5e118429a85330e0a3dbc36e874c97c310042cc8a0d067e31f46ad8be0867f157c1d98cb90b1e4c94406919b216a0cfc9759198867f157c9928811101216642cb815b1ab6446c3d68725261a3584373833e941b07342cc8401040e157c506918b17ca163c992880f1022457c404926523fa4a9c56086df0df24be430c8443023e506a953c40923860d341a581b70de652fca6c855f02b605fc03380bd01861eacabe92f6a3fb157c1d991fd267e2a728fec55f27024e7460e9593018e1b5441c80c325b5462e5068401039a1664103855f17ca163c5e393251022204c3ee8b6b018e4ffc03487250f5a51a4310918b0cc214d48fe92ef0d352f9655e9381191528362008599036e52fca6c855f0a0e51b42c587ad095228342c79325101e20443f1880924ca4624953856b17ca04ec9738a9d2b261b54a30c70f249a1974b0d5189836e141c2c584090a2e1a3c8c452a7880207342cc820729b206dca5f946d0f5a28342c783b3254e466455d52a78abe166420094d9036e52fca3687ad02b6356c60b86eb254e047c8514a0d8a0e162ca5f8abd1ab631f453e9461183210243798517231228349b854619ab631f42b5815b0abe486c9ba541b822e1282a0bc065265950361f190a2a7ff1c34063811f023a1194034946b21ba4ff615a8fcaa7c713a49694a01846628029eec54b09c14ef62b994daa76b31349748c1ca4072aec63f931f24064d829d7c40d29fd1d4e01e8752a73b157c973539587da10929c6c95d26ca241a9c2c15b2aa14de611992e2a6ef1b54a02469b8c421a6a9afcd69055e34e29aac5bf0ba21b9264bcc97274a2e625c3cb8718a14d2628586e4a68f0d2ca944b87a74a2e1a9a2c08722cd4cfe9948ac0a67b31349c08aaaa6531b7cac951378ae644da991c58d26514c6e55392c518254c660ad9464a41b157c9068c3ca5f3163428952f7a97e5572979c31b061e2f0a971c30f062a088231bc63709394b6eadb870ea57f01bc22f4d7f88ca1c3a6adc55f0c4216844088d7f1ab503c607895a4a573152c03252b18f9e209a94bc0d524e549f61899530a4e749cc29b84cca4f71ff417e522f881a4a228fbc77523361fc4406947f09913ffe2c79325101a466c96884ab17af03545eb4f5f839e49cc2bd92d1101a447270bc77523361fc4406948089df13bc9a34cb9983250c46244525828e14925f2d39d23d92f7e31784a08437163c2af821b264a1b7c4068ac12bfa313210dc58f0abe4c94406880f2336457c10d8ac1296631325e3cabb1902056c97b4b95869604e25c9c6df225647dc65c4b6d9c2e3f0c1258ffe86ff0cc45b64093811a0004049837f252a32322cdc54902ce49f21bfc09300f50606115867305fd024e000818106fe024c60c876b1915024e1bf81810b32024c2af80010b1e56749928c1d10221bac4049285193a157c992880d0f5e2da49708c4c86ff06042cc8093011a00041bf8c8b0dbe166c65c8b97253a) (ReplayFast.packedGroup 6 0x1c3c5ba86d5235e50fca7693a306ce347a9a3d33f07ce255c348926d07d627bc347817107ba06c427f81e71ad253b299fd33d10321f242128701228a28ba99ed33924da2964992855f14b94ce69368a590b1e293a978cc970e4e1c342fb92f12a7949b69368a5c94270f8c509526d949e2b4493689eea65f102c8ad532383de16ba8f9c3dd23e54c7e20b93589427552450952038822480a98dd0e71f760ac481453198ac24aec2104ad183de2b4297cd3c70e4531a6a3d8c6910194bde78f8e5f06d63caa977c64926714bae1538670a5b7150c1c78e96a4eb0d841b28ece9f3b3bb479783bd07963baa7cac5f32b8d2f1e5e386ca9ddb0ef41e28eec9d5b183c74bc063048a01842a84e91892649d273ccefd04923b62736ce6d25963a441b4835b1d2d39b67368e791f720d947ca4e7986ba0dac7ce4e6d9cda39c41af8e789d234b2c74883631d594b2e1b6836706c2424295bc0130016026a953c191032a072a94cc19b0936028a8c5c02b231601da94bc0a923aa0364948c7550f294a363c6879724fb08c400182928b6707d42d952758be618fa939c565252149a62b99117004a021c24f4403880607fa91dc1eb22e9480e0b880f91fc706c40f34f9f88224d6278ec24b04aa3f8a735ce6b06c23c7274cd2090a0539ee9018e991cf60d747cf4e9986ce0d6c74c52039f763abc1b09092a3fb383423990d2a3ef007c00880caa36717f49a551998966138a888c6970d3244428c5d4b10439454e2af93f8a25f1e4436585f5094543cea458102997332e476150f1a0e61a5c88341538ada054cab750b58d9e0d4a0ebc1af02c20fbc0eb50a984025222841c72525f93ffe0e4942697c34d640d881ed2892511c5f04fbf8bbe205c22487cf0f0d3c8613e819501352e962f687cf17493bde76282a91dd53a7e20781bd286511ee296853708f53a6e0de915324b139be8418fbf2151385e687858a9ac3157c2d04d45806e089a668cf851f4a09447b341e38362078a65ccefb04ae3c9264ac3f31929325e393870a97af4b448cd8bd698d316542c7939298ab10640494be583620fd4a25936917c34fa40aa942692af1bcc39149538eea20344a9895683ab20340ea4bc7801a00241aa85c504892e960a3844a9713016c02f855103260eca5c3ce9b1d3e0da47374b09863649c42cf48e987d606bc2af88e9263d074e0d783eb03a51fc61f587ac83ab07540e9852d17491dd6968919b252d13363ba8e170fe214a426649578b3e16842bb89568f5b04f440687ac95cf23a4a594adda9260eca568c727247513662c484d895831554a024ab3837e4d1a53fc55525f128362af95bc93f7155ca7c497982124ada2bec5732a1901362be804c92eb084c9dd49698ace4e3a401c0c3100525962ac9408909f157406a884e92bf43cc878869321dd1eb606a87ad0b4215ec2bb852903a649d4aea49578a5a1de24a9c57b0b3d1de606a87790995246e3e48424921303543d6859f07ce2034391919b25a219cc93948859a8a2062427c45d23ed1eb62cf813d10191e9620687228e9b49a489046dd84760a2a31cd41f2bf61c3a2c1c50d0a160d52299d5a321b914562b093de88b71d8c932919b102244742bd931e828715549bb413da5a2466c06a81d503a614dc9b7413782b6075206bc55f026e01440fc813d0122035c0a1858f264a203440c881325a21f245b587ff04664c14339868f08b64b744fd884f1719116e519884f18d9050e3da8515260a19cc2af85a11026228c5b592dd161104f63da855f027a086c22d858f264a203440c919b25a21f243ff8a1b18260c6c21283e702861b9c29c85350e4644bc3478c0c82871ed42af91f90285116e3da855f15a2302a09ec7b50abe086c98686e723f2050c992858f0279050e408881910121f2437d87ff0daa4a94607413d981624ac49688430daa160a06bc05103f204dc10d8517036e10241eb86571cee07e42cc953904661a3c16c82a109fe12e42c588311a95014623081d1026e07342cc8401040e03f43da855f260a0244347867308b618e42c79325101a206496887c90ffe01445598533156101462af858f264a20643e487ff1022499440692d102b64e048f5931918d21e944ab8953027a050c8ff9361287a035c1238051236518e631c8ad512362aba31cd381258a318222dc13708c2074498280910ce61a3c20986f30abe18e42c79325101a206440992d10f922dac3ff86dd156e227444d8ab126ca47fc9b0943d25ba2a24556845b019a29fc9ed95371b911b7609b81cd0b321004103846103a24c14048855f0c72163c99288190f921ffc40892650d1e1a1ca1a867302b647ac033874d1ab64d94063938d1792242436e474d98da257c4ae91ff18ba1b76965932c8c73157c31c8ad1155d18e62af92c5129625346328d5b18aa168453e8811245649943709319027646c2297c55f264511860e88517036e10241eb865723860d2c33991891cee52fca6c81cd0b32100410381370abe54e441e868f05d60a8425c858b0a921514297858f264a2034408881925a249943e484610c724d945488533152518e62af858f264a20349688ae715c214ceaa191f88a5f14bc2998ad5251a2a3a2cbd21f26c914ce9c08461282a2faa297ccc727022b62230c15b23d60cf6033941683a304dc0e685990802081c0e8855f0f6a)))) (q (q (ReplayFast.packedGroup 6 0x3872963c2a710894ac62fa91bca5170a9c01b91aaa4fb0a9ca47526d80aa062c04d523d891a304c04e523b854e470290dcebd1d9a0acc762520d85c61c6a8ecc03f08aa46c41a45197a32e3b8e15d8ee2a32f3bcc1578f36a29f1adc8ec4ba5904e20ac5d2874f00f144b613e81910771436601c8bdca15f1d2477bc735102d36866d08e499c9243641558ef69c9336847728ebd056a3baa6d0c46518a331446d08ef305563cda6d0c2b9055a3baa628cee51e0e0acc77e4c4582ba4efa620cc3d272911ee23d9272987b05748574c35a2f64cb2616c15d243530861f581af2419304e488845293f717b4225937d0439130e26189fa9787481c2a84b8383f20002591c1510ada068a553c16503d2039c8ba4a25a25a109249dc1e90362485a49cc1e902ca03e48ba45ab87da0fbc62844c38fee4b448b7441da58e05e21ffc46f088a4c3c7a2421ba1e6167a070cc4501c20564620821b1646130c9368c3c84374c7c070c0e10a82086c59183ff03de4a1a1ffc0e1154e31142b386e718824a2c6208aa701c231149c08c3d0a8e086c59181b10b1612a42a0924d088630d42c7911f101e1f8c25e421b87fe30845538bc3188a107462088e90436304a20ec93912764bc41ff80e10766150439385ab18422a9c5e18a25188a159c2a3893912760f9c6d08c3d232e4ab491d8c13035e48fc8a783dd2486466c033806f00da04ec3df8c2d17061cb420e848b060e03fc14582f31c9148ee0db91d30e192f0e070854117862c8c91d8c4104024a1a91dcc4507fe47be06b809297870ffc070854f03d648f41d987151e5907fe073923a81c30ffc61080e1144a2f0c0ff8b23082e1c8c347927d18264ac48f783b307ba13fc85140e183fe2c8c49c893b03d6030c20b80e0978747bc62083ff184207fc59181b1186a36d440c87c9084e1094aaa83dd07ce2f0c8ad8c12a56307fc5918939127653cc0b2902d029e05245ed527d944a0ffc6108a1325e5130e0a88c450986035c9b4520d828e490a0ffd1ef1882311406b8c351b6a204493281ff241a30f20ffc55f01ae07fc0db9369242e04ec9738aa6a4db035c906d20d26d207fa906c50f027648326d0d26d154e368462251efa4da2a9c5688b232a7a1c9c1f391ef187a498442551ef8e4e1c6c49c893b0ad21c2c8cb91eea4db24e449d81fd24da2c8c0d88165205a03cc0769211039549b6622859924d9195632a84b893af4994b13452582b6275a1ffc3ff0a4a2c8a936c07b18690ffe1ff81ed127224eca24803b284d14962928c34834b37a40d245258a4a166420c84771889149603d8c44898731140ffcc1303fe49b461088430daa1b7c9528c3c83ff06bc06b855f154e23a461093b703fe130c36a83e70a4a490c61e813b0dc2072c8c794cea4db10642cc847718690e7610b82130739467e0de840f07ad458e303864b24f9207616682cb1f8916d639a91b7233e16d440e4b6da2c63db41298b6ca2c7086412c8b6ca05b07a48ba4dd3a05a11cc6e9515188e63f0286ccee51dfa0abc75f506781ae01ea832c4170e45418e41e8b74a08b02648b14fff82ce4c5a7d4c237208a1a0493d4f93a62a4c925f2c6df2c111f9e31187e6973f1c4c1824b8787da0fac60a4a5d82c255424fec50b06ad20c6464807b12dd0c364188069061a2e7c18989fc861b0c2c1868a4094b70fac1f68b7a945f4464517858a94b3418c833869320c929560d888c9118e4592527c90f0b15292636f81d0947b084c10a82fe8b37058c2cd4a2fa2d6133c25c4a218c1645cc3204a01a1b2435434990d693df27bca129423200d27be7c38fb5055a3de24ebc06d0ab64544a594839970e20e47d4488386d23e4a440c35f1cdd11867d0836320fd07c60f89326886709b4a514429804e1774239851108964ac431643f3833206242a84111832200d413e81112ba50fc610085ac83e700ec7ff41d194ba074438080b9147a49b452c870b0e1a17dc37286cf03e6275c2148461210a10cc8558a4f14420d74adc89ee83e702e40f98a3c83a302e451e81d103e707ec05c8a3d0e020fcc1f841d183a229740f98a2113ae1c0405c8a3d110622043988a59149e56e44f781ed17c9074609d80b9147a0744a2489ee83a304ec0f9870126d2297405c8a3d03a228020f9c1f308c3297438080b9147a0fec4f78a2f08c22802517c0b9147a1c04aef936887e30dcc38041f3817228f43988a59017228f438081f313de0fc452e870101ae0dca219c3f503da10ca500c20314b11c0638080b907fa28f2380ca2f0e0227bc510943114b91c0605c8403147902e652e80b90e02288499c926d14b2157c992880f10221f8c40487b52b2627bc36a84170e461a3c52a8a4f0e1e12acb1740b98e02288499c926d14b2151c52e855f264a204440495930daa1ed44f7841714021c4c0d8870f0b164be405c865101f212e2500c701144229745008a5b24da296499c855f264a204440495930daa1b9ca348a490a9615044418881082e1c7c944868f0e2213fc23e4a13837a4cba500c70114424ce49368a5911062204392930d266229742af9325102220249c395928e031c040488a5a8e034d1c5178a130e02275c99e88190f92207c500470182ea4d1c517933f07ce255c3398a5d0d224cf440c87c9267249b452c84190e0206dc8e1842706960cdc9f4865d040e) (q (ReplayFast.packedGroup 6 0x11d44688905125a44ac50788130aea2dac11992dd11f111d6a3d936322dd0fe61fc89ae879b0d6427c887f132226344c4912b0b1a12ac40692d126c214d48a98991131a44ac4098b6b2582244c96e88f7101e1f8c2c6832709821a6483787170e2641841f583e9119a24a450782330ae90d6627c961110fe441c6e586210c4626344c488f722561634255880f10261f8c5b583592582244c19390730d3213021acd1070b9a16fc34990f12346442a0eac87f137e270c4db912b10321f24a6a81d511ce22341f59507018e247205cc07302b202e445294d5258a233205cc07303ea02e410085bf0e4e16bc85485410e3645049aa8708817353540ac801910fe007c07d801100320274b0884410a121c9c2c581a90172219444888b301aa3f8472a40b988ba10f42b2835907d648fc3b988090fba0f3444688892486188409d84750df21cb428880b8879b01bc6c0435991ce21a4471806f0c4238820fac011003e07d49a9827595be032a0fac07310fe07d44cb800193220004102d4d5119900062af83eb035e035c4cc800110f107d60fa820510fe1574a3d880d233601cc1ac8275012224fc1f494d52246239a13ad4d50aba51ec40692d122de19cc40c87c9101e1f8c255858f077610f42e6801f079a00043928adf1e920a9445e827509810f36833872515be1c7c45e83e707be10821acc1f5040a21fc03984fb06b10e5e0b88fe286b31744011855d28f6203496884ab22de19cc40c87c90b1e0eec2ca87251af21c7c1e683e706b2426c1e38420840b08140fa433388261bcc1998fa8840b26946b0880d233653548fa809111a20f9c891892c83eb267c4df807b03af535446f41d5937e239c4cb83eb03a9023604d849e80e753540398875011a23d44c3887f119203540fa88a103ae05644bf41d781aa07d44508509087e1eb40eb83ef102224943ee94cd258615cc4b541f58ace45b2039c08d072e25fc03988c9278e261a039c72703ea23d44c3843d0022171c2df8019040a16cca4488a112d618fc05094c90c4e01cc70a4397a9aa261c8f788c883af10f4895832912f502360eb8875011a22844c394d5119207e404942058ae208142d7408d83ae21d421e839713060ea44b5808d12fe13dc21e872b26d6532487f408d930e05d4a6a88c900a202321cbc987072e1c0c49294d50a762322381c1d710ea261c3b388c902ea0234464817500a208044bf43978d22075c43a8987087a10fc30c862112d6538c04b897f094615ac4d341d783ae1104284858b0b32261c4b78011003201ec52a41d792fe21fc21e81d712f60ca44509121101a466c1cb41d792fe44ac406919b03ae22841cbc3970e05075e119931f124a232406a81d6934f4e044bd4703a9aa232236cc6d90e0518de21e843f0ade13c431b47218e424c8a4b9c55522c125467978eed1e250e5e0d78396910739bc4418460925f0c5c20f48fb835e4d72469d2c511bd22ae0f581ca90ff23ec43f94d511a521fe43f88ab17c64b144b948fba9b2254243fc87f02b226a243fcbe312e610f419489a70b1a26aca6a94d911a637844a88b8303520fac43f935d10be1ec4497823311f52f8e1fb895117c60ff44974be3935650c420188d284f709ec6a24bbda32e486a547c43d0651283e0b8953293af17742398e1c834f1b3c85a8db32b9e008c0d3496584ee56c20a1c13b028521566c68d91078a36523d4c15d28ca499ca4247a3a89e1b2a3b2cdad049e3da23b1c13b12c919fe0ae87a884072b4442a82030f4621549b985990402283c0fe820113ae2a3c2cc938f00d216643b1807b0eca4b3433f8be9266e2f8a3b2c59927c51d8e9ef8763180a4b345f3476382c249cc3b1876523361f8c898857b0b021c3432e84c117e12a3e2cc917e93af01a42cc89d700f62ef42cc807b00d2283c1f6831b272a30f454749d794321a4418d8bc502c25544ab38bd28f5301bc2b289d702fd1e8e42a9373160a477c4f087a903fa299c3d18b13278a2c523d1c1fd14ce01bc3978b1524c21e8a3d4cb1510aa1ea40fe8a668f5321549b98203160a05d49be869100d21c9c58683b31ac655ac9cd8b0f160e1c2c37087a8a3bf080442ad373252a1c9ca448854a2ff2f1403d8bbc90ab2b74796447b80de1884942885510ae45fc8ef847aa7c7301403d8beea7bf1cbc60253c78402024a9dfc41724b944e60ae913892cb1b7c3758964a7773a6c5b84a0f941e01ec50c502d82ca40b29dacc3d08494e9606683e703c54e4ea768722a71f2a3c03d8a98a66f035422e815b266e49ca9c6d46f07594e1e5898b150c422c2a9becb13259a2c2a427c4990a05075606a884f027a07529bbd0471fda09247d1536f9bb2370c1248daaa2771ebc89d529f9e1e4a7c78f53478dda0d4a7f7cfef04ae3f7299fcebb04ae3b7299ec2551d754ce628685070b0e4fa201ac03502ad46b61ad8ef8a2db01b40d7916c8cd708bc335467d87d219f2771cee3235a197490d51ad84ea46b415982a7108a3cc2998c5510722584a997c6c302420d0298bc20d0152012439952b1854e4ac2986c56d24994bce129930c84eb46b415682b31dc6197490d8efd25e6091c139827504ba365479a8ed9261b1814239802b0bca3efc40b86611fcd4bce32e8ee30bc6486a978c2a7235546b677182a71d7a3ba4775803d057246b47724e1d805e) (ReplayFast.packedGroup 6 0x34da496c04901fe01da494c6b90a05247617b8d3e923700cc284850d015a42c2489c9051a460acc68b490585760abc69e46758c0e19d484a40d9a12a1e2c3aa80d89203511488948ff8d8a140a47ec0d71689220e283858a9103155c95a44619102118473748819102220a47dc5a90a0523e62f886e491ef459c28148f58dde4692477c1bd07a923462398e18919b11cc22548b38a9e4b6a44cc40f1d3522360158fbe9113159495f45b3806216ca443c56727e121fe01889fa8247048c790487d8b1e25ca43cc2ad25dd21b60f48ffe90030a0c94c45e98bd2387211ec173047913662c284d88fe300dc4b247b98596534221dc2cf0f7102ee05d9628809b10ec02647e986261fa23d8c56128051c262b095988e0715b4ab847018ac23d0237cd5892acd18de2c893408c4f1564994437f8ac24b9a040c08106fd08f6044823c88470c6c3bb84230a5a4aea2e6c31b209e10942bd87c72496167a2e3c2792b6116ce2f6944d0439169601f94c328aa2f722cacfa504a63d9a2b8c24f26dd158e2b8856319a115c67f78f668ac709241269048899b133434a86971ea9133678386931e09023e2b9808f033d11d62de8ff088c744f42a79258886f1a3c832437b882e1a3c07c92f88003536400041f58a821c6a000c0010e5210da000c37b03ea000423180930402024c06b895a88c700044a2837b03ea21fc438846312b61eb44a983ed0ce64c1449044638b32118a21bc001086e0dec0fa846380f6253221bc40106f607d48f781f506f6035c1bd81cd000221fc00f801901f621c406a8e36878f163c4a6437ba9aa0004a6c88c486b3163c29585351eb24c920fac00129b2258a0ebc15b01aa13347af41c3a76e0ff436a8bbb126d0236a7493550e621c2a000c401000101ce8109009056a3dea000c1c3011a07d4000807306b20dec07e81d7039a0f1c9de8474878f01ec4d0831b02b24e1445441d783ae4dcc1ac41d78386075a1bdc359038602340fa8001078e0dec46f8767110d0deea71928110d10d660e1808d03ea0004039887f06b20dec1e3c07b133e538c43e437b86f650c4070437b81aa06bc1f5831b1c990d661e381c3011a07d403986eb07d20d6447189bb036207bc98f88b30ace057492f87af22710d66039800103ea02340e1837b07d212c43e1880924ca535421e843f11be15bc0ac889129ee0d649bf437ba9aa237ca718868838702340fa807310fe157c0e1837b086e4c7c2d0880d10321f2423185a511c621a4258c31b0849118e8cd83eb25d204f443644378abe1684406919b086e48fc9748898886f158c1e3c0110046007c00c857086f7070c0fa8073000221fc07e91ef0b663584237843d10222024932837b0b8e15ac8f6924d02761b544d6946507f10dee21b80110046007c00c83f90ae2163428288190f9220449328809101a1ebc2af85950dd60fa4a7b815d26fe4fc44009221084a519c1bd825b08c60f1c25891d08b8f535446b45b38abe10f4194809529be18642d9881110121be437f86df0dd624ca2d9d47b2256266a2d2c0110046007c00c83e707d24d6446041c380024ef4039887f038616941fc87f110c916960fa855f00e61684406919b247e02340ea81f50abe01cc2d088190f9253544348575863613c61ee8426838707d4000843d23de0fe427881eb1bc2070c8f6938111ad13c643f81f523de157c04685a1101e1f8c27880c724ee234456688bc89e349dc471408d8122023223ac00108ea15ac4d78073115e07d42b38c2111bd11d6039888710fe007c00c86f3141e54cc46f820701f60fac06a8e2d071638c2046c1f5000201cc278808d0b4a53746d1893711fe221c18a931f14ba237a046c47522fa0232278c1f500e60044011801f0032157c278856311321684406919b247e15c6a6a88c08ac70fa4375855f0b422034408919b0f5e202493292e92b260fe40ae93f106ca0dea2aec56b249913de1f4914489e307d40008073087a0ca4a6e8da309e213dc3e3924b1ac113de1f483bb09ee23f43d8870089ef0fa4212853b09ee1496a6a886889ef2b7c97144f1887a0ca40088023003e006449988ef10da163418a859f10321f242ae87b107d62302046c43d002210fc00c856f0c6e13c4046435980ce4e2a0fac0730a4a26fc0008359116e07d44db84f722550d660fa89b70ae60d622aed35907ce246a1acc9bf29b624fc1ac853b87d223ea292c52502b222da292c72700e6000496694e3111a270c18d856f10fe07d44db801f00324c8c4d288e701f612ac2c883eb01aa149472387e912020c9c10141f5887a0ca445b80b9a58a0d62000c073017200040fa89bf132e157454788b70b4213de406919b247e0d66a6a88e683eb0004547807303ea02e40008359017211d6a6a83cd91be01ec4cf43598abe16841ac880d1022466c40483cd114a11d429c928288eb482c1fcd4d511210f3691f8d5b04090d664c989c31376158c54788b30b4220348cd923f03ab53544714001817207d403981d50002264c4dd89b32b3a2682000c0b903ea13e403981d5141a584443f83590ce6000421e862121f60fe423a947b088a20444049305079a24ca23ac0110046007c00c890522564c14408892d10120f36375928286b30d6427c8a0d2c2221fc21e80110046007c00c83cd0c4243ec88287170e2643bc1f583e907f2))) (q (ReplayFast.packedGroup 6 0x3322697cd33198a56246974d3583a234cc662831b270a1be46304d3382ea106402888e901263184698c40d06e534be0ad8c61247e1dcc932872511d233149668ca9244a49cc2a0924703a134b640b86050bba3f9a693c24d1b85338e01e822699c315847c9407380e6338c1578ce099c7338c7d84d218dca3f5a68bc1511cf51c46adb83ad0e21340e0258605288533d667a8361202133d674482a91d0133ae15782b506ce39fa673cfab275237fa671c07305563e22670d02105524152668d00d19a2579482f4cd1a13a0aac7c844db887e110426d800093df27bc6688ce105560ae47bf4ce19f1a0acc7b94cd193de509415d900a984302c415248818b222202341c6e10e1519ee34180010cf52f8e336945c8a3f147c78644a797b6129a422c56d108a2f8a5f4c03704c246aa5f1d38d24992eeea09863e8c6f12ac31b4ae9a3020382572c68b0de21e922d7cd89049a362a0fac1f50b5d2a3e879912094ab1b343914a0fa9120de40ab49bb941a26ec4e1878913f526ee4dd8a0d9e3e3c3c94f835d06be397c95e8f2a93fb06dc16083d693f73c7c76183671cbd270e78f8f2b06d23b0a4ddc99725ee36cc00695b0932f0104afc85bd0d9525464a88f9d132e0efc77349b3811606724d7c167268926ae82482551f4926a61b59592934f2e1c59283e916692696a7681e688e31b9c29a84708b3b06bc1f5885f084115962b287dd24ca1672477c40f11dd1e1603a8785276526862f082592225266e65f844519b10e2e1c5855093332ba457285550ab62bb24cbcf9d1e210f2e86583cb21252646109821505f90f2e1e5902892f725ec6e2498d8be617c4926497b92f63fd24c4c5fb2665260e3db87be92f709647b4497382e2039c0f349458a1a27f249bc34520fd247620590bc920b065405146c3891a4dea355ccff1af614446ba46438932190a2f5c5eb04ae095467345eb99c2096c690445184a2400a217c5070a8a14f4a60845100721292197cd5f0a223562091c5870a16143409183d707b20d541c08d30845b09e411341239a66142c28683571a5e048c68b850706be503c6a041238a0e1434698822d024600d467a41239a06048c675802d065e34ec21786ab1a4e0934302804f239617aa355c22d1a620654a5e442f9a6208b40ca812319d600b41978d3b1a5a095c01981170bd61dec39a90031a4e09aca5d4123805a0cbc69d85e1045a34c42a2853d00a604240918d03032a10bc69682570bd61e0c4038033123624dc9cc821308de521c69391f1085a34fc348898d287d10be698822d032a014c197827d126d048e698822d06da3504029802d0a0e00e4976846f02460cbc69d85e11a5a095c2f58783085e201c69391f1123918f601c94c0885f0cbc69d8605049a08b401c877b0e6a141c8458ceb085e115c2468d38885f170448d442d8bc20934302862a865f0cbc67a841b06da3502197c22d0a0e2414698431d88de028a116cd39045a34b46718029063a0b74693824b0c790c761168d2d1a6210bc6718ceb00920c741168d2d0d8625cc014842d065e340c2f587810e9e1aac499c46f0a051aae01485870b0a15142a4807902ea081c27f81e705c6138a216c22d128a34b2197cce30496349c1168d2d0a8e54b218ecce31a7624cc69d8ce3005209642f58783100e17841168d2d065e0c7469f86030c561a4c4c1431d9a760c7407e8ce3005209642f587810e9e08b469689731a62161c2a486ab19d6012403c8d0302ea10b410382e303cd1aae1168d2d1a76338c01482590c7b17ac3bd873512f50c76671802904b217ac3c0874f045a34b418e893319c50c7603b8049009633ac16e8d26845b34e4671802904aa17ac3be87a10f021d3c3bd8735132e11bc4998d3b0c7a1aac675804901fe01d411689891a4d08b60ba832f054e34c4116831d06ea10641d946ab99c6265c4998d3b0c7a1aac237897309ae2644280463d99c6265c4998d3b08de34fc31e80ff133233aa4cbcce304aa00a42f587810e9e24b46758973021e265c69d89990d5650fa4cccd3b19c600a412a85eb0ef61cd46988d3f2602349c02e93050865265e12a80290bd61e043a7892d19d61e0c403877b0e6a17848f88d3f05ee205c6934991822a340a4c6c5a91a8526263558d3104da190231ec02904aa17ac3be87a10ef61cd419782a71a624c04693826d0c1e18f469e8695064118f62f786b50c79260e1668d3c92e7350c4b98d388bd70cbc15391130bd617846a0841b1a7525ee17282dd1a7e4ecc69349658c1225924b9c5a91a050cbe19783691a6524ce2838932920b143401ac1910069048e0918d02911b11cc446432f9a820cbc3838d42885f10b4681432f865e2414699441b8a16141c47c432f9a820cbc6988d43085e34f42f3850b0a0e1b942f885fd1a76106c69b80311a760cbc6988221222609f4132877b19c63bdc693441b9a62091c12c83b919c60654681432f9a5a34c42838d33056a25cc69d825704420cbc034841b1a6a34c4286835b06d234bc6a08381239925ce69982b51a8634c4285850712e6349c124822105060cbc67180690052106c69a87171a7e4c043c3877d22260da42ec86e51a8125ce69982b51a6209b4110825519c652741c1835b1a5d259628585090bde4ec24a2c1271a0524de01985450a7a028404d811b093924ce2378473261e) (q (ReplayFast.packedGroup 6 0x203c14987e30c9a130227dc67b21c2178412b84fb08de12348f890d3104e1df493544fb8cf6438434b825709f6436426290d322962ddc935467b8d6a213a228d0dd08a21af433d85f70e1519ee1668d6f133d114623284508ce300ac2ef892d288247c2228c67b0186031c86e80fd1c1a417c7dd82550052043c729867121c2178422885f917ba11bc27a892d15163e4c3a844519f761784706804920be095401490d323fa24b48c587490ea2334439a880708a247c47fc82eb21d119c67dd905f0bde1ad470e86711516434c32990e90bda40a4668949f1ec919ee86e8e0d20be3eec2cc8e8f21c220ac2378f7313420a9c6688f632b6a47dc05886532bce003401d81b71d5e39ec1b690ab21d647342fb86cf07060e1c33892150cf64ee27b9c5e104aa00a43c087830e9e201c49691f11ca63e74874482b9f761784706905f04aa00a428186a721d23dfc86991fd23e22094413882b0e6a1df43a7821d125a33447f38e529d1f3eec82f85ef0d6a3a3c1538f729d1f387486985ed0b321ad4281846f04aa00a432e8e8f10fe16cc3bd87810b1a44ac39a91b70e9e203c49687e31ca613047ce84af21d24b549808fe120510e461c885509fdf49b404f8487092e4cc2315c0330236529a302c6050c56201c946480b9016198a7f3d3011fc30ba47fc4fbf81fe0c827d5c693239d3ea613987909f3b1a9ca1f4f839f0608722dac5b50ef608727c9c80723e243a27c6c2a72b6d044e089809e9eff17e49a54f738ce2194c6684f5987060eba1bcc37914dd1fbe23784fa814b02948f180a52a723d62295c52b0fde328418c8b9c8a57297c2958a3e9eb335bc9cd41ed8066574a052c0a5261607b27a4c2a706813c368fe90e083db02940f681ef1e7907b60f68f0d1e9202920f6c1ed01493d260f58f3c83db07b407c902d24061e9a51dc1b106f507b60f68f3c83f711dc66f40a583f61004052437994762b4a052c37927da02921bcc379014930a655c807b155d0de61bc87a6976f30a45db40a59e923c4c0d780a51eb20facaee8f5f986601ec6214f59991a01ec6514f4991b6237c3ed4a5180f629423bbc1af0eed07ee0fd84011e213d0655e807b158d3c864ee807b13a53c4e631807b18f13c4691487a7876642aa0fdc37903f635bc386870b0bee1e9c4cfc67123a6071479e47a78e1a1c2c2fb8f111e7a07e43d39067133a267c786868f1a791e9e386870b0bee328c66f89bd137e298469e928906361e9a788c70d0cd21c2c2fb88df11b634f4956871d08262cc446d870d0e1617dc590852d0d9e48b2786c4ff21b93bde20980e09ddb01ec66f4aed95ae29dc03d8aec9dcf3b8c79b4e9b849e3dc223dc47b0a72478211ec0f5047939be2a4854727752d9e3718b669c8f108472387c30a724994a32498d823e53f248ec707211e1a5484641bd837a24723dec64b0463012c30382310f7a19da497c98d0c7510d621a9183125d397e2d4849e94471bac51186fa853f0a7c1eb4e55a6e60382723c421230644ca71bc03f1825136e26d94589c6316e4a1048cd8bbe2332459c54911651ff617687fc83eb1c9c0fa49a1805226824b9c41112e5387601f86fc87ff143c1ff4ba5805a2e92071c17501c52f960a38be4970710645c14e19a22e129270ac23706620a1a5c7c623171e207a5b6cb6d2325372eac6851689ab13542a84dc3a7a62d9c92b477787d61dda6d1c483013d17361f685cc88bb0a5c22e4d8d8a5a1e923f7c31b0fdd3606a1e93630b3d35e60a595289aeb13740004d5f8426085417d4d59a33213f26a2c0ad05fd117691c95a881d311740744ced99da4fc26a1c5f9094109a613f82692711129e20b8d43288e00042534d43882e10dc07c854f03c935067308f310a223cea69fcf311cc217a479d4d399a72496269ec71b0cd24ab269dc417060134e6207854f16e134ce7698f0504a6363a664cce305a11e9e171905e8a5b1a3c000922a8a570c6c18b8a0286e30d1489a83710f4e14b4295913a998f4c4c9f8410580de04123f6c6c90b521b1a0dfc40d22b606fc3f64cc58c464b7c29c9540995312cc32d4c8bab1e13fa630d0a7056e3e82618c55f1751260e58484210af615e44c14beba78616824c1c98307a12216442859e96a30c4c10d472b89c600020fbc1f716a21cac2008c8a83f707ec79e4ba98b422b5690f84b083ef07dc2018c8a83ef07dc63083dd1a6507de20781f726b22b520fbc40f03ee496c0f6854f113250020fbc1bd03ee418c61841f783ee4b8466341f7991633240fb8cc50dd651a46548691037a2ea45f5912110222024932837b29ee4dfc27f8e9f0c32019c29e84a497d7103c0de854d0a9615149c98b7083ef2fac0fb83fd07ee2d446648c31286231825f5cbeb1915221618d8884975334cc0638ba89a671cac5a88d331a6b4efc0e84d338e562d445f58cc5261633246638d611a5f0c6c9384beb8e562b445a84ba987c62faa395c72b198a2ea456a8d3319912ea63958cc51752035c6644ba99a7207446978c3119922ea4630840906e52ea66978c311a6a331caf18ba89a7310645c18cc89a6b332469c809118611cae6648d35198e34e439580a5186134d666481591a6a2b525d4c233175134d620c93c71a6934e669781d10f6a331469bc419278d34be07e8d3715aa33246978d35198d34de0ac8cc50f6a) (ReplayFast.packedGroup 6 0xbdc5fa83a707ba109c3df92d1099612a44a2858a942b30040d8831b12e628524d4cc0300f62fb249cc57b0af20f4248cd3db222e372248bd17b10050fd61fa820317f5118e0f7846287eb4784587893907ea49045df43f587ea01a48f08b0f122e07a4549856103d6074449c92e117fe2ff42d088111032202493287c927e226a4afa4917927247845878463881e118a065d1190076032a1fac93923c22c3c1fa8919122e2f8249cd1e1161e2f3469a91e1161e24e42018068927324e4549856123c22c3c8fa83e707d22efc0b892031fc62fcc0668fe90b4220643b091f7066615d45fe51f784424b8c9ec51f592722a4c8a287c72496447c0fb4939a3c22c3c8169359019a0f9c8fa806912722fcc7f4842123ea0f740344fe98f7e1f1c968924b1fd124e68f08939161d47d68f08771161d47865ff91f523c201a48f783ed07d607445df8bcd0a2e19cc347895317e547d68fa91e187ee47828fac06923de07448fa8bcd035e451484c885ea3eb4b846188bfca3c32f341fe93b7177e1b545b492af28e5442618391092929405e15c82ad202d40ee24184910aa13f5698d903b1faa0acc7c0503b855e0aec81d500187ae0e041ec4e219c42092c80051d187ba42aa837d06b20de41b2884c697221124468e781690ada141c42d8910a39f15b4a054127824e16a447f51cb9672035c6484e39856638e2766cecd056a0aec7834ecd9d7e0ae476651ab9df6096c6c94c6198c2410a8d3c4e929c145fe85a870aa2e315b43c8946f2b624c320a2c0c92c4504fe0a2813f0e7532ee65d9216a1f711849228838a17f0224add41c183820d3e411802507aa0d3c14f47f38fe6153423691708fe71fcc27185891ff142662c7858d03ed40ae23b8b549e3b01ec5164a519ebe2c824f8ca5113e132ee0a893db1e39117e63c8cbb166101b62b0806d08bd3c762be916486a34914a1783508f4743ec3d14e9ba0564262732c55f0c464c242d048f988ea23e26f2d17f217e362412d8eca9b9b39641288e64853b373414e8f1d1d35373614e8dbb0492373214ecde51e3a3e420e0c1c105392ede5db8afea34b55cc1bf485d90ba20428bec2511b1542fe8bf825704aa366a843cfad06c2421a571c56102b642fa075c00101d616fa19ac335264917463478ae28b7f16fc2e851238e4a3cf2837c69320dd39be2078e6e88c7118c8be919e9ecb093c7b24b7784d62dda878c03924791b0eaf786c29aeb35d4a2d50e9821e43c27f7c11721d13eae28691228ce3096c3384cf58bb63eaa5f1c32d17c515c6183857083db09847f74109821207b21b8c3dd06e133ae6758cf49a07094c6814d818b1e360233ec3dd0cf915c6115857097b703e40008bda99db15ac61644bb8ac233b2026c04d0975468e1878a5e816f085405b9170a2030fa42104397882a0e5a223c6f3046e49ec2234bd7a20203823f4c31301aa12ac08187e90eae15ec5eb518b8ab6489a8c1c24d1b9930a66148a6a9fcb3f94216405580aa01648bb51818b7651428bfcd8f1e0a096475f4a499492290a8bec2f1280134e616c82d71a7145d60378df4a2df0fb4aee516d82aa129a1edc40d07b5459e31381d087170e341c551638b2213028b0c14712d145560ad877687e3363c78084731e0907fe1f8854303fd45060b495109e833d04536513b83de4bfc2d64f219e422712640c511190144d6237863e872303048b281c928a50e3e1c78390919b00ac466513385923d0a880cca522022d02891c1b30b15442e09a83509c07435470184732199441601b86ca9aeb10fc2208d74a1f700341a84f4381623d0a878c2cf252543ae956871a9cf33b64798888d1e691d9673c8ec48d4f1a9c3b28fde9a7b19bc69e4dbf9b7e410a874c19527a1267e4cf8f871bb6096482b50e18b664152869c263093200dcac850cb8a9e4ae2720ce51055a3902747ce8f1df9412602a91549003200493694128d4f1d948248f868ba31744220852d0d4d3e8680b90a705623e82858c3bb216942a60e48bbca04f3edc1589026a13b427486f50939b5a381c1588dd0834f085c0d3508fa11e435a4bdd09312f53f667ec8ff6a13b3ecc1589022a127424c12682531b59426e71d82b11c81424e7d98e0504963fd2847d02105623ec27eccf6905623f62844c1c522d6243a824c24b1bb540460cb81870aa1403606391c0a01742247d883611d4d3ffe90391749ff3481c0f3490f921e57822f4c7d10bd116ce2d98e029d1f3a3c7174fef806e52ea22cc0fb1fde11627f8c5470e353fbe02d80fa9fcf07741034fe193be280c7cec0d7140d3e4e6b68d670a2233ea7b9d1b722c53d968d393009d1f03fc6ca4dbfa14a096c6f74bdd856e437a5bbc0570066046c7f7499f933e36b412d8fb2933f095c12a8e048ecb1d9412a82491b89213e26284fd88de13f2415d42b04391cae1c191cc8d4f10fc395445588de1152338c4730ce1193605d95e08b6703fc72744fb823e3cda089c053022509be02b826f0c55114624591ba814b02943868d6f09f60b34228803302324e0a27dc46508a243747dd905f006619742cc811b0cf6438412b864d2b6a032c8148cd1014e13ec87486a71516140c6df846f0b6519362cc811b0cf6438412b865d054e0b2481484fb21d21a9ca1f85031ca611bc24680a90b67434c935887f0b661dec2c6912b236e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x457c0fc833d161a0ccc58548938886144c36a94c30e1d211644a88bb079d111e1948507036e485c0fc93a0874b4efc533433d83f215cc04a958483e3080c5e48be703e247bc5854221874a01a411081b1041e080ca6a83db1126111c1fa850728da2a6454b855f063616844098b6b067a1c3c32e91d30d42449c3108a8c867b080c107822107b6111c1fa8a990abe224ca6a946d152e168440c87c9102220241d2806906361b54ac98a8724820cf4213444784420f6c1d28069041e211454b831b088d211603492e121061c941d9833d2155111e223820304420f6c8958811101215542c6820f0436033454c9593072e2a1a223c20304420f6c1d2858d00d206c410786d50e161c3c392865d15322a5c18d821b066e03343398c3107ce4be21edc20303d224eca799277264e0fd409d863906a24fac42843a5880608861d283f700d222641d288450a2e19cc10782031cee111c53383db162605a4409831b16d61a7c34e87e7270e197411080990e1e1f841d58b230daa04ec42883f4888f21141d28e771132145c33986f3041e080c4a992311522111c5fb4899874a211428b86730de6080c58a895324622fe2422c3a50406211444c8bc507ee01a497085cd1809226642283a50406035c07e8d30908b083c5338845160922061f484b087b72a5410143a5874a080c1ed8b07108a2c141fe806907ba220456a87c691034de4213484584062c542af86eb23f20fd4952881f8daa15d690e947287b70e941ed85750406207c5e292e9233620346da8bf0903f080c06b83510f57080c32b813b02a24a6c1fa46579cba11948e0870e8aeb080c5dc8bd30dd6035c8fc84f787ea0d440a8884487b70e941ed8bd307fa01a4223809117a1111e101855f0b4230c440983e716d6255c33982330fce08821edc203035e0f6c1fe806907d60f7421143db87fa01a40488c0510861b5436f8b0e874b083c1018a6715322a2406b9431150e0ff403483eb067a30c479e8725152d0cf61ee8a888667143c4408445024a4c3c1b58f3085434f6c949420f841e0ff4150820f02ea0ccc07e857486670ccc50c820f0542498c1998b15017a0a840db8de10406056c10785170812576c17891c306960eec1ed958d05d615242a2850707ea0cf43dd43338542083c0ba8203088e207c8f79263117622f437984090a2e576c19983b905d61eac1d243338406111c40f91ef0542083c20485172bb61d9c32b938107ea0ccc27b481f888e0a8410781750aeb080c2cc92410812081c1b9444787fa083a150c20f05420ff403442a18542111c2ba926f103115d6890820288b7056c8f942a18832080c150845b0aea282a22dc2a102b6111c101856110c2083c07e845b08490a8610782a1082a2c1a223c20f04060f9c22383eb0de6207c50587230ce61a3c4a98bca903f111c1f58419040615d68f78bd2888f0f9c107844724a2083c048820f0de6080c58a87230d0e2f0427bcb13117a22ec10782031ab62d9c8938b0a888f0f9c15082030ac2111c4f084f70b4220643e48575162513de048820e888f083c8418447041e080c9018a1107ce05c47f180cd0ac2285c2d08fe9101a4b4427b822107ba207a27bca110de605c40d88237074e1c8c4a284cb8ce64aac2654447841e420c1f38203041e05c47f180cd09ee0c1c971831b2406111c5fb86731b022fba27bc2030ac2168440c87c909e10a861078b070ece0a8422dca0b25c60c6c1998bd08543083c3b38a0b040605c47f180cd151d083e2008069120e0a8427b820f07da0fa4583420f8802083c48382a109ee01a4101856108b622ec45e89e10fb62ea4589445b82ba080c2b0845b10c205fc2128899122b03fca634899a3e6282a27bc20f0406166420081750542081c69842a18362105c27b919f0542245444c92591fc61524ac6491583620dec2a38e9e89ef24542008069120e083c27b815d0406282c5e9888922424e045e4881119da0fd248ac401120e083c101856102ea1f0c3e3926524964fc4895813b07ea141c9d0852723820ecc85a8e7c920f241c5dc8a93041e080c4838bb9080206dc0ba8599040e4da401d93ae920f10040348907258a2c12483d30b041e282410180e1224220643e484010aea01a2253c1cb06ef00ec253420f8802083c1bb8bb9120e4efc5824907a58a01a21bbc20f0802080c40a8b0523de2f12107c2030ac2311448a420b8416083c1bb43db842e08541ed8906915706c4455491582ba080c2b083f5179a06c40f581cb027605f49328811264a163ca6a8915122d2f365e683f50406158445d88bd161a163c9928811101251b458a94f7185a15ac9c34bcd8406100403483ed0e0204ec8f7817517e2447c406919b226249540d48bd30396103408f83b321592f069c083f4977f20449328b1182ba4d0a56ad24b152b36d45864845908a397244ac1eb036224ec0e588951126053461a4a15888615724d4c5550b1a2b5499243fb8aaa4f520a1cfd7028639ea101c2031352100403483fb179e0fa450a8bc09353100403483fb179e0f744d48a95142a2f042108c3d180526a698f89a916212856200806907f628545e74b0fa54a0fd21fdc9a916220fec549c1b708160f542c1837b1d3d0fee1fd9241179d0fee1fd8069142b26a45889083077626a45888171036228543798415260a079c33980cd06f6) (ReplayFast.packedGroup 6 0x84410b86d51086223c98c83e70e3a1c1c4a894b701d500761688327066609d41ee8213042e4a9436a8843003a1bcc0b483a3184a0eac1f38bad1171007606082d106661b5442183dd0abe0084007801d002e020c460427587ba10040e1827503d20cf213ac401076609d40e48f1e867b05940a887450e050cce19380c105a210041998ba1067a230c0d2833f277e21ba19fc6eb0abe30c42d083e728d220449ac894719da226a19ed1ef10de30c42e683e7123e255c339868f12a6253a193c2d1064e174c2e086e501822e844aa833d11861dac0d2433d8422085c06b93ce86672e844ae43278ba6170437280c105a2085c19389b107ba163436f859d11c2070c07083e9068a105c84b4327818242641ee85d30b821b94060855f16120c9c0e1833d0666020c498433d87ce0fa492e886a86674884060432787ba1674010800f003a085c00b88d50dbe0c9c460834521210c9e1ee859d0002174c2e0833f02d24e0444742d1818227045d0896107ba0b444da858d064e167447242d197422584199832711ca06bc1684327974225841ee8b09064d0cce5d0896107ba15ec16888e5038624f41f4834513060c9e9df888a85a32e844b083dd0422085c1f592c5084622d444581f902a23972110c3e3287601a20d2c1c3123d03060608221174225640d289350826070c46d86f30426085c1d38169258a22b20e1c6f30426085c20a8171074d069606089bd08022e844ac82210386085c1ba834520fe26741d9807b263e236a060cc970e4e030436a8ba102b208842e985c105a21b949b58327034a0c1c9c2896100f6252a0d2c201080208440078213002e07240d2872d07721bf48788286864f226c42188b485a31c9c1688159111e2e844618c970daa088447283dd042a084410b8e7b079604ec1f38e4685a30084007801f03de283a13ac211042e39f2110c40112fa10044c282211742250ca189373124508862008021001e231c00f81ef0e4e283a102ce5d02a21b920eac32700d1070e1ee8ba112b10696108821501d60084007821708c239f438381c9141d03ae16889ef00d103062e985c129121b9205cc0c100d102360f78377003d008e7218068803f07bca164019818e01a2008c0010ae602540d2400188025354008800101d610f419480b9114223248f7815b10ea22244b591ed02761ec44b74011a9aa0004075843d0652536405c8011115e256c46f81c312fd004600080b9011a20c2000d4d90172000400894d5129a01ec462401183aa0004a6a88d3087a03aca7286d50e5a04ec05c80110046007c00c92c507ba391c1f383e9255223020eac00101d610f419494d506650006110841901d610f419480b9000221948f783f880030004220843f040a13bc0ea4205867a0884962852483ab02e420c91ef04ea03ac05c82051ab6075219ec2210832536405c887123de53544624221a9b202e4075843d04421b5419e83a5079a25248f6813b078e4e8a1e6c2210daa0cf405c83a507ba358405c833d01d610f44088819101249943e489692aaa57d409d806923da2b7c4c943a581721e3c42e8888867b03ac21e832929b202e444e884307f10886075843d065253642ae8221113a22943c788a307f10886075843d0a4e04ec2ae80b9067a08844748204867b1e3c037931484eb03ac8d38000817303ac21e94d90652258c45b84010172261a0e7d4111fa903ae2ea80eb04ea1c9428484410b1606a4a6a94d9067a10041d283cd0002175434785bf260a03341ed880d2336073c1fa816112490fd60e9913112410f6e6b0912b136d0f3600080110046007c00c88691192238c46b88c5225620643e4888111d6230213ac5d501d60cf4a6a83a529b21004008801f07b609d41e643db800226dc4b188e7130e14ec39b893e879b0cf4a6a83a529b2100400080110046007c00c83cd10d2232447188c5037620643e488810e6e23021e6c33d29aa0e942af909900021424220858b0352175434785bf0e3e03341f3922326490e961e689be867b4d5464b4333915222dc03d889086570cac0344221a9b22522107c2bb1f21080ea9c806883e33c3c78f835f1e5506ee84c859e8287157c041c3e922020d143df87c70f6e492c49c932480d3080c107822100d2020c4e483f7102a0ccc5334083844201a40a181b7242e0fd41019369027644ac407915f0a5e0884034814307ee2e849b4814929b206dc90b83f5040604ec42886d503764cb431c83bb25c22fc49e78125121a020c0f841bb8dbe28620a1c20303d207e40dd89e080d308841078203028627241ed89e100d206ee06b8a1880d308840a18a0b041e27241ed89e1035e080c0348a0907de4d7427b40698442050c10789c907b62784505820307fa2864034855f07d606ec4309144837708841078143139214e419e814903750cf629c81cb036606ee1108143041e272450c82030f5636cc8fc8b0e8287080c19e83a507ea44ac407915f037607e410183fd0e52030c1a88711028506ee0dd833d040647bc5e9820300d20e941fa858d0caf0f742ce43a583f2054495292170dc2463c32b433d8376083c1018a89153247bc1fe9431150d0cce8f78a988377083c1d2833303760f6c45d4333a9aa22f20ddc333037622aa199c203041e21141fa912b101e457c199813b0a5e2c52199c203041e21141fa912b101e)) (q (ReplayFast.packedGroup 6 0x4164329017214d031e0638ca1020a0f7463b4105820a080a063c86b020a01a46508b61018e050c575842107ce226c07086f3015605c497e88a51fc6336445586d50e0e22a43e18427060e14ac178823701d646bc1d348ab937204140348b6108420f9c063889b01c205c47f188a5015606c43878ccb134a50fc4b2842f0a7a15146b3849d133522a6932880922c2337a210cb610362108407080ab082a05c46b289a488432d842108cd91942050c575855b028e331a210c10500d2031c52f8ca112762bac66f84210f86499445280e102ba30b4939856b197d22960d88507114702ac20a81711349228629d9256913704140348ca107d254e463b437d8a16172c487434397b61eaa1a0ca1300d10a86aa48068820b04144358b60820b0d0465089b9036205c47cf897308223f8c5758a5f01da03cc187834318ee0f7caaa87c31012041409d853b19b2156c9648c3b19bd04161a08f9f036225cc20881711fc6033452f8ca1061e2bac153834318ee0f7caaa87c50eba041465f82a119b2051c74486f305ca1c8a1a1d241068332841f18ca110d62d841a08c7708164d64575925d14be0c3c07088ef0686337c0ae84270f86499493988090f7e1ebc3758567144653dc96f91eb1a5a0df21a0c86b16c226e41a080e781ce208e0f5933b10450d060708ca107be226c57583e910d62d841538a5f061e19fc20b909f20a20d0413f827d04ca09c48648e011fe63eb47f28816913721ac5b08ca126b240b42988aa705c2468c82f486b9dda332a3b8c58b23a612e2398c4052b9914c60608f9f02b203040a18771194a0384375893b193a01f442b924b22563282060c143168203043988b608183050c2cc80c082874c7c0ac8b6111c2050c4f983cf16be2d9494e8b6503f22d8420c858d0dbe21ac2988ae890d72d9436f81f916024b645a695a716a9050e5b2815916c2050c5af886b113a226c599489da53a4da20a1c15916c24a9436a814316662d548c4858f15d1050e47083dd028622663a280e090d72d9444c886b113705645b0912b10321f2440888091136189c070489b84662c0418a84f0913305645b0912b112b20643e495392aaa01a2448d4f3029e05245ed487587f253ca438d2a506521ffc8d9486b83d22cca434cb3707be2ca2154c12310d20aac1548d1c90d3351c1578d1890cb412c80282b32085217639a8f72908b435c7d882b720a920c67668f371d8a0adc77e400180025872411c0011869200e00089168fff000465d4145800205123b6c0010ed91fce000945e869f00041a741c180020702078c00101e11f6e00087f28fb30004a3c40b7800202da1c8c00107211ede00090ea8f6300045e147ab80023ffa3d3c0011ff11d160008b66853f000414f47378002370a394c0011a7906fe00081be8e3f000485e41bd800206f2388c00125111c0e00088f48cdb0004a3646398002481a31ac00117b1166e000859a8baf000491745d5800249a22e9c00119a516fe000932c8aff00043ed4579800257da0f9c00103e515760008de88a770004aa5452780024532292c00110451426000857e89ef000440144ef800218d2220c001266910fe0009370887b00043ec43f9800248421fbc00125590fd6000916487b7000489f43d18002175a012c00100490f360009278878f28344e193f313f50e96155901c87470e8c7e682af206d0e8e15d82b31ef90dde1bb8fb317ba415a1bbc377056a0aec83a43779f9a0ae47c5433f96ba01ec66d433d9f723f4c15c8f8e865b41348214297852e01a2192c3251071016e000854900b6208c8c38024864b07244e142219a924c4467b42059a3e162a060d02b16c9008685b8bda803b00742008985003a100401080c104222e841028221118e070c1d990fa8443084410b8051279d081600e84011742250c010889f0182084410b82050386231c028815b1cba04ec3d8896c840b1b54200801d0042227c060855f042a085c49183b32b260d14807884d0f5e501c1df907e80434c7c200801d118e030406b820500424a9436f8976840b174c10885c1042e0812010c211042e035c9528977067e214200ec32501820074110806907c600845d089611186035c8914021844201a41f1802102ea0074200872521061e9a192c02107ba05d400e84010e4a02443d34221803a0854108866d0659008619e85d30422170410b802111ca22d40f4893b064900865d0833d003a008498588c2804300743928401042e08848418021112e0ecca484021803a08843928020844303042af833d003a1c9411080c10106024445f433d81820cf41bb8211042e2e8444d896102a2035c72e4377867a03042e982110b82085c3728ba112aa258436f929b01ae0cfe93a8f1a867b0cf41f583dd116a007410882170e4a345c060922113690cf60608843035e0f742ce857907d61ffc3df87b707a20d8c00e821101ae1c947684333a83201a2196c32d01d50c9e0b483a685a31c1c05242759a5e1682010c5d30422170410b893b1a41007606082d1064e0ccc00e83dd004223840e1814301c1008696288432b0622c200ec333064e0b44060840107ba09d400e833f028622fc379802106790cfe8f783eb258a30c4431433d87ba157c108888f1ab6232c8d8813b119e2e3c2c7947b11722c24670881110ce019c9fb86191c2900861ee8599042a) (q (ReplayFast.packedGroup 6 0x1a3c48189d495df1c8c9828417139649544e24aeb8b322b447904ae980a600924fed29b03a12356165927d059600f410889fd11aa0acc09182d301620b5c39848d588ca23546ae49fd9aae235613885e305951aae21c802f119a4c5c3e645d98a0e142ca0740df81be0cbe283876e862b098c4574221817200920f3c1e7062a0c6464e41e797360c6c5d940df8a8a14f40f380df0f720b2c93e84a283cf00f4283850d0a8a152429e81570392079c04c904504f2128a0f3c5070a1a00f40ab82110a8a14f42f1912f0172021c1fc40df8802119401e82110b0a142c2a2853d01be128c89785f509de235416286870cb5037e2a2853d04f6127408d89fd0ea6048c108891b00ce119401e85870a1a072c05c8025008e021caec83e50d96176406f85a90772358a06fc5870a92081c0e681e701be1aac7c98221065e33f4674869915d10cbe1b5835d065e35541c083ae81bf037c67b8d4706d6354206fc0df1ad633fc1b58d7a81bf141c06f869115d233a4677836b19e12ba6324887902031e5c39c866281bf074427f852b098a42642cf88190ec2040443c80a92522037a4fec75313f92b9e41c813108c113de25094c30b4a11ac27b4ae18706523256fd1d325d52b66056958e95ab13fc5444ac5893e0a0424e4ab79dde3ccc1578ec89533412404d4a978da608bc97b4a959f860aec8814a919d923d3415d8f328e6315242a2850d0e612a367618f2705763c7a545d0a321720aec7d14a7f9c7e426c15d8a7e9513423c54482b305763dea544d031055e3f12543cda5056636da53fce391c7d29e680d90a5055e10ec7d243a3a072438c1578fd083e707cc00f401b87464272006c01b001a3702533d2f1045200348e44a5f8a4e44940124a2385d603aa50cc11f26d1285e05d945701d527f6154846513f9284e0e5803b1175284632992ea873b0a5c1ce441d883a1092203d3d726d102de0b8840716ea0f5c1ea8053069602da201c02b0805283e2ad8b10900707ac4014a0b807a43a2400c26b1fdd022e1c393f480ff07e4045807f07ea0f340e547fb842e1b3c1e8460584a218121c8c0c907211f961418800853f4b3c14f472f8ff61f94222859122b91c863978720941300740f949fd824627f415582b31a9d27f66a382ad1ad527ee1268dc693630d2c1d948b193623772398c06500490e76202839d0e6222c41e949ef9f4227bc7bb82bb203927be15782b31f4d27864e48d1913b7348c15c8d1c9393272415a82bb1a9d27266b582b71a8d244e48981231ad60ac468e49c190d657824dfcf031c6603fc6cc49bd80e2464a146d18d07660a324dbc9b720d926e66d582b51bb126d64dc89bd136a369a4dec2b7057236b24dccde31b6e0ad470349b785763e224dac2bb1bb526c615a8db093570ad47e0499b9b16363c1248d88852b192c05482949327012c8f493008a4b14941ec4987828e01e24bfc2772515020e1ee80828cab314c62780d7164d133e267865481b3013c06c40a188de02824bac3b107660644143496b935625ac12c8f8492e72efc88e495b92b60c024b7c6f3074d25ae12d89aa92cb1ca4347877092c70fcc103495b87120bfa19fc33f03ed25560d8886b129f162c2a485470ffa3f8a4a6c56115cd252e09c8024929303346c04937ab060742458c34b00491a8635083390b41077e31c81de8f3741bc88486992929106630b83d08807177c2398d0287fb481453f40518806014453c81b1083222c400c8ad1018e2b646da881110120ff43878aef0daa157cac980e1019202e40a2841501561e9c4d2943f1ad10ff6201866f07fa10640288a7915a2031c2008ac515b236d440c87c9036222c488080e1082e174c0b880ab0a162692201c05114f22b44063805114f2100c5628419277e276c577830f0abe49c42d044198832014453c840307c62b1220cc401158a0f741fec203156d014602884011589014602880e1116210641fe80c70e4e325c38685f70766175c55b917f08ef0f7449b43fd80a2038457794310f362adc1f1820280a30ff40288aef260a4dcc3478673018e2b844a9809313b50146577805126e6031a02fc05f00490a9e64784771949032e15380ca927f0a9c6104447854e111a335c2a70cd501a64fe806892734f940344145828a01a23b6c76d00d10d3e1a78068838307040344931a87201a2492c2a725250e461c8806892430a9ca624917854e3d0a14fc29f00d1117622e80688e531ca4034490d999201a20dfc1bf00d1241e5f1806891eb0a9c5f4430d854e0c32477c2a72bcd1b4e15386d291cf0a9c8a748e5854e2a2a471c2a7265d237e15393a0903b207403448dbac6201a246bcadf00d108be153822e91ab0a9c8de48d3ab5201a2464c2a71ec50eb615383ac918b0a9c48648c1854e50da45ec2a72be522ee15395b491730a9cae145798af201a245bc2a72a6922be15391b8915b25d403448ab854e507a454c2a72799226e153939a844b0a9c112486b854e46a242dd15b00d10f6e1ed80688cd319a403442cf859e01a210fc21f00d11fce15391be858b0b1403442cb859601a2166c2cd00d10b2616480688193032403442c1858201a214dc29b00d10a6614c806884530a9c11442a5854e0a92337c66f00d102fe05f8068818b0314034442182e2216a0fdc7f300d1050e2cd81a0818f332c063841903f5) (ReplayFast.packedGroup 6 0x16525b0c35929352ba601980ad15d121e608c89a686470c8c43c4b2384ee44120f2c2f105de079258acb15221e443434a907692e716342aa8972962b444483d86930d3241f2589c54117a92c3e01f88ba961b02e429d8b00961745440024b079c1e43b423990ee81bb3b7c15c8ed281b757b46808d05056a342a001c0db00060372582c6e10dc60f4256ec5bb0451299e15c82b31cfd2966056845894ab3a141558e8c90cb416486f869721c50e964329017074a429a50ec35f1e15279e01e80b126d222da4edd18f039604c49f4433d867a41e24e4c36b06da3ed219ec33d05760adc82e48b994b222e434c869521ed22e645c90f4938f081c90d44198a8a142c20c4509a2da007420b85088e9b15843a649b783f22c1a0a9c1690a0e05441948b6f0ada0f3ca6681530756067c02c8da2936737dc7ba8daa931b15840414975876605dc9a7495784fa269a49bc04b08e600ac857807691731a5c87c48ab8a0e4d223c4c1d50e8f25548ee46ed83f2053c4d945d98d8209fc7a4441b882a106a2e9d19301fe392a25cc3f70e4512de3918957268d106e0b8896e80bf42dc3d3805f0f610bee17d8e9506ce3e6217dc35d06b639d20c7c30705f603ac05889c1038a063c6e5840d286648c42a586ed131a22a2153c401054d06d60da82b705723eda17dc9c913b506d687182b51fa1063e63588b8830b0e0c12f8a66829706d425b8882822b04547f340418082052c13881d5030a0ecc91493050e0e0b6485441858082052c138801d031e0eac0a893f3085606143a382d5238620820c2c5f70e0e1c441fb920c829701041dc83b1030a1bcc98284132a5a0b644b7813113fd010602092bd07720ec40c2818f24524c14209870701d60bac4b787891062080a020c01d126e1c1c20d80eb0bfe176412f8041038e052c88c82fb0ba6162c2158add2b1a12e40a484d115d5106e4db841b05da0bc49828a5507660544372940f0be225d220dc01d126e26dc39288ab0be2106c141803b0162174c1d9818503260fe4a8f960e8ba7104c2e985270d9e25ba455c01d136e271c1d98745082650744558287007600d4293813112dd22ae209801d115646bc0a2896e938f26dc0c8960b050d26de00e826d04d626dc11c828d01620fe24b2cf311e72365479a8efd0ce238ba17dc2ff0e2e0bea0a5c01d0e8a0ecc0a586e30dc214b4283960b2a5e0bf417f80250e2a2e2249bc01d24520ecc38681510afe17dc372850b126e02e40e38964926f17dc49b49118dc61b8448883d0936f097c95e49a792aa3d2249bc42b25d61c321b1c3631b5a36e41af8da886c70d8c6f683691bcd0d8e1ad83631c152136108821501d521164e389a68e8f2ef40ea41fd908a26dc15c82b51f89078e50e8a43160a2c2c0fe8747036e078c9b44747961a279c50e8a43160a2c2c5148a4316d21ebc4268a3f0abe1bac3a389370df52c365218a1d160a4c7c585ca4125c21c94514943125f6279a582ca1d02b22c1403e4b0981ae48642974b0783fa290a0aac00902aa2c02078c0f12b5e0092582c727192e2bc436a85f7160a04ec00f89e7160e21349ab4b0790e6466c97485d714512c1664b86d527cd2906520807d0ace28fc5838a1d02ba1bac8fc81d1160a04eca329265102251ec51c4b05947e1baca348a37160a46c2583ca3f148201f451c8db5102249949c081d10a0e356c51b856b160e279c451c1b111452c1e439939d02761cda582c6d51ede28e20fec1e903fa279c06b8a3e83c7290c09d8b05148604ec58381e314392c1e521807d147e157c09d927713ce56cc2d04b05947e485c4fe41e3947e157c03e85a124ce221a02dc05b025e44f202dc40f227a016c0f14b018396502c1fa4af18e4e1c32577d4a101352bae07884da950f00f44924a13880a576a4ffcdb30702576a4fdc38107060c124eed1d7036e284a4ecd1d3121d27568498a8705760abc6eb49d39912035459c49cfa3963232129c2531ec1273601f95ca9397272c7ed824b1ba9272e12c824d1b79271e4e38ffb049638424e3c25913f5269e4d38fbc938b094c75d49a79ed6094c6d743a3a04e0e8a4aac01d0afd246e7e78f7104a636ea193c3b1064e0ee2481c903134e2d0c1f78c22911b437c44690ce9207269c62945758aea240c67c83671a35240e1ae835b19e5218e0b381631a8a0092421cf8515e23f723b8c9ff15f203545d145759aa634741b08cfa80fb15d420089cf10861c94028831113ba1c9c4ec807d138a081c3da89cb260a19cc19b865d1dc61c3c16c923b106101f62ba8401139e210c39280510622277439389d90abe06c420b85a11022202407686d50e0e564c4e586f324824d3c03e895502ee17fc07540ed86f6105c387865d066e19cc39192f90a8e03b43b848438802273c2ba83e31e2115d657589d913ba157c48186d510861bcc2ba89ca9087210c4e284170802273c0d889030daa235c0288aeb13b2218c4ee855f0406273421b807d0e4624e42ff85f10ce60744a8c88510106271c09d89cb03aa0a340e5934f12364222421c9030daa10044e789dd0406210c4e6407d93ba276443181b1086e105c4ea87230ce614b46b0850b0dc2162c406881103a212a49688809272201f2481c401139e2bac4ec886313ba157c10189cd0e1e1974334866f13a60fdc2c7947b101a203c8cd87e315de)))) (q (q (ReplayFast.packedGroup 6 0x13ec001803d24da56c4872802d1ca235ac2fa88af0fca47547488bbb0f26433c23785e8805b000c0168e07048e13ec023905901b32f141654047848e096c67190de805b000c123802d20b202b41088ae901b2011c86f40d989f6091c01b95d302c6014c04f85731ad609448538ff705e60654b099447071e119c7cd404799c6000a016c40110f20b2a001cfb50006435c01680471c0e014c1238d6b0c56437c1268754808f09541258046805b3cdc001802d01d6435c6b580d9022203e4326411189f635ac82084d12bc1036607b864c805b429c7da802d1c0e000c16e8ff727661e1c3be84fb21ae0b5c06c80750f1a201c3c5874f204a192c30390e7219e10e43e7804b0052082427d84010bb2437c2f0888d08e623342c887d700f218b43748be480eb00fc492402da14e100486b80031f6a13ec088827d12ae3aac01680750d220b7416b8ff7204a2174aff877b26da437a03acfb500060444755802d09f610044ab90d700ea11bc24c90df0bc2180c480407584fa13ec4824047a0b20b747fb4003a1ae39440019059008e381c07f8fb504aa00a4024818f02ea1e1403a8ff70e961df406c826f214d063e728800320b2011c70380ff1f6a095401480eb016213ec03e818f161e433c33890df214e09bc7fb899308de2dbc27d8eab028e074439690e7052b1afc281426f8006416472880471c0e13ec0758b0f219e19c486f80ff1f6a0954136826f14162812137c4fb0d22099e200830c831f416412a802909f603643c0877d0e9e1e844968fbf08de1a4413340d99342087486f8e1d219d011e00190591f6a435c06c804700ae3fdc12490810f0e1df40c7821d219e3cdc24691b31765063e019818e81b3435c06c8033000603ac72890591f6a13ec50590df0c060a54137809c852b095c2f084fb08de12348f889171056433a137c84d006641647da825701d602c427d83f91d5600b41378dc126d909be6b5877b0e6a422c3aa40d9a1ae0364137826b214d09be06c82470066000c07580b11ca23ed427d8ff7009e42043c3877d1b8213ec10e90cf091a099eaa6850281b300cc00190591ca23ed427d80d91fee013c12490810f0e1df4133821d219e123471b80a284cf000c0c7c0eb016213ec6e040d98066000c82c8fb509f609bcac890df08de12342f0825723e2433c41380311e6e1df40c79112800739447da8d6b0006381c06c82c1204a47543c9873d21ae0a5413382bd0eab3fdc2f6cb77214d099e123826717810af684a824d2bfe437a14ac6c521cd03660018e07080213ec4ab90a68007019c72884011f6a381c01480490412000c86b8f3703923aac06c82c1204a02a48ea87930f2a1dfc3e889a121be387486784390bda087439f80710282112a06cc40109f6269c06c827f214d03667288e0708023cdc27d89a701b207247558bd11f6a40941238e510ce63fdc14490950f0e0d844e491c5211a439414a89fb2161036612381c5060e13ec6b5828f139a0af4867879d05a61f7c7fb90950f0e429c3e7827f0b16437c44684a922c62332001cfb50052394402484fb21ce55345e589a7048e03645e4804909f60b4c7fb90950f161d3c3aa8075000605d40e682071e6d2f2627d8bc881b3394481280a9048e2f3406c8ff717a309948534bcf877636ca5e6c4fb098a2b5436290d6979713ec1609025252e2f2626290d70d8a13fa482c9051e6d2f1620089a6978714443554bc1a12a3fda5dfc8af05892ee60db8b88976743944e48bad83923aaa201c5f10ff50c8620183208f0b093c0258784975304ac39d4ba384b6095486f88af1f6913ee27d90d694171afc87346679fee097c8534403a1be100c96390ce8baf1c9c3858af10bee175a328c5f907a24bac1a486b90d05193e2e592ea8b9f00741e844198a8e10622e5c5cb0ca2463c2c3866901ca13ac01f803d038e16ec333864f0a064f6c2e7464f8b96463c39685cf885639b2072c6530cd2282c2dd81211c92173c32881b30b7e06dc32780e5087519468e985bb0b9e1944087811b024202f450581cb007619a4329850d0e620aa42df82390875194650581cb007619442dd86690c9e199c00689251106322c0ac93e8941716ec32886690c9e194c333811f038a474c0918a0b1746322c2d48d25055e35ba5d1c2a90a8e0b843914a0b8a8a193c50580df1ab10bee17d900a971f3d2403945bb88ca2e8c33386510b7619a43298b8f15be081415781229747194433486531ad2578455b4b8f838a2ada4d8cfcb21ba0abc81a4937840e392245bc9b115cd1fce7208e4481bb48ec3874081807a4bc412392c7256236840408f331e623cd407e810f023625946ca82eb126e3b62040c03d0fe6368405888b708ca48ec5c785bd25e2091c96392b1042203f406e8f011e0a3c1c040810f023638a46c783f1009200ac97980771da61d44175880719ea3c22040c081004a0d7c1b58ef91746396a06ec03d0fe6368405888b708ca48ec5c785bd25e2091c96392b104220ae47a38f5501ba0204012835f06d63c647338ba38696445206ec2b901fa043c08d8e351b3a24dc33880dd05d63d6a5c7cf3b1eba0ae47854b898be21fec1ea4b6f807637025b3c9c1106126ce283934d25ae15b42ae855092d715b4a05859a8d0b1a14654457184aa15c47b3459592d626ca19dc33b0b2a349c6d5459584b2) (q (ReplayFast.packedGroup 6 0x263c3764755959e3302335c3691f1117fe0648220896310040e691ef00f619ac62a444183621d9c7cf8397019a20f462d8a2b155a0c6c54741ff996e17fc0ff8b4700f6329a0ffc4010bfe32cc0ac8acb18fe07fc523898b0e42007c0f98cb502760f9c25887c324ca221c9408c2683ff17fc659898b194e32dc03d8b47088207fa2ffc98b0bfe2d1c65b875515961df4401938119611df62008cb718fe157c2ff8b470362262c523877d1962141c3368cb504ea30c41ee83e72866315a3bec75515964e0465b4755996e17fc5a3893b29e64a7465846ed912240b22ffc40118fe17fc62b83eb07ba32dc8f780d7148e3cf46188725196917fe2ff8acb02b632dc06b936902761d322ffc1b7196e035c90b889d196108f62008207114a0f940b885ff042246bc3728391047a0df2354c1610ac252e2350c6b30d6a43721dbc1991fbe095c7b4426b880209ac1db466b840232bc47e8caa8bc70e0c70d8244875f077417e432d8802081c4dd430983621e9a092c3f51295039e0db83d88023038403480e7002203840348319187e44ac40c87c9024a0f9c5c3955500450046070806901ce100449e806901c20c64008812507ce2e1c01181b70d522b949d6866b07622c141964125884a1f1c9258db5186d039e6b08c311cca204c1f386e716d63ff496e407f8bbe3042008c0e7154e1d5458e840101ce1d5445f807f017a0ec445f83cf163e056459081f90dda0674008813b024a2c6a073c0e70eaa01a418481eb040222fc5348b21164a4e0458f83af0cda03821d7c561062e188c58e86a10cc20062184c401075e0c249b480190bc60d4473e43098032039c03483091df61b4c200895501c21d54034877d13de048443c810d0b9622f4473882314f213dc3128b1a8efb10041698a8d0ca621e4473833a81cf10043aa892301ce2c623aac75523be3d7a3aac4010eaa47bc611475588021d54034877d076e10048f78c1515524b840708c37062e163c8d2813b26d2286408e90468efb10043aa81f917063054970801926d223141d88a0c8eab10048f783bb18460ec44dd92c503f22aa23a7c1f91e5d01a603489f911da1d3c0738af28e9f10043a7806913f22e048f78b8480d301a407088d708022df407e830f134e10045be83b107c6410a034c4010e9e2e045be8b850abe168440c87c926ca10041d884010e9e2e045c28b7d186201a43aa8af280d30f9c06b8a5b00d22ed23aac4010e9e2e045c28b7d0abe09d42008b7d06820f745bd474f8e9e2b44579474f96fe166403d8b84875b02e40f780f901921eaa0a0c15b0ac22454571413f88020eba03cc1411d1101de075803d0006401c054820d1bb60124066807900ee3a3c0e48e892a4204fc3c983ad27c108be11782eb0da6061482e9007207a3a240968bc28dd3056c93946719fe21c6c8e983f68ccf21f41b581248c6709841074605a3da113c45d420f8c66083c3028fba841f083caf44633a0be083c83d449b89362a62155c2ab1b7d18b621d8c508aa7154c29189988c5748ec6bf4605856e000a2f6c0eb13c22d9a2f4c5e900063a041568e888bd3299c52a45df982a035c58b45b195ba24fa155c5b105660aac825420f8572083a2d8d005057240722d5cdd3205d13ee86a902f055e3f0a25bc5310b56038224cc52d09710c860b18024861b1c9c2d84205a6be081215ecf3b1cc20db4762427184e2421c751427d92220ec2138c2711ce60d747cb427186ce3a4a137cfa306ce428a130ccd123c6475a115c6b521ba4ff48394227840628d20ccd49720ae09247d9418f8c6612e20c0c02507ea12dc09c411387f254a2001cf370006438c86b8d6b0223071451740d98d5e50fa023c9ff239900b613880468007435c00181810cce044470380d920b2044c07f8e51000613ec54380d920b20444703822b0302000c089803d01fe394479b8401042219cc27d82c5031e00b47b2869110ca09e4aa68fe710c6072447b402d8222381c06c90590226000c1629025005a0c6c3de418f81b208ac3398003058a0bf20c0c1111c0e036482c8f3703023fdc98087870f9e000c5d6803d044e1e441f290df219e275c8724181800600f4ad890e503023cdc200802d0392561c75587911736144486741818222381c06c9059022603fc72884fb1e6e000c01e805d015a10041088d6b061e429caa68181040e18e47ac8390830306240cc961307060e42089d0a70222381c06c9059005a000c339811304f2097c4328ff726021cd43cf832082273cdcaa2802d09f6100479b86731406044c10380ab076d044e01684fb1e6e07a47ce89de8223000c0c782611fee060402980d920b20444812864b000600dc33984fb022618ac237848d21be219486785df150e1812130cd6b0bd9060606c8111204a000c01b9059005a13ec72880a903023fdc130959121a611bc24690df219e177c8f88825236e23d496a411180060b140018111031f09dc8534111a516000a06cc00301b209c485340d98802000c27d8047934e0b2a016c003005a091c27d80d8805b091c0019059005a381c12d8ba321be0b14486402d800600f482c82470ce613ec01681ed1fee094486f8bbf15dd00b60018247005a178c162402da14e066c12384fb000600f49369059005a19cc6b59025008e437c1288ff700ae256cb094047a14e0644755819b048e) (ReplayFast.packedGroup 6 0xd2e066830883d702d40bb931f1651054e0bb8ba1128d04360bb80b500b604340a98b29088e2d241a589e907c607aa1a5c0b502ee2ca40db8159012207e40e5813b25362d3a0f5c15302b2024405a81771652111c5a4855504ea016a0a9c159012205dc49d9359081e31642aa805b154e1e04515410d82ee02d40868b290bae024405a81531b6a2d120a9c59700b50436200805b0622043434884a703de07ac0a9919f0a060ecc69c904682a7016c25381ef012206c40a9831102ee317c556855f224203b64088809086203b20bbc34b02ee0de6568809082ef0d2c0bb805b02a60de418d931f131a27421e1c0b9142d0f06947912086f3016c1a5817702a60fa41ee8345083e260c3e18a4d131a01f4404893b22cd0d2e0bb805b02a60fa405a89e9069602446188b4e8697016c0bb80b513d2054c1f4815914de2d3c61e888082ef10041dd8153021a016c0bb809102b208041d9835108ed05de9df805b02a602d40bb898d14dd05de02d83dd016a4efc07e876703f204341dd8b4f0abe016c0a983e9014a10d457c833106a20d1436f867d212240f438b891c82a7043405a8b1b277e016c0a98091021a02d458d8a1f06364c7c54f912110321f240bb84f11811074e1e083c318d105de0a9809100b6043450f80b516364c7c54f88952241054e08680b51636249c04640b5821a016c05a8153143e05dc0488d37185d05de200810d016a054c50f91ef185d054e05a805b02c20fb40a987b502ee2b4c5268995079e32f42aa886126ca00620bbc05b02a60fb435483110f6a080c3be4153812205640e6837902a61df42008091016a4f1c03d8a4482a71be404840b5839a02d40a9809102b20de20a9c05b0b9a02d402d810d153e05640488c2f1ac220643e482e526ca080c60440b580b60734086815b02a6024419b85cd181203f405a415380b60c6c08686f902a6317c52e8c2e82a7016c18d810d270a30241f68c40816b02d4048410d80b64dcc048817703a604340a98b4f02b60cdc05a8c5e866f0fac4a6415383a64dcc0bb809100b6054c19b844113d10cde02d810d258a054c0e993730122157c51585a111d64c1440681ff0ce61dd20a9c10d02ea4dcc04881b708120f541a5833701ae46249f4410d83a64dcc0bb810d02a6132a19bc5170ce64dcc048855f03a605dc02d89e90636168419b88110cba202438786d5135a02d4086815314dd02d620081750e9a081c05a41d388024dcc0bb8091099214048f781d314de4e048c48b488a03132428b867326e6016c0488caf1b6a204c5b592c1003113269b9817700b602442098501169e317c1f5894d09922b4a280c40126e602440bb805b23de358440c87c900320c444348426899313243a7415382ee14045a78153149914060bb805b0122157c28089e9063616844098b6b0d2208cc9829179246d14060bb80910d22035c11988eb0c821dc428086231e95132e200809114de2b4c8f789d102a703543c2410d880205dc048810d099629bc0a9840102ee1a441038754899705dc02d809109961e2c3c389e906362d3c8798d608f0f024406b8a4d0f0e1bcc048858d12121e123c5c4cb0d221d5671988eb0a01132e0fc8e2f0993016c1f1801883a707e407e80910ece44ac3aa86df10222024407915f2c5a2b049248af8821b10040bb80910992043453789d102a747bc569410d8122132c08681d310ee27a489580d702a607420e9c4cb01220434407915f101a466c02d887713d2074c06b8a2b02a606dc58481d0821b1bcc0fc8019021a1ff46d044cb80b602443c3912b101a466c3aa81d30996317a3c3d50b19791d9e4f488cb079e2d22264c0910ece1fd440c85a10b3e14a42bb84c90f0b23ac0ff476780b60c6c55144cb836e20f2220cb2905cb157c1ee827482ef0e5c0668f9f0ece06c40488691240607fc280817713a2448440692d105ca35a4265930485cb0e5c0d8883d0ece1104515417780b60c6c3488767240614041cb841502ee0b94830444187ba016a172c05b06361a443b392030a020e5c37993050ffa0b948049055077e11023bfc05b0efe31723c0c3e304e91dfe18d8a2a8ce31a3c338477d80b64b1462f4763836e226c2d480cb0395016e200805b0ec6259c253c1b1094d016e2008c8708021df43b181eb00b61dfc28081ff01221e0460b8397260a03343398d8118f91e06200805b01221d8c0f48abb22422044932880903624d5c44386d502761c3c7bf89d92b7e32046b9477f94761d8a3bed30b0ec71df4970877d0406100402d80910ec628dc63e8db5101e1f8c2c78503190a2cdc3f4923503fe2d442548b788efb10046238763146e2cdc02d8091190e157c5f58c17260a23ac339895303fd1d8e2008b3700b602448f78c8680b7100463e805b166e056455d80e3190d016e2008159003e00ec0f7896724ee016c60b83b3188e0d441a2872721091d565a78aa7149912c63b181d081df40b443694f301de0fe2048c4b10122316c0db90630802024462d8c830eaa4b8440a81b704060dec28083b328191d563be84b18eaa2d2a048ccc108021dfc5a58c83096210046418a4b07ba10043bf8b4b190606bc1f5916f1856024447580c7183e07fa3bfc401277e292c64181b107ba1dfc39280c7263e0dec18d8501214625d482a477f8802320c1ee83bb25fa45fc9168c2a8efb))) (q (ReplayFast.packedGroup 6 0x2ac3ec850d134914560ea83b88a13048c6b883bf1ad112c60e981b11476105c05d894e83a7010418881530e4a05d40bd88f503a64b144f541d3862205ec0a989f102ea081c39288f50ace010419b84b107d2278c47589ed09fe3ccc68681d289630c440bd815313e205d46da88190f921c9447a914500810c460bd859915a2078c433807b10f5054e0ba815300820f7485583b325fa081c79e415382f621cc2bf88f4808305ec020807d10de078c51881532702286c0e880b51466356c02d856b185a28b44088db482a721bc0f18a31008201f40a9938113ca22940e8415390de078c518804100fa0734103938103a202d45198d5b00b6000498287fd062221bc0f18a310ce6054c5164001a7b615ac05c80011619078e0f181e080830564518817b0962286c7cf89e501ae08cc02044b18ffa0564518817b0f6a2794a79893b0961107e09d87e100b50f1e233805a865b05442b693a7160101062cc801d0082074436f8599003a01040e8832d07724c7c1e3432d865a3caa020c50900810cb6196912a878f01040e8912b101e0cb48af870f158204ec21d82bc865b203c8af8ac102760f9420f4041865a0074020432d8a2a0ee44e189bb152e080a020c32d00824af43a283c6865b14541dc8515039606dc1964515803a21c225dc0d7296a277c18b89f288ef04fc78f445b8daa325a1efd5190a610d162b7805a83c70d1420981e2868b10340ac8ad10e4e0d144f28413076647421a2c17b07be0f9c1a243df8b323c721a2c15908b601f2113caf10cba325c36a8727230a109437387c50e362dac339869c82f7089c209817b11160782113c227040628d4513817b02b2200c64b83b3216a11da113c17b02b201f4401895514c6222c1888227146a0f7c8aa808d13e9089e0bd888b0bad05ee445817b0afe298a0bdc803044e0f8c3808a3502f60d1403e8803144e089c1888a610a2a12ec21394b513ea04ec3e381d1233e492c302878f00b51c060bd834500fa200c513898d14c10d16401822706222984982867302a6294a113c22713ea0d141a08a34868b29840bd807d10060d144c68a26868b089c4fa8397019a4c143398a612406295c6c08a52844f05ec03e8227144e217c9628802844f05ec0e6820700fa200c53083ed0e0204ec9b48337146905ee3488a61124620348cd892702f60d1411389f4868b289c44581e9264e03bc1a88a35068a13fc78a4227944e200c92a8226924f298449188190f924d94401417b8d223e7c4fa892702f6217e1508a3482f706bc40183eb14c2294c2c7885f02f5249e5318803062e08cc50349239b6a294a161c9550585004e1098009002601743d3491d8a620292200c56f09390456200811484fb100413e402d880200b248ac401171d12de20084b6916f100445b4905880224da481c401136d240620089c68bb310042ec41e78802079a47ec40112050c9e20083268083100402048f78802274a47ac401148123ce20089ce83c710040f1465588021952146c4010519101e200840691db10044b148e388022f5a46bc4011491232e2008f408a57100429548c788023f9a45fc4012465227e20088e2913b100489640e38802038a1d8c4010761226e2008980912b10044b8489188022e72439c40110e5223620088c69103100447948798802261243bc40112f9081e200820690db100444f48698802248a432c401172d218e2008c8890c3100459c483d88023242415c4011831208e2008c8c902b10044b648038802290a3fec40114511fd62008a3e8fd3100451c47e5880232623efc40119251f5e2008abe8f7b10045cc47b38802312a3d0c40116751e7e2008c1a8f1710046264787880230723c2c40119351e062008c9e8eff10044bb477d88022bda3bac40117351dc62008abc8ecf1004563475588022a723a7c40115011d362008c528e2310044a046a98802301a33ec401189119b62008aaa8c6f100462745978802250a1dcc4010771151e2008b428a03100459f44f988022d02265c401163113262008b3c898710045934463880229b2223c401184511062008ca2876710041d944358ff604e2218cdeb04b22712115c6b30455107e0e58e5d036606dc6d9437b9ea23c8c1b48b231d910af615e837b1d9e0dac72b437b86d20d9c73440819b4220c4040875286f310dc27f4339812a016a074c63709861a4c07441ff8942016a0f5c09900b5078664b8af10e4e17dc3884153aa620ce46da40938802024a086cf0d0d72380a05ac01d0cd90246828871720bd016e4aa8153016a2d3402d931f00a1016e05a8153169a2b4402d80b503c203840868c5d131a02420f0c0b502a62d340d881e1072e07bc04886f3082a1c8c33980cd06f607fc6c08cac82a702d4086895518ba016c0a981591986014491f87730f6607ac5b480e083d74dcc0a9c0b512aa330c02d8091016a04344aa8c5d07d6035c1ee94311dee3cba086d2e1016a330c08680b502a6024427c81eb1cde2d3406b8d0e83d7043405a81eb1d3e2d320f5d11903d5043605a81b7021a162c25a81eb06f62d320f5c40102a6024410191ef01ae05de5b7936882a7100405a958902b2118c0288cc3169a038c656410d8a8e48c205ac153021a080c0bb80b516524efc0bb80b516520de40bb81eb155a28ac348877f016a2ca40a9810d082e103e05c80c9151e) (q (ReplayFast.packedGroup 6 0x17c13381e7019202e40bd81978e0e3e4a0bdc6b30a06474c2be8485003a18e4051c59b040d017e6a38f8720a62b7c43f87072a41016608781d320aa059400b86b30bde072408780411d4e1c1cadf91d921b6079c28890cc802f005c0b281c5021e016402f80a302f644cc810417b8a06125c243913302461672051c05f00b2005c0b2810f0976028c21a84ff0a8215cc21b82068147074c02090e101b202b401f8dc10592408202fc1650392043c0e98041003e169c2d4805f097643845899569032e296202fc1590a42028c235840108fa152202cc0590d4a1ae400b8165021e074c21d8041097605ec870803f0b4a2494217853f0a9a119c23582c920823de402f83ae80b3059408781c9087601640ca87071071065e2a285072986127202cc033256e4fba00bc165038a043c0e9843b06f200cc02c853d0b4e065c0848521256e028c1038017092e1e9c38b915700f901661bc810f03a61044147819912f2562c1bc8033021e066404f8059014605640b281c50a0635a42ce419986f2019c08781d3087610440cc828f02ca07240e2804109ce1ae42d4848d090e47b42ce8d471a52359c1548d1d0a56079c2da93208b3b00cc8e984f70afb0074275866f07ed139e0b281c909ce119c23e849d0a931c1c8ec44e789ce043c0e9843b051e05940e28915017235a403e44e782ca07142a4849d09ce15144ec454986f205940e485490c7913de8088a9886f305940e2810f03a610ec02084bb06f213dc21a85b301b2483c056842f00f913de087816509760a3c2b594c309ee03621bcc10f02ca12ec0e9843b1a8e0de40e284bb008210d4870920f015a01f221ac1c90d7216a42be920888230a3c0b281c9021e074c21d84351a8e3e1c2ce84bb0822017c2be93ca8823043c25d83798a82169c2b9856b040e530c06c86b906f1017e0878165097607148e9821300be11ac25185510bf20fda02fd1e7021e059425d81d3038a474c10981c92c2616ec2eb81ef269e104490180ad00be1ae427f405f81b22c4c01f94c30bf2017c3fd95be8baf010410395690b52410487045bb842607240d1838319d60e422cec10f03a605944009042886b084c1478165021e10d401980572b2214840cb81870b3a1ae424382670bfe0e4428691b52c251676147843502ca20048514435821e059425d81d30392071421d804109ee084c2d9807301b235a4056805d01921694a6185f923a600942a68469086a56fa27bc1c909ee15f6a6185498e0e56fa27bc6b90b5213fc0e281d31d3214f42b995e1040e28bc2688d3a8977016c7bf810d11f603620b2c10f03a610ec0208efd1d8a059474783df1b2a3ccc01486b904ce0b2477584bb1e6a17849b6877b0f061cd44028807102e3b6417b8f390d2e47c4427914a8977043c0e98efd02ca3ccc35c826705923bac06483df08763b1437e8f31043a1dec35194ad1e72217476c416582ca1accaff8f3283c71acc01981e32ba505960b2810f01463ccc0ac892882cb043c25d8f3108763b1479a85e103a63bf40b2846f09ee02e443f821d0f06201c8f88f390a921c1c6a045499a163ccc26795ec89ef074c899822489773dfc2468f32821f043c08b811b1e6508963168e48821f0edc25d8019021e089472480eb055207148e9801d0af9089621d82251dce047c06c410f876e12ec00c80c3021e4bc42a4410f842a006405e80c30ca6475c2be8d0b09ee1ae4087914329ae1944267896489ef036427b8f7e8afb072408f80d90b4a3dfca618469160a56fa2a4c019017a17b441889e10af912ee00c88af097615242f68831003222bc2a489e1017a15f60e2810b023e1034abf92312b1a4f722a4c6b30a8717bc50844bb9c9203ac15481c50d6617bc56f44b18a86149c75643df88761a9ca56899e876f047495040e580320394975431188e6414a0ccc199076e3fd20f1c9790ae600cca54960d0b36504a0e9cbc5059907462fc80190b764baa0bdc10d03fd059676282571e690436350810c829f020400c40d98942380c02d407d942e162a020c0411a6201f40bd408388e6016a03ec0411742078c03e808315260102041d241008101f64f88207120601045d080d7010601f406c86e70dd6278c0b484092566145c5598e770fc2576c33989df016224641ef81d081b3157c8fc81d1254a1b549fd89ea8107016c06b82072a1627acace81d080fb04ec0a889fc8083053c06c807d062200740e980410fea240c3f48871011e074446b887d00b5010606c807d03a653cc00e831102f601041ee89f10abe12c40e88507016a0ca443892a50ada035c36a808313e6278c56191cf299a059430f848306dd12c60bd831101b201f40e994f300820f744f8855f003a053c2c6859d13d6567402d808f0106278c3f089550975023e0e5857d011e0fd20e9c0d900fa4c7c0e942a58856293a0e9c31102f6036403e815103a204ec94d89f082cb036403e81e906223f820a9c8ef054a10ac387414f81b201f400e859b02ca053c0b4910b02a639720b2c15301b201f40b281690a9e15342a48311030623b48858e7c82a7036403e8211007a166a06cc4b103a60c440a9872501b228ec27f40d981b205d42eb83b32145175e06c81d302ea01041d99019077e105c85640d983a606c41888153008210540b883970156269417880d90a1115fe0d88415072e) (ReplayFast.packedGroup 6 0x3640908bc5048e381403c80a32322382cb0180030c8a1a4c67a884f0ce9028e0e48d948097002c025807912aa2f1413f80a300b22a345e2827f0146072441c8e7d1aae1b3c10a89c1054613bc3b185028147028c2a18002814719745454079814600a400580cb01be03640908bc500f209946f740798196028c005802901be036403c864f0bee382c0908bc511820a24086836313f622a2086c00d00160b8449295db007636141b283571bcd04162f7864e8197028c065802901b2037e2f780168197028c03c80cb0052193c2fb80df020a3a940e48f30820b0db486840df8196028c005812100f2193c2fb88c1001a037c9658357142622a206fc0590052037c02d84731d5207240f140df805201e4005812101be01647308eaf0b5210d42a0857320ca081a06fc00d124222f402c803b004a24940598c8b0ade128c2a284ea8147032c014800b000627541d182b1203e40a406f8121178a091c0868a7f00920414811819919ea2e94051410582420412086c00305ba3f64979801b020b17644f740df80060ac481040cb9f6e032c06f800b1512227c13f89ee81bf00a47d780cb00063de46d6800b01b2006c09084730c061a4c5e2824719ea2094402864b0ced032e0148faf1b5a002c183865d00f20afc3ce879924961f0406580d91f6604842398603178a193c02d82470bee29f47dc8ec5039239c421485111ac2109c7dd85a90f09032e02c8fb080f300a400586bd0d6e036203bc4752c0e1262014d2c7007e012c6e080b3124a22ec0148ee71512255403b85a909fe1a3c6454077807e012c45d80291fa901d6204851705b2576a025c3b7001500a62fc801792aa193a005c029001617e43278f7f298615ac283801d08ca098435980170d721c1c85f91190c6900ae251805a801700a4005802b01ca17ec2f780a5021e03640f3811f1c9203942f785fb23ae0b9c70a8a19118a470a015c00b0052043402d84f517be0f7c1d480d9295218ca005c00b01b200a42f7802b00523ccc6b481c515bd00ae01486b321b9002e020802900960164133802b00523e1c2e592eb0bee41740058dc100760db4744400b9a8e002c27540598bde1ad4327404b88ca00a2015c6b9051d00a606f802900961d4c015404b8052037c543402b80b2401c3f980a91bb6012406f80411d1e083403a90530052012c18a9057124207242f480790056091c1558229045e16e44ad8244805701646ed900700ea414c01584390052012c18a81d320ae01dc3559043025a061481e40799bb6414c015843920ae1d243a587330f9e01e44664075a58e00a202cc02900960c5406f804104ce01d458787f301fe0de2025c04b0052016406592c720ae3f7c001840125e6414a065d2b10051016600184010052037c02080ff0fe601d49588266809700a406f87528053037c0208003136a03ac014831306160adc07f8e3b05e206d432282e904623da2014c27901be27840758029029e3a2402581051f0e125402c814f0c1e17c4065863f04da39f213cc0df01d600a40a78e8900962c3c29182788197183c02084030cb25784065414f80820724065c2e91d1d012e00180eb00520bac82d864501be2c3c82984391f0e179c4da82090162074c1bb899f0c0633d441288270b6e1f3c46686db067a00346e0803b1d120d8481e872b18c100a608280df01d62c3c014805b03a627840658f871d120db419e814f0e5a0a543864029936a3f7c02586a700063e1c2f380df01d62c3c82980b108de370401d93db1d122e940148661085a09e482b414f8be23e1c1b0814e84f33e1c1b6833d06c217c40a7d195207900a6014844903ee1f543a88986820b07f4963810481bf037c1d781fd2376041695880d881bf0ebc96983af014a02f4087841101be053c13c864d020909e6963827901b110464f08a172bc220c2200cddb055a37421efc0d9075222ba1d7c11f0101099e4aa826686f3000c4da82ad0ea6374218fc03d09d5099e0528313061e03f413382a701fa03642d48e8f150e51d46d0431182b20142147c04120be383431980ff150e394a0f3c9550032043c08f81210102262407241e39b2a3cd42398f3083a7376c18890568333408c239901e832f36546c8835f1b3d05ee324880a82cb06441dc40a39dd60724740405f80be342c0e48cfb0a0e190406f8d1d06da23e46b6405f80be190405184951e65028eb06810f00be028c0b28871125e11dc0a2941282cb043c02f80a30192005ca8d817b0c82583406480b9028a059423b95ff02c617520bdd41323ba1c3a0b2c0c9017205142ae847681472f141338efc80bf005c0b296070c8258340e4805f01720324087863b063e1834305817b0146546c24791730f6205140cb8159027e54fa0cbc96b040d028e305860d032e1c8c48780a309c20b840cc40a38c16183424a84850f62028a0ccc041093e43842b988c6832f169c72f417b8c161834808849a82cb17c4387405f802e043c5e28267115e3e1c744805f0be2016202fc10f178a005c45780eb0bda0a8c42683f708ea363202cc36d0679005e0878165038a072400b86b30bde016402f8adf0bde1acc0e9843b01721c1c03e91d90d461904a4c81e322b1017e359810f03a601042838d472986065c0f3405982ca005c35985ef0392071408781d30876010402c85031c3a19ec23791ed07be))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc40e090b4812f005c3874081800a0062039c3870709005e86c8483091a00e431e800d002e1c1c4178ea10e0e4dac0028669003a2c142b5850707720ecc04b85790842081c6e48ed126b639aa00bc325003a00141d985791b9202e4293400d800a0b3c8dd8601007200347d491bb007218043b7832f0e1e20bc3c88089002e1b840f68005058a084488c83f50bfe01cc0f7809d05fe45ac844868d07a101ce1628207047a42dc8cf90b4802f46ec3878791011220bc3b7856b04222c02006c0970d9500160028073001a245a002c017000a03ac039897f002e00141d2401780e60034899800d00e600cc6e08005002e028a039c00512aa18ac0398081017a193c2f785f9016616a46d080730102001431580bd12aa003432785ef0bf202cc2d489dc817b18ac00280eb01621c3c4f0807312aa003445d803f00761cb42158e3102a605dc3b1890f016652648a340818c56001410789550e1617dc32740738c562554006800500e6020432785ef0bf202cc27f8e990a8248c2040c0730c5600144f080eb01021964a6b40818c56001407580b113c201cc3878955001a0204a6b88df0166133c74c85410f490206572840d177101ce3158955000a17b4082862b12aa003400291d7055213ac01f80730a0613fc74c857314762412006c08108ca003404080050bde08ac072400d8102003408f8117017a3dfca61803f0b4a10bc233801d0ad6446470c94571f5502f60068117023e02040028465016500a6250805b0052377a059c00b01b6128402d800b016602f44d58028817b22c400540b388e6464a040c00d023e001406e81fc801b0014006808081470aa488c400d8242002c2e5800d25d617e42f78465000a028c02d83f102320ad409340a38242001405980bd11de4da423293670145049e6c484731d8d048623280050236030e0618f3282333b2c15a8f0481b73f0c15a906a81873b2415a8f02816711940028e48801b11940028e4908ca001431986a50d721c1c06180bd042a23bc9b4800d002a2bac051c0bb01b500369b485bf079a2b9c45b8c95238500160028121001a1c3c12e811d1521001600280b1001a1c3c386811900162f146e08753007e02cc05186c105aa0b5c54881c5024e0a8c5c4810f121e347c15d8d76824f20844e08231230102ce00280b11b8200ec01f800d0e1e1c34059882110d60794396842a81670014058800d0e1a0b5c16a82d30d8a370401f8753178a1c3c08c82150546470c0bb86cf0b52049c27781e509fe3a6423393cb051216142a08b7111d900360028119001a048405941198232245a006c00523ae02c416a91c305a6194c16b82d9042a0034059c00523ae0b0c2de82d5238601d4454400d836e030c08e873126d204c426d8a4e800b00340028955023202cc2e588e701ca07442fd81568167001408c800d15120984059826482af002c27d84a1039d00165e2800d000a2a24130826504e602ce117805b237601e2002c157039207145e2800d0b9600144d887070d7656fca6181e700663704059820509d5079e47384fb0016079c0e7d19300b611cc6e982af1f8100162e588e7043209cc11785fb000a016c8dd864f0d76441c23990fe80f301e40054157801a232449081571b820fd40598e1682af003401e8ab6801b04845e281cf0d7a0164006864f04ce07240e385f70bf2055c0ac94e527d1055e01d85f90a0613fc53e8467226e055a133c1cf0d7a048432785f70bf217ec02c8bc504ce140c27f8467226e28ec10382bc84cf1af432785f70bf6230438581592b7e16a44ed8e6c839f099c963812104ce00fc6e080b3039e25545de85a915aa1a3c56c4267839e099c13c85a9177909e60908267039e255447f8ad508ce244c5e2868514761c3c275803b04f244dc13f8631080639f213cc901040e465a133c12111aa0c7a132d02f22060acc86a42618f722a2212ec3312ba108c629e8545158908be3dc92c70941079e97588e71a85079636284ff05ae0b64ac740838942020a0f1c4e500b5074e14d811082f349942b2890b02f1027602980371f3602743939632836b0fdc81d4199976e2bec06b8bae830b3afc6c480ff1c49053e2b9805a825b11b4af841118b9603aa087c60d0c121382086cf4d1e9e1a5478140df8c720792065c571108501e66e982b300f1028e250805b152a01e415d8b0a80f3234487e404b960e07fa016c3e907de1df2014d06908e641aa00dcefd1b2a096c79a400b814600a4005801b0f720364090802d178a097403c804b0005028e005801b00521ee406c8121005a37ba03cc01b002f17ec00b404ba14a42849798fea8037002c02582df0036002c02582d90d5a01e45448ee700f2244c08840798bde239200dc00b009600a406c81210d62006c47285f70d1e325c27f401b8052002c02582d90006275400d8fd925e63ebc158901e8097002c03c80a305ae012a051c00b05a601e2025c00b0052012c06c8121178a01e414480a312aa0b5406591d72c060dcc38585a9097613fc6458e992796119c2c285411fc623b2065c00b00520364090895505aa032c39185411d31032e4aa800b0052036409082d50006029402085a902b2168c065805100de016c251854b0e45032e01486611cf1028e014804b01b2002c0908bc5048e37147028d7d20061e3440389551b5a00a4704800b0096) (ReplayFast.packedGroup 6 0x9869df804084bb05444d9423d8b1e2d82118c1c513b1037e10a80de845f019c21841138366044a115c2ad0645088613683b0843326e400541bf800a06fa108c0050ed9083e002872882ab16c4162400f801e0552102c005066507f6002890683f7001442d41ed800a0d020f3c00501710796002866e813f11bc04f41db88de115a0e8c46f08a5073e237864080b7129402d41c1893a016a0dac49f00b5061e227805a8303122c02d4179891a016a0bbc4e900b5055e247805a82a7121c02d414b8906016a0a3c48100b5050623f805a826718c402d41278c5e016a090c44d00b5047e249805a8233122402d4117892e016a085c49100b5021e043805a820b15ac02d40e588d6016a06ec46900b50306287889281270a0caff40198032081a044c3cf0081000600080890e4e0014101922911c5022600082a6810300141504001818202040028727018e0224028815b01ba1c3c3378669012a03f407282070002257463d8c6507ee163c04980e107da05041e040018e4e000206ec0bd01821b54393808900a2020407e820701ca0374000d36902760002072c337018d03760ad80c718ca31ec2c78f6f0dce1bac04980e08183030438540db8a5a02da060c6d50102030406d80dd0abe426499288111012564c91480e081bb007406381e107ce031c0ac807b00a2212c0fb40db8182007436a808101b6031c0f08cdd07ce212c18840db8182001436a8cdd1c6210ac428870d027619bc3fd84651cf5030600e80da810303040638b550b1e03745af8b650abe001449c80811666238427c932510321f24072870f0cba19a41fb9145018e163c5b2855f264a203c3f183e70e4619cc3478b5b23fe493c50a805a81cb03040638b550b1e03745af8b650abe4c94408880911c21b54ac9889881bb03040638081166613e406e80e107ba263448e805081bb2d5406080c7260a1a3c3398b6516b60d648fc40c196aa03745af859101810376470872701b702dc002868b0ed903060ac805101022ccc27c8e55192e1b540a38370817b001404a40b7800a1ca438640b5852e0f62059c91b1c4209648c140af82da2e5204ec5452c29026602d84f30081025e1018c64812b00640204089818e14c400e8097000a0a9c32b80190082080c044809518f502260028531018e080c04486f311d6242463640978b1e4264667809581ae21c2049c55f01264c94020880d1212466c90588eb18d9022629880e1096e05848f98c7b0ed631ca000c0010103001410140018e4a031c2b08005054e00640408939000239841ee8c652aea2cca000c175003a022404a800101c249141d991fb0e12319204ac04100b61e3c037817910210226020856b0a3a016c281806f1e660dec41b40818e4a031c84c9325102249940be837f0a722d945f28b5e80c30e3c09f4045800a0b3c0448061000a02041d9876f008a1e4411691bb0ad6084404a90bf161a1c3c00c823c812b46ec23f8061000a02041d9876f04221bcc0a28dc8811300141678af080c31dbc8dd856b0c020cbc10880050112018422884811afe1e44370863104c60f6c1e8876d058a02542a880970b121c4c32d4097842246ec0308d7f0f22098c31880050ede1b841ed860107a21db4162808908a20254197916b05fa1dbc8dd856b09020cbc38a8550812b1804162821107a20cbc88c8045042218e42a7876f237615ac04a916b19520bfc8068458812b071479140618ede084400280610eda022400686dd0f210186108876f008a46ec2b58089065e00340028d7f105e1e443708707051601848e384a5217e2c142a682c52232386404a865b0b1204e4806823700820d4caed82f30ba6411a04ac3f522d5018600680891afe1e44145876f105e0844300804523760204197847f012a025c3088b0522d63724057813300c2009204bc56b0422025c3918dc900c22c0480681db040d025e2d4917700c22c0204ac28b0c262c140a586130a9e0014389871504720d3c0c04089808a1804365800503a9020600282cb001a1dbc8dd80810ad608440028089034626bc047c1630bfd0226047800d008a0cbc3b791bb010206248b8825f2b0e171c232856b06de084400282c50112042c0ac81c5016a1c34a778097160a025434284ff217d025e23486f10c2d0226002818922e2097cac385c708ca15ac1b782112a3e02243b6809584222c1400282c50dc240340ac893b072201041a995db07ce02d4342871709fe1e6c06080c70f5a035c66b40898ad611a4044408f8ede46ec10887fe81131bc42a8408182a21dba01ccef9143a3bf2006c00d00721dbc8dd809922e100e60068039000a304c0438081029200741104081801a00e46098081032a062c00e808e81030204ae488388103001400680391826021c00e85ff0a1a0fd40e581870722120c2488099012a4a9453e86e10102170c0fd94cd09ee0d4c38a829e8103003401c8c1314fa007400280870bfe14341fa81cb030e06d200bc26f1d39003600b8039001a0d2402ac5fd0e1d003600b800d0072020404b882f0dc217f41a385190d86120c04493510772005402a809d1cf9028e38a8b9e813b36cc8e6918f016e101a02ac0150dc2141c00280552342071404e8db3239a1bd41ca829e813b0ee473e4089800a02e400e8089161a2bc400e80250a0e081c85b87b10e1a007400286f30e2a)) (q (ReplayFast.packedGroup 6 0x67c63a406d83564dcc002804d0d2202142b381a500d601b4595947b0b1e203440992d116d6104c98288eb0ce62cb496e8d81047a4d841ac8af5019a1b5429b915303aa5704387911b0c320b1c033918c80db01ac06b804d000a4c144758673012a02140ad806b0d220c6c036827303ae3c0c0ea8b8c834b0984026895500020c6c00281a4809b165c3a6804d000a025406481450cfa07cc2618ad1072e4c142bf806b019a19cc6c087b283e71bcc03d858f121223ac3d9404d810a1d3435486eb0ace255400081f328d201343c58105185a4dd2026c0850dd651a40ae85670e2244ac2c687bb101a203c40887a90fc62024a7b93570c3a186c36a86d70a221c3c33e865d009907ce035874d15a2130c03d867c835b0704006805a83531bcc52f41a584c20dd40d2841503e601ac2078084833f041439b4099868a0262096c1d5027d02ae09688410fce19cc055412d90124994662412992aa0f9c1138000810b0a7c042815900d5021614f8085025903060a4818d07f217fc05881291b41021604280c1033e09740f48294833f003419440c1a25620643b08067018202f4083819d863606aa042c5990182025c48f8c15033a303c89586ed1022177c3ee81e7253a247c05e81cb006606cc0128c0b010e02144298068825b0a7c2cc80c1012e067c48f80bd033a303c09686ed035a2554008419d8b32030404b893b0bbe0382096c5990182025c0cf8c15000a247c05e912b0dda20344078811035a177c8cd915f1012079c1a8929b0dbe2c2409d89ad035206cc0ce8e5d275603242ff825f181a1574096419f817a0a9c2c6819f03d20a9409d929b055a2cd2152c2a7054a1b7c0cf81e9166a0a9c2c682ad01790a96153819f055207a42c680bd10fa053c1b782a501ae0ab2154c1e918ce035c595419f854e0aa40cf813b2536319a0cfc2a9054e05a40ce819f0756053c5c58b9318cd0aa615582a70b1a05a405e82a9055b1bcc48488eb18dd0aae153816905523e7c59a42a9a536567409d814f033d0a9e15381e7003a003c12ec1f705523e7c597400f8ada003c12e42a9803a02f42c788710de6242492942a783d20f8414a42a5966a2bd45958db510222024b1681aa852b31d406b8b2e8183166415286550b2e21c43c5867d01820014153813b019202e42ae819f052a1d32153c67d1b6a203c8af859710e21e2c297874c81830a942cc86550b2e21c43c581e701820fe40c88085137503062aa858d2256203c8af80c10b2e072c01983f50cfa021c22286671e610a962cb86ec8547079c43a429f83560a7c557866d00d60a8c6da881316d60a9433992c101290a963368097260a2a6a151c2a3156219b404b8a9b00d60a94535930712a50a961518ab1155e01ac2c7866d0b3e20349688097153606c49a780cd260e50f2151c66d012e23ac54d429f8b322b446144295ab3a053a11bc56d02d20dbc0d192a322e2074c13e41ad8986025c58b417f81ca154204bc0bd012e00740bf82370dda06b211bc3ed00d608dc63a89a9035508de1f6806b041730c40d541ad80d62cd43b58b2e82ff025c035893b254a1b540bf8b350abe564c42b924b1b6a2caa0bfc06b01db17340d5409792aa01ac04b80010636173453581b11572157c0768d608287053c136819e826f1c6438a80b681c300740a8856d065a003c1d8814280d731e40708c110c6e04dc55a895500d504de22f80e118221bac0bf40e181c22e4411b8f131662106c4a288a281c3038409b8ab518f2255400092f518221bcc12383b91376081c0b88415072e22fc98241ab92aa00020bfc93b29e605fc63841379e2604dc598417f898e318a09bc9590dd90386130845e80d7025c0028001017a001c598831b147609cc1ba817500024bd45c881d50766411a003c3ed063610943df919b026e034c3d7820b0f8649943e087e3187a413c0d681ab0b0215ec33f80e125ce10742ad806b18ce130425e85e50872001a070cc67098212f42f28439005e1ccc3e68a0f0895031e1e384e0813302642d64097817a0146002837502ba0004036831b07820fa489088190ec20f9c2e6859902ea01441038af503aa3bec781810304e60334347830306023c2411c843305921332028c00106360f041f4912110321d841f3815d00da103c08188f1019a07546af400b800a103a000c001082e0a54000800b072e02ac379817103620bdc1d389451349002e151800b018e0a7c000935900a203840ae8889052a15840028c7b147631b4890880f10221f8c4049265260605fc04b82730c32019c2c7915d088607fa151c2a300024d6402880e10016263406341f180b6546c0da400b8622002c000801f03de06c4153817527d204c40f8800125020eca005c001003e04ec0f781b1054e0a8c14f8175003a4ce450483e700160eb415242a7803a00040f78569003e0a7c15181f307ce04ec00580b9029a003c1a1400b861e0f8c005806708390a8e153889b011a000214fc26100010a560f6800081fb0f1c26e409f81fa027a147c0fd09f90a2e07e87ee851303f4499409b81fa026a13cc0fd1b8109ce07e84fe81f703f407d426f81fa0c72103c0fd040d04a607e8bc4808304a4020417782ee0102136c3390081099e195804084c713b4020411d823a010208dc11b008107e60fc80408403080402040bf817e0102062c0c50081) (q (ReplayFast.packedGroup 6 0x412202cc005058100e6002801b012a016401c888110ca0ffc3ba887104de49fc3a74039812a00e418d800103fa018a02cc0590355018e00383dd1e65016601c806301d6006c02c80c9017202f418d810d05e2037c719877d01aa1a3c3de40638036016401c80bd009a1974164806300020c6c44888651b6a163c7648eef101e1f8c46d84bf095a12bc7c1406380b20b2401c820480b3030c01cc0391e4501361a285ac807300f401c92f10d960b142de918f0396463c88a90012bf101061e28006807300f4ad88f331ea20d7c78a401b8036091c0268225121a00e402c8247087500e601c801b048e073c01c80630082000418c826d0236091c1dc8f2280c7010400d80391df6024c78140419b1e00e40008319048e013411280948073091c020801b0072338c03140398072006c0268247044a1acc4864039808200e428f404d8082006c123804d177e018e4cd805980b2092c1278ebe80b3010499e8ed2809b01340208765048e016403580631d7e0d9c1dc81911cb5018e123801b00c6013402c864304923b22035d2e51d85018e02680410a3d016602680411dae3aec3b28247077206441b38e58809b006c1238bbe8083006c00f824719c500e613d801a803f007c77d801f1dfa006c3078247008200141738eff00720e0c175845d1c261c8a020c01b0c1e091c07585ef00822b841c19201006e1ad431d4041803601fc1c48220803f006c00f804100b200dca4e804d07060e2403f404d8036183c00f82470222013403640598036007c123860f05e6480403f81110706013620189c28083006c00f80eb048e183c35a8d86806f26fc020401f800a0a5c00f82471375007e123801b05d2183c00f80370706091400a91cd009a0b24387404d803620c41858059008100de17391c3003e0b9c12382e923ae20c404a81851d1e095401b8d96803f091c058801b0c1e084c02b8ae10066009408983b88037091c035801f00363794031933f0426015c02680eb106200cc05880250a1a029a026c01f0036018c99f8de500d6091c0268225013e095c68080a78066015c10980950bfe0fd404d81912a52066c0c583832c25027e00d8de5003e018c99f806b1a222ddc7a5406384a20924765404d800a0b2201cc297006f001c1de804c8037018c01b8039003e091c162801a80c7091c36989e7044900de035801f0072018c3f8809f006e029c1af8f16814f09441af8ed48073007c03582470132018c3f88039013f3b841288f5681330e0c04c8bc68073091c035801f007a1b2c2dc80390132018e031825b22f902662de85b90bc5018e76e824f1b3500e600f806b048e05945708dcd06d600de76c82511e69007e03582471dfa3c14682801f1a663b4c1268ebf0fe200dc78585dd00724a2c59187430b7a3c1c04c8ee500c619241dd82910f2e1ce43318f030c4a0dac0a981171cb601cc88a40999e163bf414b899706d6396a01cc06b1e0a007c6998ed3049a3afc3f8803880c73bf400387a3077e0e0477f401f80d6091c00f83830761007e00f8e5b1dfa0d7477c401f80d6091c00f8de5032204fc123806b003e3afc77e83832359007e77e86d300c60e0c1c48ef91dfe24c400f4063ac0a16e43c88063291a04fc1f88193005501ae77d8247197210ec7938f2504a21a648d58ed7013201ac17b82f505d638b45da822b1dd1026665c82471e4a46ac01b82511dae015c6848f270d32176c78f82b90136027c0a780990b72171430891e71e5205a40b186452a4e22b40538ee902024b5204cc2471e4a32e48d582511dae015c01b809b013e053c122816903422134060408d873a001a035c11b0109006e036806b000e084c00d805700661492042c79b0109006e00d8de5007a56c40cb825b1e2e0d7c7ab406d80fe01ac003840504422832035c07f077601ac1c48a0c80d701fc179806d000e01ac71783c51c4d01ae036807f05ea08940039429011a215407f825b04aa031402080991de23af40358ee881330f140548f1f1e6a3ce476292d50c1e38742fa96050b8e1e4c89a87d11a7d0236003949d011a2e9c79a408d800e095c0468ee9078a3c7a046d49d05ea001c04683c51a162ddc799408d9d7a048c77a843b16ee1a5c042c6c9000101b603f800728520bcc0368e2a80ff25441e9800680db341c0368d911e2a2ddc787406d81fe096c12a8f0f1e2e3b04035c60f0bea5814459813f226a050a026c2e90426013402b803302aa475c05880251062044c04d8094809b38ac77c8d9101fe05548eb88310129007e1de80068023080404c4007810a013400f801112aa000400380bc80232554036801f010a023400880e318150046002809500da0134046801f00d600140e6807f000202140ba8c3100220f9c0ea83b31769007e042804d011a01b400f891f162e25541308ad1000201ac18d809798620f9c005401f810a01340468097026e098439080010636007a09bc04d012e0214036817511861c9c0f08c9715e204dc38d81e507661a3c45590891e59067e13080c901720d2c10d401f83de007c09d88870ed249943ae87c302064e94212408d80da01344b08c15012e067c0468b34833f01340368c1512aa000405e8007010901b60cf813b034a01b459a8c67010a4dccaba806a833f01b49b9806b0826069459a8c6712c21bcc04287230ce61a3c63791ff07f6) (ReplayFast.packedGroup 6 0x11405c80eb03a6025408d81790e0e51dc41794c30a0e00fc04a811b02322c1412091e7294a039c2cd820680bb007408d81790302011408c802301d6530c02e82f3050e074c04a806101ee09cc35c804503a603ac2fc87b680c302b4586853b022a495c041827d0345017605680eb05fa264402e853b24ae1c1c7584023808a046c08c83e700c201b401180eb06020bf44c880b92986017429d82d124ad008e4aa81d500260f9c03680952bb6001c0118043005a4c14034402387ce01b404a895504e60754183811b02820c14271809d04261624166870f007e20bc0a98023039503fe58288830167071c92b406180c201b604a806b92aa1a3c139406180da0f9c030801d012a2554139800103aa0c1c1f3812302360604166803f0166054c0358023812a004c08d81412a1e00fc07881790232081c0418551034605140908023019a03dc08181250eba0e1c4098069037622441f68afe80470f9c182838f00d2008c07f4145812a046c0a081190289054e4aa80430fb5051610380830aa245a41fb40b3839201ae7788ef30d263bd2030c04502360464075830105fa264405c94c300ba14ec92b87071f020d9c7434013823606040bc80450026206c4bd806105b20b8c0a9806b1089018608d818102f201140098145023605e40098181008a206c05982e1108a25ec16b8153077e001c03081fa82a7272c6d282531ef9018604a8061040e046c0bc801303020114123833b0282161c1f986f3076102ce030811b030205e402280131036025405986c5067605040a2820704e602741f982c1014501860228095023606040bc8013103602cc3628a3b04e5010e07c82728027084c0a982dd05b6010c8a481b1002617fa021c15502a6046c08c81790282025416f82dd12aa084c021824704e6138c2c481cb007e081c2cd8061034505560a9809505be0b744aa809d04e5054e08d818102f201140aa8045023605e408c8141030216541c78247076101861c783b08087010c41782cd0e1d010e02181530392091c08d8181028205e408c80450b2a4ce403041558bd6353468c825919c9010e0a8882f0086530438741538392046c0c0804502f205166f5822f0b5d03c62c481b301e1050e1088689016d046e08d85f9026d04e62fe8137807e1152098c03f03a1046e01f805508a904462fe845481cf06e40b581392292102c85a40d989ae09ca04cc1d903ba0442046c409000d00f6002803d059604c2025d4d7000d00f66ec808d013237ec6fa803d1bf21a540258000811b02346fa403d9b2637bc01e80d91b5500f601e82ce811b376405e8131011a039c0008313059d02360988df7023602346ec82471bf21a6400085db1bde0ae46ff86af1bf6180c09b882d106620a431487911be610e416283e51b9e37f410686d8826f37e46ec8699000237fc3578dfb0c8a180c05e85db1bde0ae414584c5265619e2046c08d1bfd046e6ec8df71bf21a640008131026e046c3578dfe826f37e46ec80bd0d3200046ff86af1bf6176c6f782b9058a373c0bd8827107647c48a584c5051504c66f78dab01b2364a08dcdd91bee37e434c80010fda364a073c6b91bfd00f66f78dd904320ae401e8f8d1bf102666c980991b5637bc06cc1c906ce360a04ccdd91bde11946fc82b9058a373c6ff871700da37c2046c5a91b25012e35f8dfe80731e440ff843b010a012c1758038809704c42de843b010a00f43c88213058a02e409b814500960bd4073404b823607fc2d580d901320e4c02583bf011904dea5582f5002a0d540734131887602143c88229058a0bd403c411b87360e64073c3d30236001a020d00920aa40fc073804080af015c04d411d8306081a08dc1ff009603641df83bd1ba6404a089c023000d04460e49128821b085c10a92cf000e0f2c08683bf077a4052086c217042a4b3c0038e9b0795040686190c10d26431203cc07901b103fe016800681bf0d142b481da81bb42e485d9046818b053c2b681da816b07ec05a840527e5030e1e3919c8183103400340b1868a0f1c0f840a98406001a053c297000d027e17780ea8127059c0bf408f83da001a045c1050a45020e0b3808e80c712cc5824059800a0b34393870f003a071408e871700b2018c1448273145e134c29e802a80c70014160807900c5016600e85fd2b9222ac02c407983fe012c03685aa80c703646b485fd2b92016684486e1087d00e603c8264806f037402d4035962a1b1c000403384e6006e7a980370066006c01a8ec91e660d9c731889d1e4500de019824712aa00d476480591e66366401b824b1db6183c8ee8038806700cc7778f3300da018c7818f3f01060b8c7a74083806a3b2402c8f4500662adc10e877b1dde217416d8eda80db0f9c035c3bf2bb6001a031c03500660c1c0758ec91e661c1c01c4059806a3b24799836906ce3d444178e6280730da47a84035800a0b2c01a40379e9636640418f44806b00141678f0300723d3401a82771e4500d60198eef0c9200d478180050072087c79980371b320be417b8f3f1db60efc14887930e7a3c8c40b822d1e9500d678180050072087c1678085045a3c8a019c0591e06001416482c5007200cc10a81d305e20bb40868085031e0002019c059016208546878f33006e001401982c51d920da41ad83671ea23c547318f230262022c01280350a3a)))) (q (q (ReplayFast.packedGroup 6 0xb540128955000207541338013008a01847e38e3d1eda3dec303804f23aa1e4c39e823506ea01a47e186230a8e03543f240699a3e17cc31d8a2100363e8c0c4813e8087007c16a802503aa004c022804300c23f1c71e8f6d1ef6181c02791d50f261cf411a837500da3e8a030c025007e007c4aa81d5002601842f9863b039e051c06f860b023e464c1258d2b1fda0e2c09f83f3003501860228013004a00345b64043803e099c0ea815907ce0c1c021806100ae2992030c01f04ce07541f3830700ae01843df87af0406104c0038b03280e01a2030c3e70849015e09e80d52639010e0ac8afd15064e14060403d8582007a012c01f059a0b4c16d89550002004c0128007006e17cc009801f12aa000416d82d3059a0094003803703aa01ac31d40379402257c1df9031205e1a4c8194025803e0b4c16d95da803f00fc009803d010a00dc02b807d0c2a169401b803d00ae01f412182470026018400f810b018a028200fc013007a018401b824700ae1714022807d0482010c30982430c2a17242a8809d004a02fc04d9011003d02760b1812f026a09ac73e4043808a143428388ad008501f6022800d103501b60ac813e80af004c01e8037048e018402281d300ae206c2b1806d00fa04fc062818b013a007420c409d8aa211540a5407d808a015c009806103a6173c2858045007a00dc2b1881b0026021403094c30592115417e810502960e2a036c06107620e34377899107a1015e009803d010a00dc1238061008a074c10983d100ae152c377948d0b49015e0228013006e00f403081d304260f44123850b010a1c8c17380430dc24c14adf851b1d2d00f601b82470026018402281d3007e0ed41a484550a0e015c01e821307a201b403e88b30962339c14c94ad01d501f6283824723b501b638186d10d9a0ec4230403d848e051c0ab804503a60a74a54884d01d60f4414c803d0aa21b34387403d8a9e149c01e8093064100f6123813f019600f202bc03f002601841a4850708aa00dc12380450b92183c0938a21260a25ac09f9376806f00dc02b82fd002601b4164808480db004c032804503a6004c030805713223e5409b91d900da01ce0998b0480db004c03091d9008a074c02b89911f2a04dc1da803705fa0b2403683d10c16049c00088d3132201cc1a981a7046e0ee2039c32701b901b636686cf064e39f202bc01300c201140e98057017201f4283803f026e04140398a3d00da1eaa039c1dd01e601ca02bc05700fb004c03095c680e700745864057801a141c01b801300c2011402b813700e6006c0e2807d010a03ac0a382ed09c202ec2c5407d82b2110c32e8199176e12fca698db480e7004c030813700ca476404a8507008a074c00d820726d601cc38380ea80e70bb4036c0c7121d015e283801300c201140e98287050a04dc0828133028e007458292a507160eca01bc00d008a004c01f805705ce010c0308455020a074c03680b900ca4764039860f006d01ce283821307a201cc366823f1d2d01ce109853b0bfe09140b68393024901b61798013008a00fc03082e708aa031c0218507042608e41fa83c30b15015e009805700cb072400d405780260184022806503a6476402b823b00d9015e009801b002601848ec83490a0e04dc082809500ca01140e9805700db1fec13840578c2a184c30780372022015a035c6130e4501961f382130026018402281d3097101862fc85f301090176171809e806b0b7c5114013806a2bc400940358236004c02e81e302320114a6182cd017208c4a4480350e0e02ca02ec507298500d6283807c805b160c2ba4023a426001a009c0230592004cae4870e8027008c160811b02f206040228061050e02544aa827300020464009802305360a6414b818700ba001c10a8141059200d417680f901ee22e401681a900d100d608d8181008a04640bc809500460a6c14c818700ba0b2401a821512aa09cc03080f1050e141c0a0830300ca20bc0e5806b040e1c543d8406b808a046c0bc818100c2046404a802305360a640c3805d042a255413980f102820a1c032882f0396141c9cf896b03460e4403983b080c3046c04a895504e60464011829b053204840c3805d0a0e08540a082e905ce138c3ed858900c2081c0e582c9105e1c3a02ec215099e1a04139868d01fd008e04a806b0045010ea6180ea8047008c00980950886017418381d512aa01b40668043013a040c3ac875d0fc6204c0dd8bab15fe2ec472685911c3d027604a805d12aa09cc03680f70086046c0a0950f03aa05e408c8507030e00741fa8025161a14ec10380831af213540d18387076101b600e811b0282011404a805d12aa09cc2718589013a543c0ea818102f204640368305015a571c0c38065105e072c16680a3273e25ac1c881a307020ec2051c001040e4d3c3d880a3027e0402032d257254a14ec032816f02e6047409f89c280db01b4056c5f900a901b608d8141012a01744aa827309c6162416d83d7013a466408c95c7030e01840a9820700fe2c3411f835080c34a944b591e70aa21b341e8405d80ba28f418082ff008a00fc07594c30bf2074c08d818102f2046405c80612bae08ec1fa80250a760f4492b86cf2a520a32030c045017203aca618507007e17e404a811b02f2046403091d90392053429d9477294a08fc38a8e9680c3) (q (ReplayFast.packedGroup 6 0x1f5a075c0510b1e52144088809101e1f8c002889526b21f5c0cf94f7019202e4080830917b613042548faa816b04b405a806b017a023410340b5803a04fc05a812710e203ac0a39277023714042a3877d2256046c564412780a207a40fc85010a8e36d44098b6b04664c143be8673024d02d6028813f029602d40f48501260e47fa05ac0b50035052e7cf87a0828f3e7c264413f825a0144062858f039a07e406586f3121104b601980bc80b302fc02c40f180a20fbc9e08db480b703240784019811e001400c402b80b6004c0154121817e006a08ec26300350266028878101c61322028c0bd023a2b4408e800500a21054046811280a3014404c877110464484408882b02ba25cc44481f7020a30b441e411d80a202643b8800510c2047441182072242006c40680af233602a447592e9105504763938051102a02dc3478051102a078405b8719192e1b541f380990ee204740fb886102b623dc431813d272e1fdc2bb918a823b04842b487eb00a202643b88121107a159c2b4886102b6001400980f50a461b5409d839f023a05f429a81e324ca23dc4fb88628243014404c8771000a208c10391210036204400980f50116202493286d5027625a441e409980a220540ac809903ee24ec090409980a20564411800522562034407919b22be04b443080a911e64ba400d8099105504b60288159104653cc09d852f107904a60a781f080a3014405e412191e621c207ad24d29ca02fc082408b817e004c04540b183c602c2076c34503c603b2075c14f01d503b61e381ac81d707ac8a04059878e02ba01dc1b103ce072c01d80590205039e38680b70cba19cc07b40c1819202e41a58102815b023c56883e906ea00140ce931f1476105c0579061025a42b202cc0cd03bd015e0288db510321f240ce842500ab00141f383e90225014602b8055000a014405483e9041603b45ab4051811e0fa4028820b13461bb456d405580b2015c6668005033a01545a9816101d501564ce819d0362030456b93b507ce0fa402a405980b206740ac8ad1119e29c45ab81e10ace04a202cc057000a05840ce80ea80af016402b80ad01ce4dcc56b40e782b200740608b53199a01ac0908233176d03060ac81e901de00ca056cc3302b22a8202bc0570156050461b40ab800a02a202bc05900ae02ac03540578b32015c04fc08d040e006c04cc8eb015d02360b881b1260a0e5c20a89a505e203042844057914e1664002819d009e023403680ad2132010c4ed819f040d008e027800500ae008c04c80f5013d02ae0ce80ab254a1c3c0dd865d10262dac98380f68157007436a87451f3e07dc84c81bb0a0a155442883fd101e204c5b59307005e00140ce80f7027e17940a384490156039c1198bae828f164c3e988350cca1c143238741035e05045ab4135835e0fac09a4037806e06aa060c0c1035502fe05f81aa816b02d40d540b3816606aa057c0af0355051656681aa80a301440d54033806606aa02fc05f0355050617281aa81d303a40d5413f866a06aa09cc885035504d621181aa826758840d5412f983e06aa093c7e70355049634d81aa824755b40d54121abc606aa08fd5170355047623d81aa8237188c0d54119862e06aa08ac65f0355042e33081aa82031a640d540ff8d2a06aa07bc69d0355039e31281aa815718840d540978d3e06aa02cc0f700b205d40558c33186e025c2b085a1040e2c744089265021502ae0d580af0156159c07f810101ce09d2085c8e906fe04ec030410183560c6c5a9938500d503fe0d59203015d02ae66680ab24062d5a055c33700d501660d581750636006c07b8207012e10540e180590016333202cc1ab02ea081c18d80ab035605d41039305072e136420a81c302e21bcc0d8871d00163eac4d28bab1a962ba41348058812f06ac18d892b1866025c61b40f783560c6c9b9892b186e07842b383e7044d03ce0ea83dd20a903aeaa880a8813f027c2ff40e787ba01aa06fc04f00a903761f3811281b30ca409c92a481ab031428040cb8f42035c3f240c5904601ec22040c18d22036205fc691051102d634883c881671a4414740af8d2209ca028c3bb0d220142019c6910065001e05a800680b31a4402c40ad87aa001a03ac075000d017e348805e81470eec47e40a1a386001a04fc0af000d02760df800681370a8400340859742001a040d001000d01f60de800680ef3a7c003406da312001a035c081000d01a637c800680c34da4003405796ea001a02ac1fb000d013e0db800680870d34003402587760d4a00fc3450369000600f802505c225540ea80430002583403b40018026007c01282d705c2080c003895500020b3401b4043803e009416b82e112aa000400985f90be600dc054403f831a065400b403d840e006a012c00d0086009401f801f009e00f418284170026099c00d8207003a546c283895503aa020c9528a210f11013e00f82cd003e07540128013007e0154027804304ce006c16081c9060a0d24082805b0a9a105c20982070762068a027c01f03aa0094022801316da010c1338307232601bc160813702620c142fe83e7254a1d3c5128a84808700fc009804309c2137c063853f08da12d40e884550b8217f44504043802644ec012801f00860b041824043803e0754133830707ce010c02787bd00ae1df2027c043003e) (ReplayFast.packedGroup 6 0x15c003405580aa001a044c135000d01463978050810313c4003407b8282001a03cc0e900a101ce11e805080e304e4003406f825e001a032c11f00a1018e03d805080bb4d84028405baaa2001a027d3c900a101362228050808f164402840418b1e014201fc19d000d00ce08c800680630fac003402f87d2001a00fc3ed000d005e2138006801f10940034001800e02f40178017001e00f4026800501920f1c0ce80ed0c32000406380fd009e19cc2598097108e07543af810700ce007c0588033008d000600b80bd001e00bc01e80ed000e005c05e800f005e00f40ce8619019a040c3b08849012e19cc00283c70062000400f4031800e067408482830502411a017c0f9005e0014064402f817a005c07e84b504f20194063801d1aea1c5c003819d20e63ae41658532801f005c1e3814f001e06d40e0827b007e006a007c017029e0f1c0078f950359003e00280b9002e4a94283814f078e06b4006801d001e020c0e2941300c6220a014c1e90035005e0328007017a016c06c8005033a005c232870f235e0b2c1628040802f001c05e805b003a03bc06c8005033a00bc17d801700621b3c0144031800e02f4002819d0dca00a638782cd0061005e0038051002e0bec06c8131000a05640ce85bd03ca463c38781cb0be2065401482c100f20f9c02e8a2502462d8a02ec007033a28945ae405b805e02f451d800700ba00140ce805b01e601aa02ec007000a06741d9904700ba37d48ba807103aa299202ec00707660674823800503aa09ba02dc26f232626f40378a64809f043c35187470e1d00be01780bc808f2134039870e806341c43359054805f006c0e48031005e011c00282ca808f001c028819d20aa41b4745810b008a03241b5904720e208b43f8802880631194017c031000a0b340038005005e000402e811307d60f748634031800e006c0ce905500623e22019c0070bf206740e491d90e0e41ca017c007033a00bc7c49055003600c60e483671d1500be0028033059a0144003801b000a067401790cd1f62393c0018439041200c406980cf022a07241608ea720420a4c3c9873b06da04ac0af82fb21b647343bb806a805f006c0178fc106ce0724759402f803601fc04480d3019e00bc7e2836703923ad2017c005014e001402784390392005c17d802f041200c41b483671d6e3a0c36787cb01021e4c5d48354805f0bec00b843900b63dec73a8793041a00bc1b5873b1f9204ac02340899c7a07241b38e2280ff0f740034033800e03340ce803307d606bc726405b903a0b043e58f7a80670b8406f40258a1a17fa005c0510b1e067a003c0250066002c027805b01ae01fc0028061000e1c3a03fc051000a1974019805b0abe51ec40787e3004a035c2c7800b059e1304254804b1a16340468a870706d2344a02dc051006601ec012400b804a0734005805b15e2035202dc05b000a00cc01280d701120252005c05b000a00cc01280950016035c044400b804a073400580d500fe014402d865d004a073406a8c970daa1fe439381e5026e002c0e481c50e5a1dfc33840898b32048203fc68f03e9016e03f8089006600942af805b001623ac5f5875480ff02240198025001625341f3807f0e1e014436a868f0e461b9c7b7407f804a00cc04480d7001625341f381e50b96028c03f82170131028e10a80998d1e12e2044c025039a002c04780d480b7002c47580510066009483380e100a20224019802502b20314005801d0d1e01442c79485101e457c0f3800500b62c22044c02502b20314019858f290a20343d78b690f0d00ce00588eb011201a40058033011202642cc8025039a0564465844725d21dcc93286e88133080408e4033888e009404c80c5000a00ca04cc00b011f0d140f187ea811300940628005088e00ce07880a8804b002c0128a3b0a8d00960288025001600cc06a858f290a2044404808908c64e0426488eb000a132c9ab81330daa0414926868f000102260128033000a223406a800b011e132c04c84c901124a940a88329239e1b8437189110116044421f80c281330144012803301aa023c26581230236107c94d408f80a2163ca428811101203aa019ca3b0015008e130808d00450096028815915a2151c23180250ad20d1404c845b023d009602881590016151c4468463192e1c9c3f586d503c6050c08f80988017002c568800500160094943830d068a02cc04a402580a2002c0ac8201004a00cc446886d01c621e2019c05115e2172c0f2806926e61c9c0ac80b707ee036c33980210d06151c26584632b361322012c00b00d24dcc3cf87e528621e82010c051095606bc3bc85370445002e05e80b5001621dc06a80050066023c20b8a0906fa032405c8309004a0082019c00b01aa21dc253400b815e006c0288033082e28240658db5101e1f8c0a281e90956163c05a80c90172457426084430cba154c38780a30ece21e4005830901fe2522051c0510daa36d440787e30b1e12ac20b84c11022202440f875510d2002c08080ff06b21bda019c051019602d401982071b6a0014406812720ce04f405180a8824f01446da8811101202d42a384cb01d7189ca3995830991032e05780eb0196006a075c0510b1e1f94a428811101202d43cf80eb1276189c3ef40eb80a202d43cf87e501d60f9c047858f290a20343d786eb2272))) (q (ReplayFast.packedGroup 5 0x2a40028009003e000c000872714ee29ec03d809480030024001801f00020f9c01791e514d10006000801f000600245398a7b111e02dc38586730daa002c53b800d107e2104968880900ba14a429a86fa801b000c00f8009111e02dc339870d0cba29ec0738125007e0042005c70b0daa000c00f8009111e02dc339807314f5000600f8009000629ec447870b0daa050c53a804700ca01fc047800100e229da004cad104c2003402b80050012098401f8003112e105c005400d84c20024001800715490026130800315a249dc04680188007007c001400182ee0002001c005012a001400d8159007e00740068003001200540108025029e03940158619004e004c057832901de2d7403f8b6316e621643e48016804f053c0f881b5254a05440228bcf05f500960ac80bf00520092010c00302ce0054004801d004201f4012c159017e0004001800900362d6406c8b5d03a200c2010c003002a0024006814f01ca008409481b5254a05440368045239a0bea010c00500060394006814f0056186400e801b02b2004c057832901de2d74010813b16c6011c2ac847880430564057806b000a03940a7802b0012059c0d1822d005a0014072814f0056024c025822109a2432a001c01d00060014064809c800700840ac801b003a0a8c006807f000602fc0124003800a079c46e88d9007e00048c990551d4e2d6407d80271c9e17fc16082cd00920344095902100061cfc3ca93e0804b00140a78159001a006c00e82a300fe008401f801300b2022c0158b5d01920014052801d03ce10f4041839100be068c13f836f21625482010c005003a05242ff400d803a003481694f303ce014c1fc400d800a00340648020801b006c0ac800d06522d7404380bf009a00ca010c0050042056400e83f5004a4a9c01a80af214601fc04d4035804205640008059017e045ca664021803605640338b21007e041c3ae87c5004100ce00690cd216601fc0c8819500c100c60238557009a01e4027805106d6144a010c055001d006e010816900d602f4020859f10262dac01f815911d608cc98284130de602bc33986870036025c07b94350c3219743878bcf074225bc0ca952d007200d2010c0bd0082167c40c87610042001402b8b250082167c40c87c9007e01ec06e800e804300fc0f4801d0075007e00f8005015202f403f8088803f00840e68aed000a00c400f80a925d2466c3df80bd007e003a018c00500c607340548c43006206bc4758233260a33545db807f006601bc1338090804300142cc815900c61c9c57888b503ca172c10783f700d2025433980210ba1026601f807f2a8d001e056800680af) (q (ReplayFast.packedGroup 3 0xe00180050a29001e03f953e8003000405e8007224220643e4803f010202aa003c001000a02f401f800b001a00240d880071412310c49a81cb0ace02a451d80c90172030461c80af0c721c7c18487570eb614347d580cd25a22024ac68231017611c437f8619006d0026002800d14a202a40178008801b000c00580bd013e000c05e803f010a0284036804313b6081c011807700ea02bc6a5400b88260f9c0048c4307ce002403184171641002600080bd007e003c3e1880924ca00249ab8001000a057405e803f000e2d8c02d80a8801300140018001017a1b54003803d002603d44cc8b11067d000e0ba8001800a) (ReplayFast.packedGroup 1 0x280950006021400483e7007e003c3e28b6b00160002001c001001a000c003400d81320002005c72701cd00260008009021a0782004c7270001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38062 : (runProg 6 (evenMask 217) (s38062,get4 s38062 0) p38062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h40 h63 h64 h70 h78 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7560 u64 64),(R u1 Z3 1)⟩,⟨(R u78 Z818 78),Z4793,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5499,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u113 Z2558 113),(R Z6848 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z173,Z4026,(R Z7693 u28 28),Z173⟩,⟨Z1034,Z4942,Z1034,Z1034⟩,⟨Z1866,Z5755,Z1866,Z1866⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7218 u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),(R Z4304 u124 124),(R Z7826 u64 64),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨(R u87 Z1198 87),Z5204,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2100,(R Z6234 u16 16),Z2100,Z2100⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7336 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4574,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1387,Z5358,Z1387,Z1387⟩,⟨(R u45 Z2310 45),(R Z6747 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3495,(R Z7422 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R (R Z7599 u40 40) u94 94),(R u65 Z31 65)⟩,⟨(R Z930 u90 90),Z4843,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5668,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2645,(R Z6877 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z191,Z4084,(R (R Z7734 u28 28) u94 94),Z191⟩,⟨(R u87 Z1082 87),(R Z4994 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,Z5779,Z1886,Z1886⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7256 u28 28) u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u70 Z395 70),Z4472,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1224 u23 23),Z5253,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2202 u110 110),Z6330,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7354 u16 16) u28 28),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z614,(R Z4636 u102 102),Z614,Z614⟩,⟨Z1409,(R Z5382 u102 102),Z1409,Z1409⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6778 u16 16) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3546,(R (R Z7444 u28 28) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,Z7638,(R u65 Z69 65)⟩,⟨(R u87 Z980 87),Z4864,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5698,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2679 u124 124),(R Z7098 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4208,(R (R Z7762 u28 28) u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1124 70),Z5015,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5808 u124 124),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2884,(R Z7296 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u26 Z469 26),Z4513,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1253,Z5273,Z1253,Z1253⟩,⟨(R u107 Z2229 107),Z6442,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3327,(R Z7372 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u109 Z664 109),(R Z4710 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1469,Z5449,Z1469,Z1469⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R Z7468 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7661 u40 40),(R u65 Z128 65)⟩,⟨Z1018,(R Z4895 u124 124),Z1018,Z1018⟩,⟨(R u43 Z1801 43),(R Z5726 u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2750,(R (R Z7179 u16 16) u94 94),Z2750,Z2750⟩⟩,⟨⟨Z328,Z4238,(R (R Z7790 u64 64) u94 94),Z328⟩,⟨(R u87 Z1182 87),Z5038,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2047 u111 111),Z5970,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u126 Z2978 126),(R Z7318 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4542 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1315 26),Z5303,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2249 43),(R (R Z6565 u28 28) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3399,Z7398,Z3399,Z3399⟩⟩,⟨⟨(R Z773 u111 111),Z4769,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u26 Z1524 26),(R Z5470 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2526 49),Z6824,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,Z7507,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z7572 u40 40),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 Z1611 127),Z5654,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2602 113),(R Z6853 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z177,Z4036,(R (R Z7699 u40 40) u94 94),Z177⟩,⟨Z1039,Z4955,Z1039,Z1039⟩,⟨Z1874,(R Z5761 u102 102),Z1874,Z1874⟩,⟨(R u127 Z2830 127),(R Z7229 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u70 Z380 70),Z4328,(R Z7837 u40 40),(R u70 Z380 70)⟩,⟨Z1212,Z5212,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6254 u16 16) u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7340 u16 16),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z597,(R Z4592 u102 102),Z597,Z597⟩,⟨Z1391,Z5364,Z1391,Z1391⟩,⟨(R u109 Z2326 109),(R Z6764 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,(R Z7428 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R (R Z7604 u64 64) u94 94),(R u1 Z38 1)⟩,⟨(R Z934 u90 90),Z4849,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1657,Z5674,Z1657,Z1657⟩,⟨Z2649,(R Z7056 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z206 1),(R Z4092 u102 102),(R (R Z7739 u28 28) u94 94),(R u1 Z206 1)⟩,⟨Z1096,(R Z4999 u124 124),Z1096,Z1096⟩,⟨Z1890,(R Z5790 u102 102),Z1890,Z1890⟩,⟨Z2870,(R Z7260 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z404,Z4480,Z404,Z404⟩,⟨(R u87 Z1229 87),Z5259,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2212 43),(R Z6366 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7359 u16 16) u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨Z1444,(R Z5391 u102 102),Z1444,Z1444⟩,⟨Z2481,Z6782,Z2481,Z2481⟩,⟨Z3564,(R Z7451 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R Z7647 u28 28),(R u1 Z89 1)⟩,⟨Z990,Z4870,Z990,Z990⟩,⟨Z1754,(R Z5709 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2688 49),(R (R Z7128 u28 28) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4216,(R Z7771 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1131 70),(R Z5021 u102 102),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2018 u40 40),(R (R Z5825 u102 102) u124 124),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2889,(R (R Z7301 u16 16) u40 40),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z486 78),Z4520,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1261 26),Z5279,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u107 Z2234 107),Z6466,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,(R (R Z7382 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4736,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1473,Z5455,Z1473,Z1473⟩,⟨(R u113 Z2514 113),(R Z6800 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R Z7477 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z150,Z3984,(R Z7667 u40 40),Z150⟩,⟨Z1022,Z4925,Z1022,Z1022⟩,⟨(R u107 Z1818 107),Z5732,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 Z2769 126),(R Z7186 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z335,Z4254,(R (R Z7795 u64 64) u94 94),Z335⟩,⟨(R u87 Z1186 87),(R Z5044 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2082,Z6102,Z2082,Z2082⟩,⟨(R u43 Z3002 43),(R (R Z7322 u16 16) u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4555,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1325 26),Z5316,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2269 107),(R (R Z6578 u40 40) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3436,(R Z7402 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u78 Z804 78),Z4775,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1573,(R Z5481 u102 102),Z1573,Z1573⟩,⟨(R u49 Z2530 49),(R Z6833 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3679,Z7517,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7579 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4806,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1615 87),Z5658,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2614 113),Z6858,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,Z4056,(R Z7703 u94 94),Z183⟩,⟨(R Z1064 u23 23),Z4959,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1878,(R (R Z5765 u102 102) u124 124),Z1878,Z1878⟩,⟨Z2840,(R Z7239 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z385,Z4332,(R Z7850 u64 64),Z385⟩,⟨Z1216,Z5217,Z1216,Z1216⟩,⟨Z2175,(R Z6274 u16 16),Z2175,Z2175⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7344 u16 16) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z605,Z4604,Z605,Z605⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨(R u45 Z2334 45),(R Z6768 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3519,(R Z7433 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R Z7619 u40 40),(R u1 Z45 1)⟩,⟨(R Z959 u23 23),Z4854,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1670,(R Z5681 u102 102),Z1670,Z1670⟩,⟨Z2664,(R Z7060 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4106,(R (R Z7747 u28 28) u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1102,Z5005,Z1102,Z1102⟩,⟨(R u45 Z1905 45),Z5796,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2876,(R Z7271 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1233 87),Z5263,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2217 43),(R Z6410 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 Z3306 126),(R (R Z7363 u16 16) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4678,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5403,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R Z2485 u110 110) u111 111),Z6786,(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,⟨Z3574,(R (R Z7455 u40 40) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R Z7652 u94 94),(R u1 Z101 1)⟩,⟨Z996,(R Z4878 u102 102),Z996,Z996⟩,⟨(R Z1778 u102 102),Z5713,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2713 113),(R Z7141 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z304,(R Z4224 u102 102),(R Z7780 u94 94),Z304⟩,⟨(R Z1143 u94 94),Z5025,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2026,Z5838,Z2026,Z2026⟩,⟨(R u113 Z2934 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4528,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),(R Z5286 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6486,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3359,(R (R Z7386 u16 16) u40 40),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),Z4742,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1489,Z5460,Z1489,Z1489⟩,⟨(R u113 Z2518 113),(R Z6809 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,Z7483,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,Z4008,(R Z7676 u40 40),Z160⟩,⟨Z1026,(R Z4929 u102 102),Z1026,Z1026⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R Z2783 u102 102),(R Z7193 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u87 Z342 87),Z4270,(R Z7804 u40 40),(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),Z5193,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2092,Z6162,Z2092,Z2092⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7327 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4562,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5320,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u107 Z2275 107),(R Z6606 u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3462,(R Z7410 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z808,Z4779,Z808,Z808⟩,⟨Z1599,(R (R Z5485 u102 102) u124 124),Z1599,Z1599⟩,⟨(R u113 Z2550 113),(R Z6840 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3684,(R (R Z7530 u28 28) u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R (R Z7591 u28 28) u40 40),(R u65 Z27 65)⟩,⟨Z883,(R Z4810 u124 124),Z883,Z883⟩,⟨Z1625,(R Z5664 u102 102),Z1625,Z1625⟩,⟨Z2628,(R Z6870 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z187,Z4076,(R Z7711 u64 64),Z187⟩,⟨(R u87 Z1071 87),(R Z4963 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1882,(R Z5771 u124 124),Z1882,Z1882⟩,⟨Z2853,(R Z7247 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u70 Z391 70),Z4348,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1220,Z5248,Z1220,Z1220⟩,⟨Z2195,Z6302,Z2195,Z2195⟩,⟨(R u127 Z3255 127),(R Z7349 u16 16),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z610,(R Z4626 u102 102),Z610,Z610⟩,⟨Z1401,Z5375,Z1401,Z1401⟩,⟨Z2435,(R (R Z6773 u16 16) u40 40),Z2435,Z2435⟩,⟨Z3528,(R Z7438 u40 40),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,Z7627,(R u65 Z65 65)⟩,⟨(R u87 Z968 87),(R Z4860 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5688,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2675 u124 124),Z7069,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4190,(R (R Z7755 u28 28) u40 40),(R u65 Z233 65)⟩,⟨Z1110,(R Z5009 u124 124),Z1110,Z1110⟩,⟨(R Z1939 u102 102),Z5802,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2880,(R (R Z7282 u40 40) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z455,Z4498,Z455,Z455⟩,⟨Z1241,(R Z5269 u102 102),Z1241,Z1241⟩,⟨(R u43 Z2224 43),(R Z6426 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3320,(R (R Z7367 u16 16) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u109 Z657 109),Z4694,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5443,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u113 Z2506 113),Z6791,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R Z7459 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7656 u94 94),(R u65 Z118 65)⟩,⟨Z1005,Z4889,Z1005,Z1005⟩,⟨(R Z1782 u102 102),Z5719,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2726 113),(R Z7174 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4233,(R (R Z7784 u40 40) u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),(R Z5032 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2038,Z5853,Z2038,Z2038⟩,⟨(R u26 Z2950 26),(R (R Z7311 u16 16) u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1306,Z5293,Z1306,Z1306⟩,⟨(R u43 Z2245 43),(R Z6542 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3393,(R (R Z7391 u16 16) u64 64),Z3393,Z3393⟩⟩,⟨⟨Z755,Z4746,Z755,Z755⟩,⟨(R (R Z1517 u94 94) u125 125),Z5466,(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨Z2522,(R Z6819 u28 28),Z2522,Z2522⟩,⟨Z3652,(R Z7492 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z165,Z4016,Z7683,Z165⟩,⟨Z1030,Z4933,Z1030,Z1030⟩,⟨Z1861,(R Z5744 u124 124),Z1861,Z1861⟩,⟨(R Z2810 u23 23),Z7200,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4284 u102 102),Z7812,(R u87 Z346 87)⟩,⟨(R u87 Z1194 87),Z5199,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2096 u102 102),Z6190,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7332 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4567,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),(R Z5324 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),(R (R Z6669 u40 40) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3467,(R Z7414 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z814 78),Z4787,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u87 Z1603 87),(R Z5491 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2554 113),(R Z6844 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3708,(R (R Z7538 u64 64) u94 94),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7567,(R u1 Z8 1)⟩,⟨(R u78 Z819 78),Z4794,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u127 Z1608 127),(R Z5500 u124 124),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2576 49),(R (R Z6850 u40 40) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,Z4028,(R Z7695 u28 28),Z174⟩,⟨Z1035,Z4945,Z1035,Z1035⟩,⟨Z1867,Z5756,Z1867,Z1867⟩,⟨(R u87 Z2823 87),(R Z7221 u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u40 40),Z4322,(R Z7833 u40 40),(R (R (R Z377 u6 6) u16 16) u40 40)⟩,⟨(R u87 Z1199 87),(R Z5205 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2101 u102 102),(R Z6242 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u45 Z3124 45),(R (R Z7337 u16 16) u40 40),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z592,Z4576,Z592,Z592⟩,⟨Z1388,Z5359,Z1388,Z1388⟩,⟨(R u45 Z2312 45),(R Z6754 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3496,Z7423,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7600 u94 94),(R u65 Z32 65)⟩,⟨(R Z931 u90 90),Z4844,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5669 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2646,(R Z7047 u40 40),Z2646,Z2646⟩⟩,⟨⟨Z192,Z4086,(R (R (R Z7735 u28 28) u40 40) u94 94),Z192⟩,⟨(R u87 Z1083 87),Z4996,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,(R Z5780 u124 124),Z1887,Z1887⟩,⟨Z2867,(R Z7257 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z396,Z4474,Z396,Z396⟩,⟨(R Z1225 u23 23),Z5254,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R Z2203 u110 110),Z6334,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7356 u16 16) u28 28) u40 40),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z615,(R (R Z4638 u102 102) u124 124),Z615,Z615⟩,⟨Z1410,Z5383,Z1410,Z1410⟩,⟨Z2478,Z6779,Z2478,Z2478⟩,⟨Z3547,(R (R Z7447 u28 28) u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R (R Z7643 u28 28) u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z981 87),(R Z4865 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(R Z5699 u124 124),Z1731,Z1731⟩,⟨(R Z2680 u124 124),Z7103,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4210,(R (R Z7765 u28 28) u64 64),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1125,Z5016,Z1125,Z1125⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z5811 u124 124),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨Z2885,(R (R Z7297 u16 16) u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z473 26),Z4514,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1254,(R Z5274 u124 124),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R Z6446 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R (R Z7376 u16 16) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z698 78),(R Z4712 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1470,Z5450,Z1470,Z1470⟩,⟨(R u113 Z2511 113),(R Z6796 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R Z7474 u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,Z7662,(R u65 Z130 65)⟩,⟨Z1019,(R Z4898 u124 124),Z1019,Z1019⟩,⟨(R u43 Z1802 43),(R Z5727 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2756 u62 62),(R (R Z7182 u16 16) u40 40),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z331,Z4240,(R Z7791 u94 94),Z331⟩,⟨(R u87 Z1183 87),(R Z5039 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2048 u111 111),Z5978,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u126 Z2989 126),(R (R Z7319 u16 16) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4544 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1316 26),(R Z5304 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2250 43),(R (R Z6566 u28 28) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3432,Z7399,Z3432,Z3432⟩⟩,⟨⟨(R Z774 u111 111),Z4772,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u26 Z1530 26),(R Z5473 u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2527 49),Z6825,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3672,(R Z7511 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7574,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1612 87),(R Z5655 u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2603 113),(R Z6854 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,(R Z4038 u124 124),(R Z7700 u94 94),Z178⟩,⟨Z1040,Z4956,Z1040,Z1040⟩,⟨Z1875,(R Z5762 u102 102),Z1875,Z1875⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7232 u40 40),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u70 Z381 70),Z4329,(R (R Z7839 u40 40) u64 64),(R u70 Z381 70)⟩,⟨Z1213,Z5213,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z7341 u16 16),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨Z1392,(R Z5365 u102 102),Z1392,Z1392⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z6765 u16 16),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,⟨Z3505,Z7429,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7611 u64 64),(R u1 Z39 1)⟩,⟨Z936,Z4850,Z936,Z936⟩,⟨Z1658,Z5675,Z1658,Z1658⟩,⟨Z2651,(R Z7057 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R Z218 u6 6),Z4096,(R (R (R Z7740 u28 28) u64 64) u94 94),(R Z218 u6 6)⟩,⟨Z1097,Z5002,Z1097,Z1097⟩,⟨(R u45 Z1892 45),(R Z5791 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2872,(R Z7261 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z406,(R Z4482 u102 102),Z406,Z406⟩,⟨(R u87 Z1230 87),(R Z5260 u102 102),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2213 43),(R Z6378 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 Z3298 127),(R (R Z7360 u16 16) u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4664 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1447,(R Z5392 u102 102),Z1447,Z1447⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z6783 u28 28),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3569,(R (R Z7452 u28 28) u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7648 u28 28),(R u1 Z91 1)⟩,⟨Z992,Z4871,Z992,Z992⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u49 Z2694 49),(R (R Z7131 u28 28) u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4218,(R (R Z7775 u64 64) u94 94),(R (R u70 Z296 70) u102 102)⟩,⟨(R u70 Z1133 70),Z5022,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2020 u40 40),(R Z5828 u102 102),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2893,(R Z7302 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z489,(R Z4522 u102 102),Z489,Z489⟩,⟨Z1292,Z5280,Z1292,Z1292⟩,⟨(R u107 Z2238 107),(R Z6470 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3352,(R (R Z7383 u16 16) u40 40),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4739,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1477,Z5457,Z1477,Z1477⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R Z7478 u40 40) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z4002,(R Z7673 u40 40),Z152⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R u107 Z1819 107),Z5733,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 Z2771 126),(R (R Z7187 u16 16) u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4256,(R (R Z7796 u64 64) u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),Z5047,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u43 Z3009 43),(R (R Z7323 u16 16) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4556,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1326 26),Z5317,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2270 107),(R Z6586 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3437,Z7403,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z805 78),(R Z4776 u102 102),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1575,(R Z5482 u102 102),Z1575,Z1575⟩,⟨(R u49 Z2531 49),Z6834,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3680,(R (R Z7522 u28 28) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7583,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4807,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5659,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u113 Z2616 113),(R Z6863 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z184,Z4062,(R (R Z7704 u64 64) u94 94),Z184⟩,⟨(R Z1065 u23 23),Z4960,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,Z5768,Z1879,Z1879⟩,⟨Z2841,Z7240,Z2841,Z2841⟩⟩,⟨⟨Z386,Z4336,Z386,Z386⟩,⟨Z1217,Z5218,Z1217,Z1217⟩,⟨Z2176,(R Z6286 u16 16),Z2176,Z2176⟩,⟨(R u127 Z3242 127),(R Z7345 u16 16),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z607,Z4608,Z607,Z607⟩,⟨Z1397,Z5369,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6769 u16 16) u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3521,(R Z7434 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3813,(R Z7620 u40 40),(R u70 (R u65 Z62 65) 70)⟩,⟨Z960,Z4855,Z960,Z960⟩,⟨(R Z1674 u94 94),(R Z5682 u102 102),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2667,(R (R Z7062 u16 16) u40 40),Z2667,Z2667⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4108,(R (R Z7748 u28 28) u40 40),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1104,Z5006,Z1104,Z1104⟩,⟨(R u109 Z1930 109),Z5797,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2877,(R Z7272 u40 40),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z443 65),Z4492,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u87 Z1234 87),Z5264,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2219 43),(R Z6414 u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3317,(R (R (R Z7364 u16 16) u40 40) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4680,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5404,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R Z2486 u111 111),(R Z6787 u40 40),(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3575,(R Z7456 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7653 u94 94),(R u65 Z115 65)⟩,⟨Z999,(R (R Z4880 u102 102) u124 124),Z999,Z999⟩,⟨(R Z1779 u102 102),(R Z5714 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2714 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z305,Z4228,(R (R Z7781 u64 64) u94 94),Z305⟩,⟨(R u87 Z1175 87),(R Z5026 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2028,Z5843,Z2028,Z2028⟩,⟨(R Z2942 u125 125),(R Z7308 u16 16),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z500,Z4529,Z500,Z500⟩,⟨(R Z1302 u90 90),(R Z5287 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2242,(R Z6498 u94 94),Z2242,Z2242⟩,⟨Z3363,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3363,Z3363⟩⟩,⟨⟨(R Z748 u16 16),(R Z4743 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5461 u124 124),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u113 Z2519 113),(R Z6812 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,Z7484,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z161,Z4010,(R (R Z7677 u40 40) u64 64),Z161⟩,⟨Z1027,Z4930,Z1027,Z1027⟩,⟨Z1853,Z5739,Z1853,Z1853⟩,⟨Z2787,Z7194,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),Z4274,(R Z7805 u40 40),(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),Z5196,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2093,Z6174,Z2093,Z2093⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7328 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4564,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5321,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u107 Z2277 107),(R Z6630 u40 40),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3463,Z7411,Z3463,Z3463⟩⟩,⟨⟨Z809,Z4780,Z809,Z809⟩,⟨(R u87 Z1600 87),Z5488,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2551 113),(R Z6841 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3686,(R Z7531 u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨(R u26 Z894 26),Z4838,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1627,Z5665,Z1627,Z1627⟩,⟨Z2633,(R Z6871 u40 40),Z2633,Z2633⟩⟩,⟨⟨Z188,Z4078,(R (R Z7722 u40 40) u64 64),Z188⟩,⟨(R u87 Z1072 87),Z4991,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1883,Z5774,Z1883,Z1883⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7248 u28 28) u94 94),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u70 Z392 70),Z4350,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1221,Z5249,Z1221,Z1221⟩,⟨Z2196,Z6306,Z2196,Z2196⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7351 u16 16),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z611,(R Z4628 u102 102),Z611,Z611⟩,⟨Z1404,Z5376,Z1404,Z1404⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6774 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3531,Z7439,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3820,(R Z7629 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z969 87),Z4861,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5693,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2676 u124 124),(R Z7073 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4194,(R (R Z7756 u28 28) u40 40),(R u65 Z239 65)⟩,⟨Z1113,Z5012,Z1113,Z1113⟩,⟨(R Z1964 u40 40),Z5803,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2881,(R Z7293 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1242,Z5270,Z1242,Z1242⟩,⟨(R u43 Z2225 43),Z6430,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3321,(R (R Z7368 u16 16) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z659 109),Z4696,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,Z5444,Z1466,Z1466⟩,⟨(R u113 Z2507 113),(R Z6792 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3599,(R (R Z7460 u64 64) u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z7657 u94 94),(R u65 Z125 65)⟩,⟨Z1008,Z4890,Z1008,Z1008⟩,⟨Z1784,Z5720,Z1784,Z1784⟩,⟨(R Z2731 u125 125),(R Z7176 u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z324 u23 23),Z4234,(R (R Z7785 u40 40) u94 94),(R Z324 u23 23)⟩,⟨(R u87 Z1179 87),(R (R Z5033 u102 102) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2043 u111 111),(R Z5854 u124 124),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u26 Z2956 26),(R (R Z7314 u16 16) u40 40),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u43 Z519 43),Z4536,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1312 26),Z5294,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2246 43),(R (R Z6545 u28 28) u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3394,(R Z7392 u16 16),Z3394,Z3394⟩⟩,⟨⟨Z756,Z4747,Z756,Z756⟩,⟨(R Z1518 u125 125),Z5467,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u49 Z2523 49),(R Z6820 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3653,Z7496,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z166,(R Z4018 u102 102),(R Z7684 u64 64),Z166⟩,⟨Z1031,(R Z4934 u124 124),Z1031,Z1031⟩,⟨(R Z1862 u40 40),(R Z5747 u124 124),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u127 Z2815 127),(R Z7201 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z348,Z4288,(R Z7818 u40 40),Z348⟩,⟨(R u87 Z1195 87),(R Z5200 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2097 u102 102),(R Z6198 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7333 u16 16) u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1383 u28 28),Z5352,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3488,(R Z7417 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z815 78),Z4788,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨(R u113 Z2555 113),(R Z6845 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3712,Z7541,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7568 u28 28),(R u1 Z11 1)⟩,⟨Z821,Z4795,Z821,Z821⟩,⟨(R u87 Z1609 87),(R Z5503 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2579 49),(R Z6851 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z175,Z4030,(R (R Z7696 u28 28) u64 64),Z175⟩,⟨Z1036,Z4947,Z1036,Z1036⟩,⟨Z1869,Z5757,Z1869,Z1869⟩,⟨(R u127 Z2827 127),Z7223,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4324,(R Z7834 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1200 87),Z5210,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3125 45),(R Z7338 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z594,(R Z4578 u124 124),Z594,Z594⟩,⟨Z1389,(R Z5360 u124 124),Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R Z6755 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,(R Z7424 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R Z7601 u94 94),(R u65 Z34 65)⟩,⟨Z932,Z4845,Z932,Z932⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5672 u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2647,(R Z7053 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z193,Z4088,(R (R Z7736 u28 28) u94 94),Z193⟩,⟨Z1093,Z4997,Z1093,Z1093⟩,⟨Z1888,(R Z5783 u124 124),Z1888,Z1888⟩,⟨Z2868,(R Z7258 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z397,Z4476,Z397,Z397⟩,⟨Z1227,(R Z5255 u124 124),Z1227,Z1227⟩,⟨(R Z2204 u110 110),(R Z6346 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7357 u16 16) u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z616,(R (R Z4640 u102 102) u124 124),Z616,Z616⟩,⟨Z1411,Z5384,Z1411,Z1411⟩,⟨Z2479,Z6780,Z2479,Z2479⟩,⟨Z3550,(R Z7448 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7644 u28 28),(R u65 Z71 65)⟩,⟨Z986,(R Z4868 u102 102),Z986,Z986⟩,⟨Z1742,(R Z5702 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2682 49),(R Z7109 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z285 70),Z4212,(R (R Z7767 u28 28) u64 64),(R u70 Z285 70)⟩,⟨(R u70 Z1127 70),Z5017,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1996,(R Z5823 u102 102),Z1996,Z1996⟩,⟨Z2886,(R (R Z7298 u16 16) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z474,Z4516,Z474,Z474⟩,⟨(R u26 Z1255 26),(R Z5277 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2232 107),(R Z6454 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,(R (R Z7377 u16 16) u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4734,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1471,(R Z5451 u124 124),Z1471,Z1471⟩,⟨(R u113 Z2512 113),(R Z6797 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R Z7475 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3976,Z7663,Z139⟩,⟨Z1020,Z4921,Z1020,Z1020⟩,⟨Z1807,(R Z5728 u102 102),Z1807,Z1807⟩,⟨(R Z2759 u62 62),(R Z7183 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4242 u124 124),(R Z7792 u94 94),(R u87 Z332 87)⟩,⟨(R u87 Z1184 87),Z5042,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2080,Z5982,Z2080,Z2080⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7320 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4553,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1317 26),(R Z5307 u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2251 43),(R Z6570 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3433,Z7400,Z3433,Z3433⟩⟩,⟨⟨(R Z775 u111 111),Z4773,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5476,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2528 49),(R Z6828 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,(R Z7512 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7577 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4803,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5656,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u113 Z2604 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,(R Z4040 u124 124),(R Z7701 u94 94),Z179⟩,⟨Z1041,Z4957,Z1041,Z1041⟩,⟨Z1876,(R Z5763 u102 102),Z1876,Z1876⟩,⟨(R u87 Z2832 87),Z7234,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u70 Z382 70),Z4330,(R Z7845 u64 64),(R u70 Z382 70)⟩,⟨Z1214,(R Z5214 u102 102),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6269 u16 16) u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z7342 u16 16) u64 64),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z602,Z4600,Z602,Z602⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨(R u45 Z2330 45),(R Z6766 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,Z7430,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7612 u40 40),(R u1 Z43 1)⟩,⟨(R Z957 u23 23),(R Z4851 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1668,Z5676,Z1668,Z1668⟩,⟨Z2652,(R (R Z7058 u16 16) u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4102,(R (R Z7742 u28 28) u40 40),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1099,Z5003,Z1099,Z1099⟩,⟨(R u45 Z1898 45),(R Z5792 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2873,(R Z7263 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),(R Z4484 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1231 87),Z5261,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2214 43),Z6402,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 Z3300 127),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u45 Z633 45),Z4674,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1456,(R Z5393 u102 102),Z1456,Z1456⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z6784 u94 94),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨Z3570,(R Z7453 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R Z7650 u28 28),(R u1 Z92 1)⟩,⟨Z993,(R Z4873 u124 124),Z993,Z993⟩,⟨Z1771,Z5711,Z1771,Z1771⟩,⟨(R u49 Z2700 49),(R (R Z7136 u28 28) u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z300,Z4220,(R (R Z7776 u40 40) u94 94),Z300⟩,⟨(R u70 Z1137 70),Z5023,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2021 u40 40),(R (R Z5829 u102 102) u124 124),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7303 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4524 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1293,Z5281,Z1293,Z1293⟩,⟨(R u107 Z2239 107),Z6474,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3353,(R (R Z7384 u16 16) u40 40),Z3353,Z3353⟩⟩,⟨⟨Z724,Z4740,Z724,Z724⟩,⟨Z1484,Z5458,Z1484,Z1484⟩,⟨(R u113 Z2516 113),(R Z6805 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,Z7479,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z4004,(R Z7674 u40 40),Z158⟩,⟨Z1024,Z4927,Z1024,Z1024⟩,⟨(R u107 Z1828 107),Z5734,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 Z2775 126),Z7191,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4266,(R Z7797 u40 40),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(R Z5048 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2084,Z6122,Z2084,Z2084⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7324 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4558 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1327 26),Z5318,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2272 107),(R Z6594 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3439,(R Z7405 u40 40),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z806 78),Z4777,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1578,(R Z5483 u102 102),Z1578,Z1578⟩,⟨(R u49 Z2532 49),Z6837,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3682,(R (R Z7525 u28 28) u40 40),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7587 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4808,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1617 127),(R Z5660 u124 124),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2617 113),Z6864,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z4064,Z7707,Z185⟩,⟨(R Z1068 u23 23),Z4961,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1880,Z5769,Z1880,Z1880⟩,⟨Z2844,(R Z7242 u40 40),Z2844,Z2844⟩⟩,⟨⟨Z388,(R Z4338 u102 102),Z388,Z388⟩,⟨Z1218,(R Z5219 u124 124),Z1218,Z1218⟩,⟨Z2177,(R (R Z6290 u16 16) u64 64),Z2177,Z2177⟩,⟨(R u127 Z3244 127),(R (R Z7347 u16 16) u40 40),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z608,(R Z4610 u124 124),Z608,Z608⟩,⟨Z1398,Z5373,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6770 u16 16) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3524,(R Z7435 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R (R Z7622 u40 40) u64 64),(R u65 Z63 65)⟩,⟨(R Z962 u23 23),(R Z4856 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1675 u94 94),(R Z5683 u102 102),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2670,(R Z7064 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z231 65),(R Z4110 u124 124),(R (R Z7753 u28 28) u64 64),(R u65 Z231 65)⟩,⟨Z1106,Z5007,Z1106,Z1106⟩,⟨(R u109 Z1931 109),Z5798,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2878,(R Z7279 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1237 87),(R Z5265 u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2222 43),Z6418,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3318,(R (R Z7365 u16 16) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4682 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5408,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,(R Z7457 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R (R Z7654 u40 40) u94 94),(R u65 Z116 65)⟩,⟨Z1001,Z4883,Z1001,Z1001⟩,⟨(R Z1780 u102 102),(R Z5717 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2719 113),(R Z7166 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z4230,(R (R Z7782 u40 40) u94 94),Z309⟩,⟨(R u87 Z1176 87),(R Z5030 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2029,(R Z5844 u124 124),Z2029,Z2029⟩,⟨Z2946,(R Z7309 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z503 78),Z4530,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1304 u90 90),(R Z5288 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2243 43),Z6526,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3388,(R Z7388 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z749 u16 16),Z4744,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1515 u94 94) u125 125),Z5464,(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u113 Z2520 113),Z6813,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3641,(R Z7485 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z4012,Z7678,Z162⟩,⟨Z1028,Z4931,Z1028,Z1028⟩,⟨(R Z1858 u40 40),(R Z5740 u124 124),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2808 u63 63),(R Z7196 u40 40),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z344,Z4276,Z7808,Z344⟩,⟨(R u87 Z1192 87),Z5197,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2094,Z6182,Z2094,Z2094⟩,⟨(R u107 Z3045 107),(R Z7329 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,Z4565,Z565,Z565⟩,⟨Z1360,Z5322,Z1360,Z1360⟩,⟨(R Z2294 u124 124),Z6638,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3464,Z7412,Z3464,Z3464⟩⟩,⟨⟨Z812,(R Z4781 u124 124),Z812,Z812⟩,⟨Z1601,Z5489,Z1601,Z1601⟩,⟨(R u113 Z2552 113),(R (R Z6842 u28 28) u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3688,(R Z7534 u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7593 u28 28),(R u65 Z29 65)⟩,⟨Z906,Z4839,Z906,Z906⟩,⟨(R (R Z1646 u16 16) u28 28),Z5666,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2639,(R Z6872 u40 40),Z2639,Z2639⟩⟩,⟨⟨Z189,Z4080,(R Z7732 u64 64),Z189⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨Z1884,Z5775,Z1884,Z1884⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7251 u28 28) u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u70 Z393 70),(R Z4360 u124 124),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1222 u23 23),(R Z5250 u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2197,(R Z6314 u94 94),Z2197,Z2197⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7352 u16 16) u64 64),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z612,(R Z4630 u102 102),Z612,Z612⟩,⟨Z1407,Z5377,Z1407,Z1407⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6775 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3533,Z7442,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3825,(R Z7634 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z970,Z4862,Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5694,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2677,(R Z7076 u40 40),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4196,(R (R Z7757 u28 28) u40 40),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1119 u6 6),(R Z5013 u102 102),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z1965 u6 6) u40 40),(R Z5804 u124 124),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2882,(R Z7294 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z462 26),(R Z4502 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1246,Z5271,Z1246,Z1246⟩,⟨(R u107 Z2226 107),Z6434,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3322,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z660 109),(R Z4698 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,(R Z5446 u102 102),Z1467,Z1467⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7463,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7658 u94 94),(R u65 Z126 65)⟩,⟨Z1016,(R Z4891 u124 124),Z1016,Z1016⟩,⟨(R u43 Z1789 43),Z5721,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,(R Z7177 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z325 u23 23),Z4235,(R (R (R Z7786 u40 40) u64 64) u94 94),(R Z325 u23 23)⟩,⟨(R u87 Z1180 87),Z5036,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2044 u111 111),(R Z5857 u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u26 Z2961 26),(R Z7315 u16 16),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u43 Z522 43),Z4538,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1313 26),Z5298,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2247 43),(R Z6554 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3395,(R Z7393 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z758,(R Z4748 u124 124),Z758,Z758⟩,⟨(R u26 Z1520 26),Z5468,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2524 49),Z6822,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3654,(R Z7502 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z167,(R Z4020 u102 102),(R Z7686 u64 64),Z167⟩,⟨Z1032,Z4937,Z1032,Z1032⟩,⟨(R Z1863 u40 40),(R Z5753 u102 102),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u127 Z2818 127),Z7204,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z353,Z4292,(R Z7819 u40 40),Z353⟩,⟨(R u87 Z1196 87),Z5201,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2098 u102 102),Z6214,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z3076 u28 28),(R (R Z7334 u16 16) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4570,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),Z5353,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2303 45),(R Z6739 u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3489,Z7418,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z816 78),Z4789,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u127 Z1605 127),Z5495,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2556 113),(R Z6846 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3713,(R Z7546 u40 40),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7569 u94 94),(R u1 Z18 1)⟩,⟨Z828,(R Z4796 u124 124),Z828,Z828⟩,⟨Z1610,Z5653,Z1610,Z1610⟩,⟨(R u49 Z2588 49),(R Z6852 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z4032,(R Z7697 u94 94),Z176⟩,⟨Z1038,Z4954,Z1038,Z1038⟩,⟨Z1870,(R Z5758 u124 124),Z1870,Z1870⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7226 u64 64),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u40 40),Z4326,(R (R Z7836 u40 40) u64 64),(R (R (R Z379 u6 6) u16 16) u40 40)⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z3195 126),(R Z7339 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z596,(R Z4580 u124 124),Z596,Z596⟩,⟨Z1390,Z5363,Z1390,Z1390⟩,⟨(R u109 Z2324 109),(R Z6758 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,(R Z7425 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7602 u94 94),(R u1 Z37 1)⟩,⟨(R Z933 u90 90),(R Z4846 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5673,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2648,(R Z7055 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z194,(R Z4090 u102 102),(R (R Z7737 u28 28) u94 94),Z194⟩,⟨Z1095,Z4998,Z1095,Z1095⟩,⟨Z1889,(R Z5789 u102 102),Z1889,Z1889⟩,⟨Z2869,(R (R Z7259 u40 40) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z399,Z4478,Z399,Z399⟩,⟨(R u87 Z1228 87),Z5258,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2206 u110 110),Z6350,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7358 u16 16) u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z617,Z4652,Z617,Z617⟩,⟨Z1412,Z5385,Z1412,Z1412⟩,⟨Z2480,Z6781,Z2480,Z2480⟩,⟨Z3563,(R Z7449 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R (R Z7646 u28 28) u40 40),Z88⟩,⟨Z989,Z4869,Z989,Z989⟩,⟨Z1743,Z5708,Z1743,Z1743⟩,⟨(R u49 Z2687 49),(R Z7117 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4214,(R (R Z7770 u40 40) u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1128,(R Z5018 u124 124),Z1128,Z1128⟩,⟨(R Z2017 u40 40),(R Z5824 u102 102),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2888,(R Z7300 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u26 Z475 26),Z4518,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1258 26),Z5278,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2233 107),(R Z6458 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3339,(R Z7379 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4735,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1472,Z5454,Z1472,Z1472⟩,⟨(R u113 Z2513 113),Z6798,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7476 u40 40),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3982,Z7664,Z141⟩,⟨Z1021,Z4922,Z1021,Z1021⟩,⟨(R u107 Z1815 107),(R (R Z5729 u102 102) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2762 126),(R Z7184 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4244 u124 124),(R (R Z7793 u64 64) u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),Z5043,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2081,Z6010,Z2081,Z2081⟩,⟨Z2999,(R Z7321 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),Z4554,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1324 26),Z5315,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2252 43),(R Z6574 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3434,(R Z7401 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z776 u111 111),Z4774,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1572,(R Z5478 u124 124),Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R Z6830 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3677,(R Z7513 u94 94),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7578 u28 28),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4805 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1614 127),Z5657,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2605 113),(R Z6857 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z4054,(R Z7702 u94 94),Z182⟩,⟨Z1042,(R Z4958 u102 102),Z1042,Z1042⟩,⟨Z1877,(R Z5764 u102 102),Z1877,Z1877⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7238 u28 28),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u70 Z383 70),Z4331,(R Z7847 u64 64),(R u70 Z383 70)⟩,⟨Z1215,Z5216,Z1215,Z1215⟩,⟨Z2155,(R (R Z6270 u16 16) u40 40),Z2155,Z2155⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z7343 u16 16) u28 28),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z603,Z4602,Z603,Z603⟩,⟨Z1394,Z5367,Z1394,Z1394⟩,⟨(R u45 Z2331 45),(R Z6767 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3517,Z7432,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7618 u40 40),(R u1 Z44 1)⟩,⟨(R Z958 u23 23),Z4853,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1669,(R Z5677 u124 124),Z1669,Z1669⟩,⟨Z2660,(R (R Z7059 u16 16) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4104,(R Z7743 u28 28),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1100,(R Z5004 u102 102),Z1100,Z1100⟩,⟨(R u45 Z1899 45),(R (R Z5793 u102 102) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2874,(R (R Z7264 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1232 87),Z5262,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2216 43),Z6406,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3304 126),(R (R Z7362 u16 16) u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4676,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1460 u90 90),(R (R Z5394 u102 102) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2484 u110 110) u111 111),Z6785,(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,⟨Z3572,(R Z7454 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R (R Z7651 u28 28) u64 64),(R u1 Z100 1)⟩,⟨Z995,(R Z4877 u102 102),Z995,Z995⟩,⟨Z1772,Z5712,Z1772,Z1772⟩,⟨(R u113 Z2708 113),(R (R Z7139 u40 40) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,(R Z4222 u102 102),(R Z7778 u94 94),Z302⟩,⟨(R u70 Z1140 70),Z5024,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2025,(R (R Z5832 u102 102) u124 124),Z2025,Z2025⟩,⟨(R u113 Z2928 113),(R Z7305 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4526,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1299,(R Z5282 u124 124),Z1299,Z1299⟩,⟨(R u107 Z2240 107),Z6478,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3357,(R (R Z7385 u16 16) u40 40),Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),Z4741,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1487,Z5459,Z1487,Z1487⟩,⟨(R u113 Z2517 113),(R Z6808 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R Z7482 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z4006,(R Z7675 u40 40),Z159⟩,⟨Z1025,Z4928,Z1025,Z1025⟩,⟨Z1837,(R Z5735 u124 124),Z1837,Z1837⟩,⟨(R u126 Z2778 126),(R Z7192 u28 28),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z341,Z4268,(R Z7803 u40 40),Z341⟩,⟨(R u87 Z1189 87),(R Z5051 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2085,(R Z6134 u94 94),Z2085,Z2085⟩,⟨(R u107 Z3041 107),(R (R Z7326 u16 16) u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4560 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5319 u102 102),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2273 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3460,Z7406,Z3460,Z3460⟩⟩,⟨⟨(R u78 Z807 78),Z4778,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1584,(R Z5484 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2549 113),(R (R Z6839 u28 28) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3683,(R Z7526 u28 28),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7588 u28 28) u94 94),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4809,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5663,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨Z2626,(R Z6869 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z186,Z4074,Z7710,Z186⟩,⟨(R u87 Z1070 87),Z4962,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1881,Z5770,Z1881,Z1881⟩,⟨Z2847,Z7246,Z2847,Z2847⟩⟩,⟨⟨(R u70 Z390 70),Z4346,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1219,Z5247,Z1219,Z1219⟩,⟨Z2178,Z6298,Z2178,Z2178⟩,⟨(R u127 Z3246 127),(R Z7348 u16 16),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z609,(R Z4612 u124 124),Z609,Z609⟩,⟨Z1399,(R Z5374 u102 102),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3525,Z7436,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,Z7623,(R u65 Z64 65)⟩,⟨(R u87 Z967 87),Z4859,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1678,(R (R Z5684 u102 102) u124 124),Z1678,Z1678⟩,⟨Z2673,(R (R Z7067 u16 16) u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),(R Z4112 u124 124),(R (R Z7754 u28 28) u40 40),(R u65 Z232 65)⟩,⟨Z1108,Z5008,Z1108,Z1108⟩,⟨(R u109 Z1936 109),(R Z5799 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2879,(R Z7281 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z449 65),Z4496,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1238,Z5268,Z1238,Z1238⟩,⟨(R u43 Z2223 43),Z6422,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3319,(R (R Z7366 u16 16) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4684 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1464 u124 124),(R Z5409 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2505 49),Z6789,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R Z7458 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7655 u94 94),(R u65 Z117 65)⟩,⟨Z1002,(R Z4886 u124 124),Z1002,Z1002⟩,⟨Z1781,Z5718,Z1781,Z1781⟩,⟨(R u113 Z2720 113),(R Z7173 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,Z4232,(R (R Z7783 u40 40) u94 94),Z315⟩,⟨(R u87 Z1177 87),(R Z5031 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,(R Z5847 u124 124),Z2032,Z2032⟩,⟨Z2949,(R (R Z7310 u16 16) u28 28),Z2949,Z2949⟩⟩,⟨⟨(R Z509 u90 90),Z4531,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1305 u90 90),(R (R Z5289 u102 102) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2244 43),(R (R Z6534 u28 28) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,(R Z7390 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z750,Z4745,Z750,Z750⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z5465 u102 102),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u113 Z2521 113),Z6814,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R Z7488 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z4014,(R Z7681 u64 64),Z164⟩,⟨Z1029,Z4932,Z1029,Z1029⟩,⟨(R Z1859 u40 40),Z5743,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R (R Z2809 u23 23) u63 63),Z7197,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z345 87),Z4280,Z7809,(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),Z5198,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2095,Z6186,Z2095,Z2095⟩,⟨(R Z3073 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z567,Z4566,Z567,Z567⟩,⟨(R Z1381 u28 28),Z5323,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),(R Z6658 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,(R Z7413 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z813,Z4784,Z813,Z813⟩,⟨(R u127 Z1602 127),Z5490,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2553 113),(R Z6843 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3707,(R Z7535 u94 94),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,(R Z7598 u94 94),(R u65 Z30 65)⟩,⟨Z921,Z4840,Z921,Z921⟩,⟨(R (R Z1647 u28 28) u64 64),Z5667,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2642,(R (R Z6873 u40 40) u64 64),Z2642,Z2642⟩⟩,⟨⟨Z190,Z4082,(R (R Z7733 u28 28) u94 94),Z190⟩,⟨Z1077,Z4993,Z1077,Z1077⟩,⟨Z1885,(R Z5776 u124 124),Z1885,Z1885⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7255 u28 28),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u70 Z394 70),Z4470,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1223 u23 23),Z5252,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2201,(R Z6326 u40 40),Z2201,Z2201⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z613,(R Z4632 u102 102),Z613,Z613⟩,⟨Z1408,Z5378,Z1408,Z1408⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6777 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3545,(R Z7443 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3826,(R Z7637 u40 40),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z979 87),Z4863,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5695 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2678 u124 124),Z7078,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u70 Z276 70),Z4206,(R (R (R Z7758 u28 28) u40 40) u64 64),(R u70 Z276 70)⟩,⟨(R Z1121 u6 6),Z5014,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1966 u6 6) u40 40),Z5807,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2883,(R Z7295 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z463,(R Z4504 u124 124),Z463,Z463⟩,⟨Z1247,Z5272,Z1247,Z1247⟩,⟨(R u107 Z2228 107),Z6438,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R (R Z7371 u16 16) u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u109 Z663 109),(R Z4700 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,Z5448,Z1468,Z1468⟩,⟨(R u113 Z2509 113),Z6794,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7467 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R Z7659 u64 64) u94 94),(R u65 Z127 65)⟩,⟨Z1017,Z4894,Z1017,Z1017⟩,⟨(R u43 Z1792 43),(R Z5722 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2737,(R (R Z7178 u16 16) u28 28),Z2737,Z2737⟩⟩,⟨⟨(R Z326 u23 23),Z4236,(R Z7787 u94 94),(R Z326 u23 23)⟩,⟨(R u87 Z1181 87),Z5037,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2046 u111 111),(R Z5863 u124 124),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u26 Z2962 26),(R Z7316 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u43 Z525 43),Z4540,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1314 26),Z5299,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2248 43),(R Z6562 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3397,(R (R Z7396 u16 16) u64 64),Z3397,Z3397⟩⟩,⟨⟨(R Z772 u111 111),Z4768,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1521,Z5469,Z1521,Z1521⟩,⟨(R u49 Z2525 49),(R Z6823 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3656,(R Z7503 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z172,Z4024,(R (R Z7688 u28 28) u94 94),Z172⟩,⟨Z1033,Z4941,Z1033,Z1033⟩,⟨Z1864,Z5754,Z1864,Z1864⟩,⟨(R u127 Z2821 127),Z7215,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z359,Z4296,(R (R Z7822 u40 40) u64 64),Z359⟩,⟨(R u87 Z1197 87),Z5203,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2099 u102 102),Z6218,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7335 u16 16),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4572,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),(R Z5355 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2306 45),(R Z6742 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,Z7419,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z817 78),Z4790,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u87 Z1606 87),(R Z5496 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2557 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3715,(R Z7552 u40 40),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38062 ok38062)
