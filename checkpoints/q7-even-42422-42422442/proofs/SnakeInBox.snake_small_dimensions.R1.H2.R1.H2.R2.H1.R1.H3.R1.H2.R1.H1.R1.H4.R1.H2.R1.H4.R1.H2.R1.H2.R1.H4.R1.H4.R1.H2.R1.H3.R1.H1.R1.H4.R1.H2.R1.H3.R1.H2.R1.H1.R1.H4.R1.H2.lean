import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 33538393350187) (lf 8264961087021922041886) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772246155) (lf 116010288283668) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749316948012) (lf 7674638258362913259556) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 900803497552822404) (lf 954852741804097566) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751766697) (lf 8265006128515753967656) (lf 106114751766697) (lf 106114751766697)) (node (lf 1990867) (lf 127558315606120) (lf 1990867) (lf 1990867)) (node (lf 9445818464106941382832) (lf 7674701309857208188966) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 1008913531800387648) (lf 12282159239) (lf 12282159239)) (node (lf 105565532782744) (lf 8264979114614571089974) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827019) (lf 792708305234821128) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 140749300006960) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 819738703118647320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7822347334334842257472) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 855774093314916372) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1044939574134423612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 15906218155) (lf 8855301933377975222302) (lf 15906218155) (lf 15906218155)) (node (lf 12322920481182758551566) (lf 1044951123033391140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13503521126143666995278) (lf 1098979475154960420) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080497675) (lf 878307491728326696) (lf 2080497675) (lf 2080497675)) (node (lf 4094058533) (lf 8855392010868080934952) (lf 4094058533) (lf 4094058533)) (node (lf 680007) (lf 1044951124778221630) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 1153018273038991402) (lf 16443662549) (lf 16443662549))) (node (node (lf 14564139161) (lf 1008919579315667022) (lf 14564139161) (lf 14564139161)) (node (lf 137451705688234) (lf 1008906378532192310) (lf 137451705688234) (lf 137451705688234)) (node (lf 193520556802128) (lf 1098979473275912200) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457297) (lf 8781695110963702595632) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663433) (lf 900803493458673688) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 8265069196502723313736) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642343) (lf 140749299908628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375437) (lf 1071986461069115452) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221798021) (lf 837753098071392280) (lf 13221798021) (lf 13221798021)) (node (lf 12819194023) (lf 8265096195010743402526) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 116010826154026) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 1153029267752779812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219401) (lf 878307492667850806) (lf 5436219401) (lf 5436219401)) (node (lf 11437512784544503578646) (lf 7600896322462261133356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826967) (lf 828740405888663560) (lf 1826967) (lf 1826967)) (node (lf 1693419988264484952) (lf 140748897353770) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 999903581552427150) (lf 711652309108768792) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341791) (lf 864793391090106426) (lf 4228341791) (lf 4228341791)) (node (lf 1925351) (lf 9002947931467330224136) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1062947375842558002) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160359) (lf 8855392002071987912728) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135164195684672269221896) (lf 123153356161100) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404841) (lf 17180360724) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424599) (lf 1153035866970128452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 756694358199435294) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 6863008542915004121128) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 950373882396278832) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363505) (lf 828759099599880230) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1008900880974053420) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 8781388844198808289288) (lf 15101272277) (lf 15101272277)) (node (lf 17181917428) (lf 1153019372953288752) (lf 17181917428) (lf 17181917428))) (node (node (lf 1466531) (lf 6862963498122637312024) (lf 1466531) (lf 1466531)) (node (lf 175926223011888) (lf 8855392020763685584954) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693637) (lf 792711603769704462) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 1098982775032021054) (lf 3391789) (lf 3391789))) (node (node (lf 8560118009301034123400) (lf 6715389548831227346974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668971721) (lf 122607895642120) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288176133265261412394) (lf 8781397866791225835556) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 7379535385880762466334) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 1004393987374891044) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 1153018272636338212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 1008893184392585246) (lf 1138699) (lf 1138699)) (node (lf 1080969475564863656) (lf 7600959370658021179432) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 122608297689148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 1153035864956862502) (lf 16846332147) (lf 16846332147))) (node (node (lf 48929945329673) (lf 107215269593152) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638710399003) (lf 864791189114060854) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056395) (lf 8707655911099364409352) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 8781505959779352690736) (lf 3326211) (lf 3326211))) (node (node (lf 15503532199) (lf 7600896311467144855576) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 101166210138132) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 1044942872669356092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 15906218149) (lf 7822320294045380313118) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 140751649669156) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 936838887815741476) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301854223) (lf 927833893154439208) (lf 5301854223) (lf 5301854223)) (node (lf 7852154917) (lf 1080956277599633448) (lf 7852154917) (lf 7852154917)) (node (lf 974871) (lf 140751649882174) (lf 974871) (lf 974871)) (node (lf 8121147507) (lf 1153019372550635562) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080595979) (lf 1080980471888609364) (lf 2080595979) (lf 2080595979)) (node (lf 35738222026797) (lf 8265096208204882935862) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821457) (lf 1044909887320457224) (lf 17248821457) (lf 17248821457)) (node (lf 3408153) (lf 9003074054247129382960) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128485) (lf 8855337958876459368472) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 954873080219074632) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738601) (lf 936846584397053972) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 140753863868476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 2617319431) (lf 2617319431)) (node (lf 16040583339) (lf 1008893186003435550) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434569) (lf 950367284923760682) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992432) (lf 9002947946860493013028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1225023082331226120) (lf 1008913531129298998) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101717107957927) (lf 837764096744439852) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002143725928598) (lf 74770817384456) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1007723) (lf 7674728333653995716650) (lf 1007723) (lf 1007723))) (node (node (lf 15101075615) (lf 8855148807692109463576) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 8265042167208377647162) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1153049057083326472) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 1153025970157371442) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289445) (lf 1080947481506611224) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 1008919574282502222) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 1098992666072973332) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490139) (lf 1153049061915164752) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1677795333) (lf 878296495940796446) (lf 1677795333) (lf 1677795333)) (node (lf 7583703085) (lf 8264961092519480180776) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595529) (lf 1062965522348212272) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 1153018272770555942) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691192343) (lf 107214866939962) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 8265069181109560524844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 747672308961034248) (lf 15101272217) (lf 15101272217)) (node (lf 7986864191) (lf 1044936280431722544) (lf 7986864191) (lf 7986864191))) (node (node (lf 95119098552453) (lf 7822194189957278826520) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 1080966173204283450) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 936826793187835918) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 1044949475108126800) (lf 3162419) (lf 3162419))) (node (node (lf 10994736881380184383522) (lf 774706002426953758) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769540) (lf 1044951121154342920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 828755800930730020) (lf 15906726059) (lf 15906726059)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 59927477723173) (lf 8264979101420431556638) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802504266) (lf 1004399484933111844) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175177901) (lf 7674647265562168016932) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 89620801847326) (lf 1663115) (lf 1663115)) (node (lf 102816619585683) (lf 927833887450169384) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070630109380) (lf 127558314950716) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056519836713138) (lf 1153051258119880742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 1080973874818842696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 32439015923739) (lf 8855301946572114755638) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 7674647250169005228040) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))) (node (node (lf 15503646887) (lf 837753101628162072) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 1008911877701107776) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 93462515236884) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 1044949469739221052) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 11879669903) (lf 927828389892030494) (lf 11879669903) (lf 11879669903)) (node (lf 131405532717199) (lf 122607895887910) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 1098968476816998436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671480967) (lf 878307491996762156) (lf 10671480967) (lf 10671480967)) (node (lf 7852236821) (lf 819749695282135084) (lf 7852236821) (lf 7852236821)) (node (lf 1777863) (lf 1062965524495695952) (lf 1777863) (lf 1777863)) (node (lf 974903) (lf 140749837778986) (lf 974903) (lf 974903))) (node (node (lf 1288046537603203086) (lf 123158389522528) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35738356244535) (lf 1008906380142968886) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 140746615652360) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 936849889508851762) (lf 3522841) (lf 3522841))) (node (node (lf 10920940892388331913224) (lf 1008889885857775640) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8486430125394151096454) (lf 954876376337989708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 114361557975060) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457359) (lf 8707800055974254477374) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 16040583311) (lf 7084324435803647606824) (lf 16040583311) (lf 16040583311)) (node (lf 7583965263) (lf 1062965521945559082) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 1153049058962374692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 878307492936286266) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901717) (lf 6272631650169745866760) (lf 8120901717) (lf 8120901717)) (node (lf 2056379) (lf 1153035865225297962) (lf 2056379) (lf 2056379))) (node (node (lf 123158188507288) (lf 7084306412609045069848) (lf 123158188507288) (lf 123158188507288)) (node (lf 12819292319) (lf 954865381221695546) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 738668408241160206) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 114361557975100) (lf 3326247) (lf 3326247))) (node (node (lf 101716705222793) (lf 7084306415907579953182) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 1080980466855444564) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 140753461166100) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440993) (lf 1153055658985029712) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 878304192522305566) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583834161) (lf 837761894768394280) (lf 7583834161) (lf 7583834161)) (node (lf 123159329751240) (lf 140751649767472) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303419314385) (lf 1044936279760633894) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893331) (lf 107215269232704) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 954857687056285740) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 1153012773199069192) (lf 761883) (lf 761883)) (node (lf 210014640652350) (lf 140749837828144) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1026915284316102818) (lf 6863008534118911098904) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197695665) (lf 8265042170506912530496) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 7674701296663068655630) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 140751448506448) (lf 3424567) (lf 3424567))) (node (node (lf 11611234443) (lf 8855211861385427648542) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769480) (lf 116008006352910) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 8560054952304818077732) (lf 15772246187) (lf 15772246187)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 11879686315) (lf 864777994974527518) (lf 11879686315) (lf 11879686315)) (node (lf 61028331806735) (lf 122606552842276) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211051) (lf 855785095276511268) (lf 7584211051) (lf 7584211051))) (node (node (lf 1417355) (lf 878296496611885096) (lf 1417355) (lf 1417355)) (node (lf 1089973376620322978) (lf 92367030419496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729171) (lf 17180549180) (lf 729171) (lf 729171)) (node (lf 7852679253) (lf 7010555475006696325162) (lf 7852679253) (lf 7852679253))) (node (node (lf 12416393367) (lf 131954482479180) (lf 12416393367) (lf 12416393367)) (node (lf 138001528610987) (lf 8855337975369133785142) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 8781587024572645507120) (lf 3244303) (lf 3244303))) (node (node (lf 1384489) (lf 7822284261949826400280) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 1008916274136842312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 101166881308692) (lf 16577781927) (lf 16577781927)) (node (lf 3408201) (lf 140751447654460) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 878294296514854936) (lf 11074084997) (lf 11074084997)) (node (lf 16040468647) (lf 86869472280606) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125265038) (lf 140752454991910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 1153025969217847332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 94568939716652) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 819749698234925100) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 1099008065611399276) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164312) (lf 1044928579018129450) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551816850382935736334) (lf 6715326495137909162008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 7600923351756606799930) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1153025967338799112) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 140749837844530) (lf 3473695) (lf 3473695))) (node (node (lf 128104447402149) (lf 8265069170114444247064) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 1008922871206674508) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 104457765879828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 8781695118660283990078) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 1080953530968047640) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731369614) (lf 7822194198753371848744) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192781) (lf 140752455024682) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1153052357497307172) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5704425491) (lf 954870335869190202) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841255) (lf 7600959372857044434988) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 7231862342004387381256) (lf 6510288921) (lf 6510288921)) (node (lf 17249034477) (lf 9003074050948594499626) (lf 17249034477) (lf 17249034477))) (node (node (lf 417827) (lf 7822176175558769311768) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 8265069188806141919290) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 765690006005432334) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 134152767569980) (lf 3195179) (lf 3195179))) (node (node (lf 6789194545579406164104) (lf 7822176178857304195102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 1004393985495842824) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 747687702123823140) (lf 7449976939) (lf 7449976939)) (node (lf 3539297) (lf 1153052362329145452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187370117) (lf 900827138461597726) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686381) (lf 7379562412976084877352) (lf 16174686381) (lf 16174686381)) (node (lf 131956429430984) (lf 14966784060) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818464107210014928) (lf 1044926379994873894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 105565532897448) (lf 7084387493895012302902) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007691) (lf 7674611221371986198536) (lf 1007691) (lf 1007691)) (node (lf 17248821441) (lf 1044931877553012784) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 7600878297068635340824) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 954868679756578880) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 792723697592205332) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 1099008063799459948) (lf 3391803) (lf 3391803))) (node (node (lf 15772115115) (lf 7379517371482252951582) (lf 15772115115) (lf 15772115115)) (node (lf 7181279307) (lf 1098994317085540366) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 828759099465662500) (lf 62129722466349) (lf 62129722466349)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 8855256897381701435422) (lf 59926672416811) (lf 59926672416811)) (node (lf 1053955576127045770) (lf 116010422517780) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429720636300764741676) (lf 8560081973902582349860) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900812293645844612) (lf 954870333990141982) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030833321) (lf 8855301938875533361192) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728659) (lf 130856045183086) (lf 1728659) (lf 1728659)) (node (lf 9445818463007429755056) (lf 1153025969352065062) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6715326495144419672198) (lf 1080969474624847936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 7231916385199915925512) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 7674701315354766327856) (lf 3227907) (lf 3227907))) (node (node (lf 10847144912192639614982) (lf 7084387477402337886232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 936838887815544852) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 1062953972912341052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 864777997927317534) (lf 11879686309) (lf 11879686309)) (node (lf 12322920481182758518798) (lf 1044957720103157796) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192090831) (lf 140749837729828) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301723147) (lf 900812295390167080) (lf 5301723147) (lf 5301723147)) (node (lf 4094058517) (lf 954855488033030184) (lf 4094058517) (lf 4094058517)) (node (lf 679959) (lf 1062965523287736382) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 828760199379959850) (lf 16443547861) (lf 16443547861))) (node (node (lf 119309428007049) (lf 113257751363619) (lf 119309428007049) (lf 119309428007049)) (node (lf 137451504287914) (lf 1080963973643862070) (lf 137451504287914) (lf 137451504287914)) (node (lf 193520556769360) (lf 140749837500424) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490065) (lf 9003056039848619868208) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128487) (lf 7600959361861928157208) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 8855365006862502707272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 101167015542804) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391821) (lf 1099008059235991612) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 878304192119652376) (lf 1105927) (lf 1105927)) (node (lf 11476983951) (lf 8855392005370522796062) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434573) (lf 116009885728810) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 8560226089090658467876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 149538950201352) (lf 100066497495094) (lf 149538950201352) (lf 149538950201352)) (node (lf 11437512780695877238806) (lf 7822257251347178405932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023623) (lf 639585917903945736) (lf 2023623) (lf 2023623)) (node (lf 1693419988130267224) (lf 7674701312056231444522) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302681) (lf 7600770210677578252312) (lf 1302681) (lf 1302681)) (node (lf 4228309023) (lf 900822185156345914) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1153035862943596552) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 1098976173398392882) (lf 3227941) (lf 3227941))) (node (node (lf 128104447402121) (lf 954846691940007960) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527523827993837576) (lf 131949449314380) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608430249) (lf 140750239547412) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490135) (lf 1153051260133146692) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 756691603313459230) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703017) (lf 7084369471799921393704) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 1004417077924724784) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 792724797909237798) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910035) (lf 1080966172667043898) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322663) (lf 1080958476085723180) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 1153011673687425032) (lf 14564368585) (lf 14564368585)) (node (lf 17181917420) (lf 101166881407024) (lf 17181917420) (lf 17181917420))) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 954865383637680186) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693605) (lf 1153018271159943182) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 140750240546878) (lf 3506477) (lf 3506477))) (node (node (lf 8560118009301034107016) (lf 6862963501421172195358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013001) (lf 116007604027400) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 1153012775078117412) (lf 16040960235) (lf 16040960235)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 837756397210255390) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 950352990869733412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 828760198977306660) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 1008913529518686238) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 8265042157312772997160) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 116011630624828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 8707908129171172032550) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261021641035644936) (lf 109964249628744) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064487979) (lf 7600923349557583544374) (lf 33539064487979) (lf 33539064487979)) (node (lf 137453853360330) (lf 1153018270757289992) (lf 137453853360330) (lf 137453853360330)) (node (lf 3350935) (lf 1153025970023153712) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 7822257240352062128152) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 8855392024062220468288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 855775192826560532) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 1062957271447273532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 8265042151815214858270) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858267791) (lf 140752454975524) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 1044925280483246116) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593097067773902854) (lf 1008913530189774888) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7852154901) (lf 6863008545114027376684) (lf 7852154901) (lf 7852154901)) (node (lf 12618104419557378146326) (lf 140752455188542) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 991351) (lf 101166478753834) (lf 991351) (lf 991351))) (node (node (lf 3959676955) (lf 116561319755860) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 8855392018564662329398) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564909264) (lf 1062924286098374664) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424537) (lf 1153051258790969392) (lf 3424537) (lf 3424537))) (node (node (lf 57727112224777) (lf 900803496411463704) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 8855446071655795523656) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 1098976173398310932) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359055) (lf 7674728344649111994430) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 89620398833688) (lf 4764803079) (lf 4764803079)) (node (lf 16040419471) (lf 1080950780041494558) (lf 16040419471) (lf 16040419471)) (node (lf 5436465225) (lf 950373881993625642) (lf 5436465225) (lf 5436465225)) (node (lf 13577312605488510795824) (lf 1153035864822644772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 149538950479880) (lf 100066497855542) (lf 149538950479880) (lf 149538950479880)) (node (lf 101717107957911) (lf 7379562415175108132908) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 936823494652624904) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 8560226092389193351210) (lf 1007675) (lf 1007675))) (node (node (lf 1581209) (lf 711652312061558808) (lf 1581209) (lf 1581209)) (node (lf 12819325111) (lf 8855337977568157040698) (lf 12819325111) (lf 12819325111)) (node (lf 1925315) (lf 1153051256106614792) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 1153055656971763762) (lf 3211559) (lf 3211559))) (node (node (lf 101716168319113) (lf 6346436652957855711262) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 1080977168320561230) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 140751447654420) (lf 132506789159081) (lf 132506789159081)) (node (lf 3318163) (lf 8781713142954398154832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751668233) (lf 819744752982736926) (lf 2751668233) (lf 2751668233)) (node (lf 4362477609) (lf 819747499211669544) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353743) (lf 1062972119417978928) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347153) (lf 101166210318374) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563219) (lf 900825489529700416) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 927836089292013612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233)) (node (lf 210014909153390) (lf 1062950678941237296) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 125905692598437) (lf 8264916047727113371672) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 900825483691229248) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1044913185855340558) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 1062963873617641552) (lf 3391797) (lf 3391797))) (node (node (lf 10994736873683535806474) (lf 7600833264370896437278) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 1044957718224109576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 765702100633337892) (lf 16846282987) (lf 16846282987)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 11068316686594672508964) (lf 8855274911780210950174) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12249124504285601153092) (lf 950357388916310052) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906676909) (lf 9002812838871671652388) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 86869472206878) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 954855485617045544) (lf 133603213631667) (lf 133603213631667)) (node (lf 118761551708356) (lf 129756532932668) (lf 118761551708356) (lf 118761551708356)) (node (lf 2007157) (lf 6567833617236861780010) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275853262856) (lf 109964249989192) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94905178124558541550665754) (lf 864791192066850870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 101164197052424) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1153029268558086192) (lf 3293449) (lf 3293449))) (node (node (lf 15503515783) (lf 7379562404179991855128) (lf 15503515783) (lf 15503515783)) (node (lf 125907571875973) (lf 1080969471739166784) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 936842186350477332) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 1062963868517138492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 16040468651) (lf 954849988058906654) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297862) (lf 122606687060006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 140748494700580) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 954857684640038947) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852040213) (lf 7822239236948668891180) (lf 7852040213) (lf 7852040213)) (node (lf 2023641) (lf 140751650029648) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 855777391849996330) (lf 16577880247) (lf 16577880247))) (node (node (lf 1288063580369010710) (lf 131954482544752) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 35738356244511) (lf 1080963974181027894) (lf 35738356244511) (lf 35738356244511)) (node (lf 843811) (lf 7231979435594699227144) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 1062950679075455026) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 1080947480969445400) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1008919572671742028) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 129754720993300) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3539279) (lf 8781587032269226901566) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 1008889885857439768) (lf 10134560903) (lf 10134560903)) (node (lf 855780697633505422) (lf 7379472340983537303592) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395977) (lf 1071972721200316458) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 8781713118765142343716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 115460667523219) (lf 900827140340645946) (lf 115460667523219) (lf 115460667523219)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 6493992579054663139336) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 8707908131370195288106) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 7379454317788934766616) (lf 303139) (lf 303139)) (node (lf 864796144299327646) (lf 1008908577555447866) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1597603) (lf 7674584203072756809742) (lf 1597603) (lf 1597603)) (node (lf 3457321) (lf 127555697705020) (lf 3457321) (lf 3457321))) (node (node (lf 128105521225897) (lf 7379454321087469649950) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 1080987063925211232) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 6272640672762163413028) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473761) (lf 8781713156148537688168) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79791760605869319544422404) (lf 864780749256523806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11216124835161333661736) (lf 7822257249148155150376) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131955422773448) (lf 140752455073840) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419314353) (lf 1062950678270148646) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671562903) (lf 927847087293972544) (lf 10671562903) (lf 10671562903)) (node (lf 101717107875993) (lf 8855446056262632734764) (lf 101717107875993) (lf 101717107875993)) (node (lf 680011) (lf 6494019600652427411464) (lf 680011) (lf 680011)) (node (lf 1720442135784570942) (lf 855780690384879664) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 8412490009117514285188) (lf 7084369463003828371480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 8855337980866691924032) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 1153025967741452302) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 1062977067757174888) (lf 3506487) (lf 3506487))) (node (node (lf 15772000427) (lf 774706005379743774) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443753096) (lf 950352989393338382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 8707628904894762926116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 7600923336363444011038) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556295) (lf 1004407181514620964) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 936849888569327652) (lf 7584211023) (lf 7584211023))) (node (node (lf 1417349) (lf 837761900606865448) (lf 1417349) (lf 1417349)) (node (lf 1089971177395601554) (lf 8265069178910537269288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 17181597756) (lf 729159) (lf 729159)) (node (lf 8121131109) (lf 7674638261661448142890) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715094462601) (lf 10939727948) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 900819989085880374) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401323098192) (lf 1044936277747367944) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293455) (lf 9002947953457562779696) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663461) (lf 8265006119719660945432) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 1080973869248512072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 96761050169364) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 1062977062656868412) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 819744752580083736) (lf 13221568645) (lf 13221568645)) (node (lf 12819243151) (lf 8265069173412979130398) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 950356289807319082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 7674728330355460833316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288457225) (lf 107213927415852) (lf 3288457225) (lf 3288457225)) (node (lf 34638307680295) (lf 7084387488397454164012) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 140753461993582) (lf 1728663) (lf 1728663)) (node (lf 1693419988264583272) (lf 1062942977796046890) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671546511) (lf 6862900447727854010392) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 7822284280641524072506) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1153029265873731592) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 855781789896507442) (lf 3490079) (lf 3490079))) (node (node (lf 101716705222823) (lf 8855364980474223640600) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 1080980466318344268) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 114354578489364) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473749) (lf 8781713133058793504830) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 89620399194136) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731336846) (lf 8264916056523206393896) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223437) (lf 122607895969840) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 1153055656032239652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893637) (lf 1008908582051905594) (lf 1677893637) (lf 1677893637)) (node (lf 105015642841239) (lf 8265042159511796252716) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 7674584199774221926408) (lf 8120901705) (lf 8120901705)) (node (lf 16846332141) (lf 1153051258388316202) (lf 16846332141) (lf 16846332141))) (node (node (lf 1351843) (lf 8264898033328603856920) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 8855364999165921312826) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 8707628892800135020558) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 17181376572) (lf 3244331) (lf 3244331))) (node (node (lf 8560118009301034123428) (lf 8264898036627138740254) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 950352988990685192) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 7674593222366639472676) (lf 7315742763) (lf 7315742763)) (lf 3162467))) (node (node (node (lf 110512261111941) (lf 89620801486878) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953460905) (lf 864783492532666408) (lf 12953460905) (lf 12953460905)) (node (lf 696403) (lf 116011228921918) (lf 696403) (lf 696403)) (node (lf 9445818464107210014896) (lf 1062940778772791334) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282159251) (lf 1008911876090232867) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897432) (lf 7379535399074901999670) (lf 105565532897432) (lf 105565532897432)) (node (lf 614427) (lf 8707628889501600137224) (lf 614427) (lf 614427)) (node (lf 141303352131776) (lf 1062946276330930224) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10846928731713944436742) (lf 7822239225953552613400) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 1008911876090331200) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 801730896981164052) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 140753327554668) (lf 3350935) (lf 3350935))) (node (node (lf 8633913990596238000266) (lf 819741998700740638) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996939) (lf 140752454795278) (lf 5167996939) (lf 5167996939)) (node (lf 13429734148749317144652) (lf 792723698397610020) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211631))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 819742001653530654) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 14160461844) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148748914294828) (lf 8707655926492527198244) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 900812294652502150) (lf 1008893184392323102) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132504104607917) (lf 864783495485456424) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 17181597880) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 1153029267886997542) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 837769594302578742) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 7674638242969750470664) (lf 1728715) (lf 1728715)) (node (lf 3252619) (lf 8560145030894435418160) (lf 3252619) (lf 3252619))) (node (node (lf 12282306727) (lf 7379535382582227583000) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 8855365002464456196160) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1098968476816801812) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 140750239547452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 900806791993557022) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 1062965521542905892) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194347) (lf 855774093315112996) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080497671) (lf 900827139132686376) (lf 2080497671) (lf 2080497671)) (node (lf 7852236851) (lf 8855446054063609479208) (lf 7852236851) (lf 7852236851)) (node (lf 974919) (lf 1071972722542493758) (lf 974919) (lf 974919)) (node (lf 134706416615636) (lf 801734196187250730) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850667656) (lf 113262784872526) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 100063611813942) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272273) (lf 882780298319200264) (lf 15101272273) (lf 15101272273)) (node (lf 3522833) (lf 1153049059767681072) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 927851482454802504) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642341) (lf 97860561813524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440973) (lf 140753326932028) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006706695) (lf 864780748853870616) (lf 1006706695) (lf 1006706695)) (node (lf 16040419495) (lf 954849990474891294) (lf 16040419495) (lf 16040419495)) (node (lf 5436465229) (lf 122606955495466) (lf 5436465229) (lf 5436465229)) (node (lf 62129722499121) (lf 8707800041680603316260) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225023082331226120) (lf 1008906378532012067) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11437512784544503480342) (lf 8264979109117012951084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1630359) (lf 1152999579059339272) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 8707718980185845383210) (lf 2056315) (lf 2056315))) (node (node (lf 1581215) (lf 7822131139562495524888) (lf 1581215) (lf 1581215)) (node (lf 106115691405495) (lf 7600959380553625829434) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 8707908112678497615880) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 140749434224690) (lf 3309861) (lf 3309861))) (node (node (lf 101716705222821) (lf 8855446045267516456984) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877768) (lf 8265096221399022469198) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 936856480001851412) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359067) (lf 8707908152260916215888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 878294296917508126) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 819747496258879528) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 1044951123838697520) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347177) (lf 8560081975002093977638) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579607) (lf 1080971125435793466) (lf 2080579607) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 94566053675052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 6494001586253917896712) (lf 14564368537) (lf 14564368537)) (node (lf 16779215084) (lf 855785096081817648) (lf 16779215084) (lf 16779215084))) (node (node (lf 3020234789) (lf 774702703892070424) (lf 3020234789) (lf 3020234789)) (node (lf 12953575609) (lf 8855446063959214129210) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 101164599705614) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 936856486981271620) (lf 3178801) (lf 3178801))) (node (node (lf 1400875) (lf 7084324430306089467934) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 122604673794056) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 6494019616045590200356) (lf 16846266603) (lf 16846266603)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 7600896314765679738910) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249052440094493458500) (lf 1004396186398179364) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175177957) (lf 801730897652367396) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171595) (lf 1080971123556745246) (lf 1171595) (lf 1171595)) (node (lf 3959873587) (lf 8855337967672552390696) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 116012436029500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 8781695105466144456742) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 1008916274136809507) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 7822284278442500816950) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 828760197098258440) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 8264979098121896673304) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 954868682172563520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 792726996127137812) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1071964470836232252) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 11879669927) (lf 8855337962174994251806) (lf 11879669927) (lf 11879669927)) (node (lf 131405666967695) (lf 950352991003951142) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 1062939679261163556) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671480971) (lf 107213658980392) (lf 10671480971) (lf 10671480971)) (node (lf 4093943829) (lf 7084369473998944649260) (lf 4093943829) (lf 4093943829)) (node (lf 1777875) (lf 140751649931332) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 855785095679164458) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 1080987068958376032) (lf 3959644171) (lf 3959644171)) (node (lf 4362575917) (lf 954863184614424630) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1071931485487333384) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 1153052358302613552) (lf 3473689) (lf 3473689))) (node (node (lf 57727649128457) (lf 927825091357147160) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 1008916275747618888) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 140749434142740) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408207) (lf 1153029269497610302) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 107212584878104) (lf 2617368583) (lf 2617368583)) (node (lf 12819161231) (lf 6715389554328785485864) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 1004417077522071594) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 8707908128071660404772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 107214598504502) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 864785691555921964) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 140746615324680) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 8707800044979138199594) (lf 2056435) (lf 2056435))) (node (node (lf 1843353) (lf 6346436649659320827928) (lf 1843353) (lf 1843353)) (node (lf 105015911309471) (lf 900822188109135930) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 936826793187508238) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 104465953177660) (lf 3227943) (lf 3227943))) (node (node (lf 128105521160357) (lf 6715371534432717832222) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 8855446078252865290324) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 140753058463764) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375457) (lf 1153051260938453072) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899151881) (lf 878301993499017246) (lf 4899151881) (lf 4899151881)) (node (lf 62126769446953) (lf 7084387486198430908456) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 1098994319367241776) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 855785095410728998) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080563207) (lf 900827140743299136) (lf 2080563207) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 8560036922513145774088) (lf 761931) (lf 761931)) (node (lf 210014909153342) (lf 1071957878195994672) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 125905692565637) (lf 8855211858086892765208) (lf 125905692565637) (lf 125905692565637)) (node (lf 17248559295) (lf 7600959383852160712768) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 1062927584633257998) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 1071971072872398928) (lf 3359031) (lf 3359031))) (node (node (lf 10994736881380117200906) (lf 7822194193255813709854) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560226109437932765320) (lf 140751649439752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 7010528450110397169700) (lf 16040943819) (lf 16040943819)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 11068532865974057410602) (lf 837756400163045406) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285802504260) (lf 122607895871524) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1080994218402152620) (lf 1153019372147982372) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 107212987891742) (lf 13624270987) (lf 13624270987)) (node (lf 133602945163411) (lf 1008898681950797864) (lf 133602945163411) (lf 133602945163411)) (node (lf 134154915848402) (lf 129757338239036) (lf 134154915848402) (lf 134154915848402)) (node (lf 66528306159701) (lf 828759099868315690) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1261056275853246472) (lf 123156241842252) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124557991190806554) (lf 7600959378354602573878) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 855785093397463048) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 8560226095687728234544) (lf 3326217) (lf 3326217))) (node (node (lf 127005875298439) (lf 864774696439644184) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276696404162) (lf 927851479636213832) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 1062942977795899412) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 1071971067906097212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 107215269134371) (lf 4630814725) (lf 4630814725)) (node (lf 12819243175) (lf 1008893184392658974) (lf 12819243175) (lf 12819243175)) (node (lf 8191291231262545068174) (lf 950373881725190182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 7674701308757696561188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 954857684640227372) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460931465252) (lf 8264961094718503436332) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1777815) (lf 140752455336016) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 882798990016872490) (lf 16577781943) (lf 16577781943))) (node (node (lf 1288063580369010702) (lf 6198817661073102192664) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362592315) (lf 7379562422871689527354) (lf 4362592315) (lf 4362592315)) (node (lf 106994141370981130044981282) (lf 7674701293364533772296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1071957878330212402) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335525) (lf 83570937397272) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 1080977167783411788) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 134152767569940) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375445) (lf 1153035866567475262) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 1008889885857701912) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731369638) (lf 774711499985092648) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843418185) (lf 1098994318964588586) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107217) (lf 9003074047650059616292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677893651) (lf 107214866579514) (lf 1677893651) (lf 1677893651)) (node (lf 101717107859607) (lf 8855301941074556616748) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 828752500516749320) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 1153049059365027882) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 756688305382555672) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1080966172667117626) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707601871202370748430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522857) (lf 129754720993340) (lf 3522857) (lf 3522857))) (node (node (lf 128104984289417) (lf 756691603917439006) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013061) (lf 950349690455752712) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110232232) (lf 6494001601647080685604) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490145) (lf 1153051262549065832) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187370119) (lf 878307491057238046) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686313) (lf 8264979106917989695528) (lf 11879686313) (lf 11879686313)) (node (lf 131956429430990) (lf 116010422599730) (lf 131956429430990) (lf 131956429430990)) (node (lf 132506789224625) (lf 882796790993616934) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893319) (lf 927848738507571264) (lf 10268893319) (lf 10268893319)) (node (lf 106115288604825) (lf 1008900882584829996) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007699) (lf 828755799051681800) (lf 1007699) (lf 1007699)) (node (lf 17248952545) (lf 882802288551755824) (lf 17248952545) (lf 17248952545))) (node (node (lf 1026913085091496068) (lf 7379517368183718068248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17248559281) (lf 900825486644019264) (lf 17248559281) (lf 17248559281)) (node (lf 15906676933) (lf 1153035863346249742) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 140753059119208) (lf 3522871) (lf 3522871))) (node (node (lf 129205167038635) (lf 6863008537417445982238) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 116008006680590) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9002776810074652622884) (lf 1941613) (lf 1941613)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 11611234469) (lf 7822284265248361283614) (lf 11611234469) (lf 11611234469)) (node (lf 12322920481182758551622) (lf 950373881590972452) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449960527) (lf 1044936279626416164) (lf 7449960527) (lf 7449960527))) (node (node (lf 11543855236) (lf 864783491727163427) (lf 11543855236) (lf 11543855236)) (node (lf 1089973376418857106) (lf 927833890268758056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 17181696060) (lf 974937) (lf 974937)) (node (lf 8121131093) (lf 8707655929791062081578) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 13087211596) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454634) (lf 927841584031563830) (lf 104466155454634) (lf 104466155454634)) (node (lf 1585320401323098192) (lf 1062950676256882696) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375377) (lf 1153035865627951152) (lf 3375377) (lf 3375377))) (node (node (lf 22542605918217) (lf 8855301930079440338968) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276495052932) (lf 109959216463944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 936845484885409812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457353) (lf 1071984262045827132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1351813) (lf 837753097467224088) (lf 1351813) (lf 1351813)) (node (lf 16040583345) (lf 8855364983772758523934) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 1004399485335765034) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 8560172045895129923620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435940873) (lf 837769597188259894) (lf 5435940873) (lf 5435940873)) (node (lf 11437260579116744491030) (lf 7379535393577343860780) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827015) (lf 140753462091886) (lf 1827015) (lf 1827015)) (node (lf 1693419988264583256) (lf 1071950177185005610) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819095703) (lf 7084261376612771282968) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 8265006138411358617658) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 8560226073697495678984) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 936846584397135922) (lf 3522847) (lf 3522847))) (node (node (lf 97318121824393) (lf 927825094175735832) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 116556286296140) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 129749620326420) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539285) (lf 1153051259730493502) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355835527) (lf 107212585238552) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176328683662) (lf 8855211866882985787432) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7583965261) (lf 116010288382000) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 765703200144965670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46730922074117) (lf 1008913531397734458) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802505322675) (lf 900814491527741484) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (node (lf 17248985325) (lf 828760199782613040) (lf 17248985325) (lf 17248985325))) (node (node (lf 1368227) (lf 756688308335345688) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 927843785873408058) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 1153014972625010702) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 936853188446388286) (lf 3309867) (lf 3309867))) (node (node (lf 8560081976655523119240) (lf 8855193846986918133790) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 950356287525617672) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491)) (lf 3195235))) (node (node (node (lf 110512261243017) (lf 107212987531294) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 7600923341861002149928) (lf 16174686377) (lf 16174686377)) (node (lf 1745107) (lf 122608298688574) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 1071947978161750054) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546503) (lf 1008911880586788928) (lf 10671546503) (lf 10671546503)) (node (lf 101717040758936) (lf 837769591349788726) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007643) (lf 1153014972222357512) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 1071953475719888944) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912192706764834) (lf 8264961083723387158552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 581699) (lf 1080969471202000960) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 101166075904020) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 140753461772398) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 7600878300367170224158) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 116009482878996) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 7010555471708161441828) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244399))))) (node (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 59926403964965) (lf 7084387480700872769566) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 129756532932628) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 9002803831672416895012) (lf 16175177963) (lf 16175177963))) (node (node (lf 900812294652502148) (lf 1008895937332641822) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607913) (lf 900812289551695912) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 17181696184) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8560226090190170095654) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 105564055994432) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 7379562420672666271798) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 8707718983484380266544) (lf 3293443) (lf 3293443))) (node (node (lf 11342766215) (lf 837753098675372056) (lf 11342766215) (lf 11342766215)) (node (lf 46734412161093) (lf 927847084408291392) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 140748494503956) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 936856480001851452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250925) (lf 7600959365160463040542) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967755) (lf 1062972118612672548) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 882795691481989156) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5301723143) (lf 107213658619944) (lf 5301723143) (lf 5301723143)) (node (lf 3422855189) (lf 1008898683561574440) (lf 3422855189) (lf 3422855189)) (node (lf 581655) (lf 1099000917376532542) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 8707664936990316838954) (lf 2023543) (lf 2023543))) (node (node (lf 2080595987) (lf 1008922877850550356) (lf 2080595987) (lf 2080595987)) (node (lf 4362575931) (lf 8265069186607118663734) (lf 4362575931) (lf 4362575931)) (node (lf 17248821465) (lf 936823494652952584) (lf 17248821465) (lf 17248821465)) (node (lf 3375385) (lf 8781713125362212110384) (lf 3375385) (lf 3375385))) (node (node (lf 26940786647049) (lf 8265042148516679974936) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 855781789896425492) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 140753461166140) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543577607) (lf 878307490654584856) (lf 1543577607) (lf 1543577607)) (node (lf 12819193999) (lf 8855446048566051340318) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412361) (lf 950363986388828202) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 8781587017975575740452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 149538950479886) (lf 1008906383028650038) (lf 149538950479886) (lf 149538950479886)) (node (lf 105015777091763) (lf 8855274919476792344620) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 101164196724744) (lf 2023575) (lf 2023575)) (node (lf 1007731) (lf 1153025969620500522) (lf 1007731) (lf 1007731))) (node (node (lf 1843359) (lf 8264852997332330070040) (lf 1843359) (lf 1843359)) (node (lf 12953575611) (lf 7822320309438543102010) (lf 12953575611) (lf 12953575611)) (node (lf 1892515) (lf 8781695088973470040072) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 8707718984583891894322) (lf 3326245) (lf 3326245))) (node (node (lf 97318121808009) (lf 1008889887468552216) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 8855446074954330406990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 1062963868517138452) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391835) (lf 8781695128555888640080) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1677795335) (lf 774708756708950046) (lf 1677795335) (lf 1677795335)) (node (lf 62126769446957) (lf 7600878305864728363048) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 1044957720908464176) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 8707655927592038826022) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910023) (lf 102265521111098) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 7822347323339725979692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 828753600028393480) (lf 15101272265) (lf 15101272265)) (node (lf 17181868268) (lf 936849889374634032) (lf 17181868268) (lf 17181868268))) (node (node (lf 88255274378863047984037892) (lf 7600833261072361553944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 1008908579166224442) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 936849887092932622) (lf 7852564517) (lf 7852564517)) (node (lf 3326257) (lf 140750643200068) (lf 3326257) (lf 3326257))) (node (node (lf 10994520700901422022666) (lf 7379472335485979164702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906121) (lf 855758701561626632) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 6567806592340562624548) (lf 15906726091) (lf 15906726091)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 7822257243650597011486) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124497688531386436) (lf 950356289404665892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057823917) (lf 7010564478907416199204) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1400971) (lf 86869471944734) (lf 1400971) (lf 1400971)) (node (lf 92487031319406406267060242) (lf 900812292504485928) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134704738771141) (lf 122609505796156) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 1153049059096592422) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056275853262868) (lf 1008916280780783688) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576115739) (lf 8265006136212335362102) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321741) (lf 801715504489578504) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 8560172052492199690288) (lf 3178761) (lf 3178761))) (node (node (lf 12282290311) (lf 8855274908481676066840) (lf 12282290311) (lf 12282290311)) (node (lf 125908377215173) (lf 8855446067257749012544) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 101166478606356) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 140750642249788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 12819243179) (lf 900806794946347038) (lf 12819243179) (lf 12819243179)) (node (lf 113813078204559) (lf 1004399485067329574) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1071946878650122276) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 864785697394393132) (lf 13892706443) (lf 13892706443)) (node (lf 7852236837) (lf 7379517379178834346028) (lf 7852236837) (lf 7852236837)) (node (lf 1827033) (lf 140752455237700) (lf 1827033) (lf 1827033)) (node (lf 974963) (lf 1062950678538584106) (lf 974963) (lf 974963))) (node (node (lf 1302559) (lf 123156242038880) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1098953083654209544) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 101167015624754) (lf 3490073) (lf 3490073))) (node (node (lf 10920940892388331929608) (lf 954846689524023320) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15503777927) (lf 1080973869785677896) (lf 15503777927) (lf 15503777927)) (node (lf 62129453998121) (lf 12348522516) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440975) (lf 8560226103384309628990) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 927848735823216664) (lf 4765048839) (lf 4765048839)) (node (lf 16040386703) (lf 6862963506918730334248) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 1044951123436044330) (lf 6510223439) (lf 6510223439)) (node (lf 13577312604388730732592) (lf 8781695104366632828964) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 7600923344060025405484) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 6125057697579801018376) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 8781587021274110623786) (lf 2056427) (lf 2056427))) (node (node (lf 1843393) (lf 6862945483724127797272) (lf 1843393) (lf 1843393)) (node (lf 12819325087) (lf 927843783054819386) (lf 12819325087) (lf 12819325087)) (node (lf 1990851) (lf 6272631653468280750094) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 107764488110140) (lf 3309863) (lf 3309863))) (node (node (lf 128104447385737) (lf 6862945487022662680606) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 1008922872817385556) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461608) (lf 140753326931988) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408225) (lf 1153052360450097232) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899282953) (lf 837759151492251678) (lf 4899282953) (lf 4899282953)) (node (lf 7583703081) (lf 7379535391378320605224) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898670280) (lf 1099000916437008432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 936849888703545382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691241495) (lf 105564055633984) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719529) (lf 8855392013067104190508) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 8781397851398063046664) (lf 1007709) (lf 1007709)) (node (lf 210014909087806) (lf 1098979475960266800) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 774711505958748292) (lf 774702706844860440) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953526449) (lf 7822320312737077985344) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 140747018305550) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 1098992670636671056) (lf 3408183) (lf 3408183))) (node (node (lf 12550774955) (lf 8264916051025648255006) (lf 12550774955) (lf 12550774955)) (node (lf 8560262138234951729288) (lf 140752454746120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 7674611236765148987428) (lf 16040943787) (lf 16040943787)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057410596) (lf 7379562407478526738462) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695823) (lf 116009483075620) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 101166076100644) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 1080956277062467624) (lf 133603213598867) (lf 133603213598867)) (node (lf 134154714497220) (lf 134154579509308) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121131123) (lf 792726996932493354) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893321) (lf 123158389325900) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 882806691161735176) (lf 1826975) (lf 1826975)) (node (lf 3211535) (lf 8707800048277673082928) (lf 3211535) (lf 3211535))) (node (node (lf 8486322021408760414342) (lf 7600923333064909127704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 954873085387358340) (lf 954873077803089992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 140748897206292) (lf 16040911015) (lf 16040911015)) (node (lf 3375433) (lf 1098992666072973372) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122437) (lf 878288798956634136) (lf 1122437) (lf 1122437)) (node (lf 11879637135) (lf 1080950779504328734) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297806) (lf 1044957720237375526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 8707718976887310499876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892837519) (lf 94566053412899) (lf 13892837519) (lf 13892837519)) (node (lf 1387172460260261908) (lf 8855256905078282829868) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1728711) (lf 140753059438696) (lf 1728711) (lf 1728711)) (node (lf 135805928259766) (lf 936842186350624810) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1288063580368977934) (lf 6346391613663047041048) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35738356211743) (lf 864793388137316410) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 8707718961494147710984) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1098979476094484530) (lf 3440927) (lf 3440927))) (node (node (lf 92919941079177) (lf 7822347312344609701912) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 113257751363660) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 17181376532) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391829) (lf 8707908142365311565886) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 1071953479747289230) (lf 7600833269868454576168) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436448841) (lf 140751649718314) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 1153051257985663012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074131) (lf 927848738104918074) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802102669479) (lf 864785694508711980) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 738665109706276872) (lf 8120967257) (lf 8120967257)) (node (lf 17249034485) (lf 8781713122063677227050) (lf 17249034485) (lf 17249034485))) (node (node (lf 352291) (lf 7600815246673852039192) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 102262635069498) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 1153011674090078222) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 130854232637500) (lf 3162411) (lf 3162411))) (node (node (lf 128105521160329) (lf 7600815249972386922526) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 1004392885984198664) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992018976014504) (lf 828753601907441700) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3514795) (lf 1153052362060709992) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111943) (lf 900809546275553310) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953460909) (lf 837761897721184296) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670280) (lf 14161477692) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419117745) (lf 936839987327369254) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282175639) (lf 954868685058244672) (lf 12282175639) (lf 12282175639)) (node (lf 864792845495894168) (lf 1080958476622889004) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679963) (lf 765686707470549000) (lf 679963) (lf 679963)) (node (lf 17248952513) (lf 936845484885508144) (lf 17248952513) (lf 17248952513))) (node (node (lf 1026915284114751620) (lf 819738700165857304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231119024) (lf 927847081589702720) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 1153051256509267982) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 1071986466035187820) (lf 3359035) (lf 3359035))) (node (node (lf 12550758539) (lf 7084369466302363254814) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 122605076447246) (lf 5302231115) (lf 5302231115)) (node (lf 62129722712141) (lf 1153014974101405732) (lf 62129722712141) (lf 62129722712141)) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 8265006123018195828766) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322785372643846045710) (lf 1004417077119418404) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449927759) (lf 1062950678135930916) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 864783491928686632) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8265096200508301541416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 950373883335802942) (lf 729111) (lf 729111)) (node (lf 7852564565) (lf 9002803834970951778346) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877001) (lf 954876383787122766) (lf 14563877001) (lf 14563877001)) (node (lf 137451705688242) (lf 954863182198439990) (lf 137451705688242) (lf 137451705688242)) (node (lf 193520556802136) (lf 1071957875511640072) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408145) (lf 8707908134668730171440) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 864774699392434200) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7822347338732888768584) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1062946276330831892) (lf 1908841) (lf 1908841)) (node (lf 3539273) (lf 140753058463804) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1613957) (lf 837759151089598488) (lf 1613957) (lf 1613957)) (node (lf 16040468623) (lf 927828392710619166) (lf 16040468623) (lf 16040468623)) (node (lf 44535523156041) (lf 950357389318963242) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 8707745998485074772004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219407) (lf 864791194952532022) (lf 5436219407) (lf 5436219407)) (node (lf 11437512784544503578662) (lf 837764093791649836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023647) (lf 6493893499862860808200) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466164312) (lf 1098971775351881770) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819095695) (lf 7379409281792660979736) (lf 12819095695) (lf 12819095695)) (node (lf 4228341815) (lf 8855301948771138011194) (lf 4228341815) (lf 4228341815)) (node (lf 1876131) (lf 8707800026287440527368) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1044932977064640562) (lf 3178789) (lf 3178789))) (node (node (lf 101716168335497) (lf 8265096191712208519192) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 1080987063388209228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 134148203708436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408215) (lf 8707800059272789360708) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 756691601501478942) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 774711502937882664) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 122607358148656) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 1153014974235623462) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704458261) (lf 1080966172666970147) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 954857684640301100) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 8707601867903835865096) (lf 8120901657) (lf 8120901657)) (node (lf 140754267570412) (lf 801737494722134064) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1400995) (lf 6715389545532692463640) (lf 1400995) (lf 1400995)) (node (lf 175926223028272) (lf 8265096210403906191418) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 828759097989267470) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 1062953978012991550) (lf 3326251) (lf 3326251))) (node (node (lf 8560118005452542083208) (lf 756691606870229022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 1004399483054063624) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 8707610890496253411364) (lf 7181262891) (lf 7181262891)) (lf 3309923))) (node (node (node (lf 756688309476966532) (lf 927848736225869854) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16174817457) (lf 7822284270745919422504) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 122609506648144) (lf 1728707) (lf 1728707)) (node (lf 9445818464107209818288) (lf 140748628918310) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282224791) (lf 1008911876090257472) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495894168) (lf 7822257256844736544822) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12765696388744587329562) (lf 828759097586614280) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3187075) (lf 1098975073886765104) (lf 3187075) (lf 3187075))) (node (node (lf 10847144904496058220550) (lf 8855256894083166552088) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1614019) (lf 105561169952832) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 90163980304404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 936853181466918972) (lf 3408193) (lf 3408193))) (node (node (lf 26941055131685) (lf 7822239229252087496734) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 116009885581332) (lf 13893197963) (lf 13893197963)) (node (lf 110016382146554406048989228) (lf 7231916400593078714404) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p37504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc39ec7890e79445e1a78a4ea22b0abc70a51138e6e4446160877190321dc2887c10f221b1f44885c8190e55439e1ad86cb0256439c3be5007a00e435a7d5cfab0265442636886e0a20f0b041a7828b063d44163be878510521f5c39987d50266440e278851ea2030a94414876d0581433e19c90cf21b53a067408826a1d743ac39950ff89b204ac87ed0f502651ede39d87b706b943ee23e8494a1f311f424850f78fae1f5287ad00d021d43ce07290c8810f0ab46d04085810a002c04350f1893e147a877c47b21db037c24650eb90521f32874c51f0f9a439e4148733104e42fa861c4d308f6430a3bac7890ee943967f590e386b643863ea87b78fae1e12394c47b09a6039406f810f0e4e1ca441488250e661edc09984f10919437e3e690dd9052209a86dc6b106721bb286cc7cd1fd5435e35883430dd943560fc8554a1a7136428f50d18dda433e41388290efa0d6a866c3a507e1432e26990c588f6143486250c9866604ac09950c581be4312863c3c70f331edc41287988f7320643dc50c5891a16f47f550c3891a043c860c7b7104a1ca285fd021026542f63eb873aa1771af485cc7d50fae20727d5c35b1d871ccc740c8290ef9059e01a81669ae3138c2494d3589be044a451c55f0c66054c69a88a3005a059c3a088230fca16dc2c385831d023ecc1278d70914734d42cf88a307da417c71a81ff1d86057c85c48a391463eac1bf905f1c6a08347d8803f0aea0e62451c3bb114642e685c8ec3217638d41058f7ea177097c2cf803d02e615dc33e824b1ae302ec6b850b983fe080c71a8fb10aee00f40b950b78b361664264406182ba166c03050b5903a42ce3eb872ea16315b42e750af8ade40c42e950ad8ad61852855c5e9011e08840fd50a98bba4292853c0590991429604581eaa1470b7c26450a182c21a2c14d509f82c21a3c14d47918f961e4284ec7490e7d426e0b0853b053542661d383f0a12f16342aa5095843207ea846c6352119344631a8d10a1270ea4013509186f6121c1c5508f82c2005c14d4fdd8bba3f72846c5d90bf941260bb9048a117138c26450898ad6173a030c061032d1f9e40887e6a10f20a440950818eb61c1482846fd8dfa00226a0c8110fe51da641087688e63044c386c70d0e6134462ec85831a2105d60ad81749a2317f429a87ef10421f6a0bac57102e933ae0ad817499970174264439d86fe0e723a6c061099105f62bd817182b605c20bbcccb19d605f4181815b210215ec0bb800f20c61d32665cceb02fa056c10e8cf9210e344468c8d2706060c1c69a82c705321a2c6658d40a10f087467c8ceb02fa0c2c69347f78c0a1c2e38587f68e9320843a44ceb82aa33ac84381b51a3105be0ad81fd02dd05f60be9087a0fe42068408d40a10b056c020857d02e9420e0ad816f807a05ba840cd2719970ac4665507f82b615ec01e8174a0fb162c2e746ff8e921bfc3f785fc82fb05f43a6cd1119960a8c69347058e0a1d323f0c5350e161f820bec17d199541662ed81e8a0af179482ac5e70a15400613987598e9220843b241958aaa009c0ca8555004e1ad4380c10105d505f60be8cf9043a415c839417d82fa0ae438090550eaf056c2bd868b02ee003c14d4701a0b234140fe8d19039a34f43808d3f0bb6156432181e90eae1bfc3f790008e03349c1588d410dba350a0bec19920fa07f468c81b5039a33ac69e858702fa1d2c380875903d2176c1148d3ea0fb34640cc90591a0a056c0da81cd19d634f42c3817d0e961c043ac803d02ee15dc69f85db040607a283dc74b20f3208c3ac50778af641ce0ad9072a0eb056c0bb5073807a05da838c37f008215f41cc506f82aa05f2836c15b0ae205c2835c8210ead4166111815b20b141a625a82eaa0cf138c24a506590221e3a831c68b053941860ad816ea0bf056c020857d02e541763f9874390221d0a82dc5f1012e07ea82ccccb1a3207140b890578af641566a082b11a4d414e3ab88210fdd41460ab804d02fd413e38e904d90521cca825c68b0d49412666d8d27055a332a823d04720922e6c2228ba2a09311742288b94a08f118c22b844b1769411615782b31991410e024858702fd41060f081d90ae2173281fc5550c4e185281ec6ab0d8240ee1af881710321e022ebc5d713a628bc2d68a2ca07320243ce45d78bae277c2d589dc8baf16bc2d88a4a8bab175c29b85d4a06f144c23e84e1099140d60d1819b19b940ce28a9018a0630f6c1e584c8a05f40bc32386451ee540be77486411dd540b6814863087e71b54369855487db0fcc25883eca057056c2be8176a05317b42f5850aa04f13ac09245bd8f9e16ee41287b68a5b16f429685baa04b0fdc206502387fe10ea810c4a90dd9407e368901d83de0c8280dc51308ce40661d28438a02f0e9428984670869405636886e4a027137c0729011826e403e089900d8e6620a4393500b82561b2c09a90098dda401e39d90058fae20c2801c6b50aa940062ed85fc9fff160c2ee86209ffb03e40a04ffb82d617240ed4ff98ada17327fbc32706b53fd630586130aa93fce14682c08223037c0884ff180fa0fba7f7c4df0d793fb631d86371f353fae266850d0a3d3fa6287845b0a413f9e07781329fcb11947f1c4d90a453f86287845b0a37136428d4fdf8122142a7eec157060e07a27edc15302cd) (ReplayFast.packedGroup 6 0x2b5c2d884d90d561b0440b88190fa2118429151b589c646be8d78ad0a367258c5698ad7235e2b4426c8494a35f2b5c355917715a546262a185ce94a311f43518a50892b1aac23e84950d262b348a1d1430d79461606f91889a831aac8bb40718b6201c23eac515074a13223d4c2b31c2d1e761e984c88f1f09bc326472d9a821e3a395c7d70f5112463cc83be8787434c3ea87d10fae206440e872b230901c623e807109be46bc25484a502261cb439788090fae1e7440e83c30d860e143498490a30b137c03885b1230946c61f683eb0ada163c2e751af88fa137c2d891ad0d82129c40d88090f3a0f0c1c28492a35b137c03885b12357044c8d4d0b50d81469e0728132a34b442c0894e819d020d7a843c5b10d811eae84387aaa3471df41ae51a18d9e1b342aa519f8d561b023cdc8190f35467617b8f5aa33318348cc519b8c2e09528c2d185022546663038554a03318ac80c516b8d9645aa8abd1570d81209e41488270dd9465e85c86c0a32b1b2c19f86b10dd9464e1a090e9a1d2464624f849d2011463e26b86cb068243a28c6c6ad0d81406628b80b72031122e23d848aa31712441c78614a3131a74861518780de342a8c2c4a90d8120163278817103220124a6c387077d1cce19d86ab01ca137c4a687328e0f00243e58706a3070394087518180d6044a8bfc3431fcd33be81c872c94bf1b0430d8a5f10351c963c4872499c3351c670819f19dd045641487aa8217045424f810aa2fb1bd48a2517ba1ba20028b8ca4d0ef9457e0879147a2161e02864c5b109b601bc1d0844b07893b0e3ec8e358f0e0d8252fc64d100f20244034a5d8b5a1b02529c19d19fd29461c78490949f29343e6476d8eda20a44e5c77d06bd2536414877d10261c9c1af86c1035a044a451c4692065225e19980e506b63b0c86442ff912e053c17f473b89be45c217fca5f0d56225c52882ff149e1b2c19a86ed10621f5c39d8147029a272c879894c85ff297c52886ab112e0bfc0a3814d1396253419d84df01ca1ccc414877d10261c9c1af86c11a6a09c42cf806500da030452e8a53069611b41f688a320be38d252cd15f0d79225e44b8a5f0d5605140a589cb129a039452c8a4f20cf1b2c52dc3410256402252cca5f0d56225c0a5894d14b645dc52c906714ba1bdc8a3506788fa296c52f84d71fca1f543eb881d0d821af42d5869320ce294a8a3ca5f0d56451c52d51798a2e03fc0a051758d2644228b7c6f704fe0dda63ec09f0185295e127830105d522663508554912f297c52886ab112e293c365833522dd225e52f86ab22ea296c52884d705fe225c44c8c7d0676272c28b814301fe050405b8a57089e148c3ea87d7103a1af434986d122121b9418f83210df6183430382930486155418086b505d531f652f86ab09ae0bfc44c86d1064245dc52c847d22f225341808f4d18fa142c2f8809722f6272c0728733105245364098727229945ee07f8141016e100a8bcc47d064207dc2728493007e02728bbc4d71fd61a7485d5175865e297c52886ab22ea293c365916fa2de1bb28bac34b05fd1cce3998827026645ce27e86eca28f297c26b9146a2e3043c173d0b50d790b9617284c705cd448e89186b8a0134024099516f904e20a48b6c77d1fed45ae355833521a145a609991679d860d7a8b2c6ab066a1b2c13886ed22c73a041ae51618d561b2c376515f8b7620528aec69d0d79456e23e90668edf0b04189876f0ef320943bc500588f60e1c2444ee5806e0272526c8290ed90bfe5268a5f05fe052c4a68145139603bc0a78a5b09ae1ab41a191590d82456c1b986f706da0dd452e8ee51fca18f43ea90050de1456e52f8a4d0d5a0bfc0a5894d029e296c0a289cb09ae03bc1a191591fde1a4c88486e1149e1b140959006a2b3204c40b881d105220643eb87330fa21cbc09b8523017a044a8a8c10f22a21c9a8abc6ed222f43744094a558ae6185217fca51222e053417f91570a521bd452e828904e23b9c22e8a54a2af29345289117028e272c19b8a5f029a0bfc7b1894d0d5a0d4c88486931fde45644095117949a296c88b89cb14a20cdc52d915722b320a439988271fce13f486d515794be135c3e6851f0a1e295288bca4d14a20ce488b51538faa1f443eb8819103a1cac8a6cfef0562043a88bca4d229a25348a988290eda03a452f86ad05820a2c88b5155a1c20d7a88bca4d14a245344a691531052209c52f86ad222e436c36286cb063e293a8a9c0e914be1ab440987270f9a3fbc69a8feb0d2601b452c90fb09c6294a8a6ca51149a050c4e58337229a45464148733104e3f9c8a7c4fd21ad453652f84d7149a1ab440987cd0d7a3fac3498a59229711f42728494a2931a4c35e5147a2121a4c35e8a552287205c287881922854516289846d09ce14aa8a1c7d10a3d1e1e3c48786a28320bc3d8c8090f61445e19791170dd944fe046809ca27b186c20e513b80da044a89cc6ad1fe544de35686cb067e1bb489ad0df0a3d44ce26d91318b561b02896c6d1225944be240850aa25b0d2c18f832105264352895c5910ba144a6230806d2091449e7ef8026a22f1b2c88b51258d9a1b82891c4a507894486036810c8dbf181c36786dea00f401c7f3511f89aa118428e511d9052209c86d50f18efa1e1441487d70e661f548788132a237434c07291198fb2)) (q (ReplayFast.packedGroup 6 0x107c252920a95ab20a40a38acd0a22258c56b84df0e5e20a4294851315aa10f44f280e519762b3c2338acb00da0e1c2d5869d243d32ee566851108f62b541fb80a924762aec3689109246a1b8c2b986150c36178c65d523b825604c439a86cb0f7d48d63689228a3e704ac8f9522380a20202815c6ab2055471605491c4955b1ec439c48298e5e258c4148acb08ee01b45568ad69053258c569872f087a488c41452298dc61b8428585730bce1852414c6fb12c62b4c26c872f087a2b5c35585230fa21f044148ad114a21af434986e10dce1b3c30a4aad95a61cbc21e896309b2148c3e8910b0f9a43740a880b71559488e2718ad715a247b626c91eca41f16ec34e8488955b48149078aaca427043c81ac4a90d7940ae30d86ea8e5f484c39786f524622b44566851122fa2b2c1c3896300da2b5c26f814713ca039481a902aa35313ec20648b1a182042a457c4f90dd51cbe56a921312c62b5c26f86ab0e5e2b2c03685ab2352473a397d21315ae2b3422e92290d56149c4b1814713ca039426f85130e5e22bc4589223246a2b4491d8065239e42cc40e920aa47f07dc190523ba476294423e83f10b86468491ecfdf013948ee03d839107d548d691a8ad6a4731c9c91bd04d21ba453e8a7917ea453258c29584e7159601b491452358d56258c07292338d3a037c39d523189c214aa311c3fd0c4610ca917c5d90ab216dc2ff922d8fb61f92915c59f0cf948a65668acb0a56350c2708ad1070e489e9008fc0a44b1aac3755223873e0e94567844507ee02a420f87af0f6612ac39e84f70261435e86b91172365488690290b52319487e1e387998f32122290ec7370f5e471290dd205216a46ca088c4d30221486690a9048a42f129c089521395a6484c565846102a2258c26c8ad70a462b2c230896300da13643e687d10fb243748858725240a2ab463e920ea42b00dc04e80150101484e4b1905995a6136456b921320b22b42909cad324232b34287896309b2116c28e87cf0b762b5c06f903ea41f03fc0a09179065e458455d520d8d561bb2905c6bd24131a4c87d4431a05210c42015207874a10d28f6c0df23d948160748112a4070e8420f520180760e5a8ffc5ab2245205e08088168b7b16f424451fd870e122c20587a70f7547b628691eca3f7122c2dd87cf0a391246288849089ff13fc40e4491870e124424551f981f2009a8fbc49321f647d62bc8398a3e71b2c19e9008a3e30fdc20f51ef8abe3f6a414c8290a1a258c26c91ed8a3a1f3c2dd903ea3d714742de848ca3d303e406951e78e0e1f128f2c56f07310436860810ca3c7061412d470183161c028c5c693236542363e0908d23160e148f0c693092d477e0c281e0a26f044c8859136a3bb42e4291518f8d7e12941df518b8b561b0a89bc7d10a45429682690958f9a148a846c79b0f8216ac1df84a50d8141662718494a0870fdc20e503f8d3a123281ac82915a140ae08690c10915402e0c282e49053037c4b14825874a0fa2411c03b09252086080881980ae132240bc0fb004d204623e918a901f178c81f48098256463a3ffc4d7226d1fe601e902a8fe30d0480547a985621ea20b3c56902cd1fb62ac908c8fd7057c84a47df82aa42923eec1a120691f5e0d290428f13055c82c417b82aa05ea147c159051d05fe0aa817e830705540c141eb82ae07aa0f3c15703cd07a60ab81e883db055c0f6438986f60e221c5c37b07150e361bd838c891b11ec246448988f612223aac7890ea913fe3eb84fe8f2b1f5c3ca47238fae1c8a381c8110e051f0e41187c28f1b208c3c6474190461d023edc8230fe11e9e40487a68e432024390475390121d4a255c81909551f0640c88168d0b209434245e1904a17823dfc8250f7d1e8e41287a28ed720943b54761904a1d823bdc8290f811dde414877687471dec1d147cb8ef61ffa3e4c77b0fd51e4e3bd87928e371f2c38d47138f961c4a29ac8210a691bf641086fc8f8f20843fc4685901e1a122f0c7ed0bc114d63ed85348f8b1f7c29a47c38fba14d227fc7c909fd1f063e284fe8f7f1f1c27f44ab8f8212aa3cac7c309551c263df84aa87471e541d140098e120022381c7030011476e3559066a3b3161c0c0c1550301475e00e829ca3ab1a2c06882cb053546ce3568feea03311a480c4d7188fa35c2854c1572151418e2bd904aa04705848314cdb8a2a408a1cac37f07290e6e1bf839a8d23120434840d38906034a0b9c15b02e5065e0ae81968a57144c295449788fa125a249c47d0925100e1c18402872f0dfc1cb439986fe0e6221ac51508690ec61c083b083f7057c0fd44378a2a10da219c515086510e628a84388877145421d417782ee336a14ec16105390a7e0b0829e8537058414d429982c20a628bcc34d22f142ae0af90aaa0b7057c82d4ffd8a2e3ff2397d1b312c60bfc56b872f22fa2b2c0a389e501ca1aac8d6519f8d560b9a397cad705fe2b542d6896300d6137c8cf881d0fae1cbc8e7c147239e044a8e9c03b00fd474607f83510283145c0a051cf81ca27928e6c0e52397037c08751c9874e13228e3c3870781471609891c389f6107a8e0c3f7081546fe07491bd89b2044c886851aa37713647f587318e621f6287fc0e521fd43b623d850d21d946e688b86bca36f06442ce51b5806e01fa8d9cad3236646d44b182ff1596) (q (ReplayFast.packedGroup 6 0x3a489c52f981d2043a97bd14f05814bd6368831ea5e71a742889210a5e30e1c24552ef8d7a4bb685c851ca5d7022c0f352e989e213bc8044f4b85423d2a973c34720394b960f78322a5c707d42aa47758eea20ca970c33f22714b7e88b9194a223465419f80e9051a1ac4888882ca5bb0e9423483f0a5b7119429052d9866e03bc882835aa5334a6428f52d7872235c296ac439096214aa95ed2bd07d14b4e2e086f30c2e19ea966c8270f994afe035810aa51b0bbc94651fd899e47f295dc27b23bd4aa63c98008a54701ac064529f8126009a949c077004d4a461a28376a50f15ac3735233816e10ea8acc5350f15296e24a814f14b543ae337852a95df11ac315868094b7296c24a814522b22bbc579896b13de2bd437b80e50d564a449544aef828a2bbc4b4896d126e25bc28686f710124a444b04aef828a43ac4f68aef15e2039437b929123b62b0a875c145250e1bdc94890eb1a824a4a875d0eb01ca48cc94f52918da20d148ddd1bb22114a1e4f892bb15ed403e8079058a3e70d248b75159828a4a1c8ac8af312d62bb44f78ab501ca0d0c57a91f3158a4afc82c51f3828a27bc37b92a2a2b305148ac8969126e4b2c4af5159828a4a444f68ab315de039435883430dee2bc48ac91f30d7a45d45615291828a143496692d125264a443ff89e2a5a30394953d2a71fd54b360a292cd25264a444f886f71fd644243e886930f8246ca966c6d1259a1bdc88492cf868e0c7c34592c0a59b2adc965cfeb259348dc3e652c78582293439352c580aa46d2961c347063d4b0614d801d001e027295fc7370ee244e295ec03b07394aee0729232a5730bbc1438376a56f1f2400452b58fb21c9406452b384fe0d1c1bb52b18a1a1472875d0eb1fd5296e24a814f14b54abe35586b8a55b0e1c7c3522180da16ac91052ab830a1c041728291004d4aa68338ac4835f16b4137806b035d4a9e3e8910b23954a8e951910894b7125452d896b15da05144f780e515ea48ce3559232a5471a4c07280df021e430c39384f1209a45fa8a7c7730ee242f4862c82d229d296e24a8a5b250e431495152a582560d0436590e8a54725a4876cd4112dd43168628fe50fa21f048768af125431aac35e50ed9fca1f3c2dd90eca53f4a4c82c8ac8a53b09ec93ac18503b547360f0807700f6009a862c495218a05143498fe50f9a1f4482687c1221647344f68af10d5641640728ac322120dd408986c100ca01ac2cf91df05fd473624a8fe50fa2442c34e91cd252543be2e185c90aa943160a28fe50f9a1f3c82690dd0b7649d428690c521dd49d6559914f13d943167f290c50d3a2ae2862c7cd0d3a4374826914f2525296e943836506e643144b5814513de03948c98a5b0d2649d455a82ef05fe4a5457a5275a326296c8f98ac50da246ee18f86e30d1615cc3524a5ba2121b8456286c514b5464e3558af4a18b464c34990c512d205147f289ed0f9a1f44072904d21ba442c089914f00d62acc17782fea18b3fac3e687d1209a43743e090c5028a24dc8a7895f05de0bfc93a896ea3270dcc8c98969028a44247f289ed15861f348269058a3270dcc28691bb028a442449b86e112c21b148c951bb86e61b9c2fa929d05de0bfc7f587d3100e1194137806b0c9e46ec2d680e525254a762328feb0fa2442c06f91ed021e03a455c529b8ae6178c2aa5299a17246ca94bc06b23791f163e2879107114a560359275103a42cc0895249815249242105293828a27ca948c14513c14a3e0fc8320a51b09ec1bb505982564162945c34906ed4a260d38ef0a50f4a1c4b484d915d94a1e26984cd12d54a1603591bea5071e4c3a352818aea0e6293fc3b1099149f607791f28e5f02a49014495892a05343975253a4a604c28d7c81d15af43dc28f4ad389ca47da24acad3235e2b5c26b872f09ca125293dc7c10d7949e626183f0a4ef0e9421952758b5a1b0a939c4f90821463e3e0879b231d49c687b8520a4df0fdc3bd526d807e0e5a935c579073549a60548134a4cf0e8482151fb8a1a1334229838723f549960a09263815a02c4013512380de16c489151938256464a930c18700c5497e1498690a4bb12c42628124a4b715f41ce52598d5a45da92bc0a9018549563d887d2a4a7129c20f5251867a04ac7f3524f84de032a926c61b2497108c21084a7249313ec0985247874a11d2922c5e30c29490e02a81daa48300fc91e523b8a121b92863c3870a22431c245521d81521fc2908ca590919469630b86eaa0b30d048d34acf807e0e62566c0e90d621e5441886ea959710744f2d1410dd5258e885921c821b043424648298b3e1e6c1e2472f92c6416456584dd00da20a4397843d159a2b4c2358147159e27941d080a901ca2b468d2921c959b258c82c8acb09ba1cbc21e852315ae1aac5668ad112c6416456584dd00da1cbc21e87d10f821e6c885920b0d792b364b190591596137403688290e5e10f49088ad308d6051c5668acf13ca0e1c1d080a901ca0f043cd921ca42f0e14249520b89ba1a4c24b8385239f485c1e0505990521cbc4b1846d20b12b560c686b50b392aee01d8080905320a40a38ad515a211f44b18ad709be2b3439788290a4a14a4289843d13ca039491a8abb025632ec5678467159601b48e78727209a0d040994cbb81ca137c1fb80a902621cdc39c87c10f62) (ReplayFast.packedGroup 6 0x6ac63354018b22065a9ffc05500a2095a9fec34115f14fee3ad8589009a1c140c14c3198b630c40cd8c14a7f316449fbc055032d4fd62ed81eaa35703948d553f3835a2f5a829d053215130be9f98c2f17be067460853f3a7e6066c0d08bd6a7e72f640d38c08a7e317642ff53ef88323ffa9f6d3ed27de30240d48c36a7df068c0cd8c22a7db3044633819f185d49f6358927ca7d70cec19c833513e94fa6281851725ca0d4a9f3c01b0aa94f9628692a4a79f145c9e78517066a0d044e853e386860cfc50353e180924f229efc08b03d506060248180a7bb0ef42db53db8a2a145c0468c80a7b317740f553d78c7a4f562c185b6a7a70c5c1a94709809a4f22342c6850e114f4619f834113994f3e536833b139d4f36026817ea797162c28a85e30ca218c29e4c58902fd4f1e04680b8a78b01342c3817ea787148429184ed0936107a958c4cd25614f060bf93bf8b6e4ef63e487509903014405c42bf9902316c0d48c14857b0afc25482bca77706a40d58cfea77300b47ed53b78dee4e729dac3d920e1368e9da8da3055a382a9dac2a3054235f29d9c0a9089e429409a53b18742111c20f53af816e45e25d1cba31736111c5da53ad81a20b6c14d53a988b24ea29d5c44308922e629d4c44d08be2e525d1c44108a62e8a9d3c627075610ca92bc44524ad4e9626a84470a394e8e26a85229a23156468851198936129c88c851c883b113430d93a10dd61274252851d24aa10729d0c82f10621ec487b841d093614729cfc03b0ade0f7c1cc4f699ed63b9c3218f68a73b17a42bb821f0c294e6e10f9382a7331aac9ab53979c3a346c0ce8e70a72b004400f809c9bab07f404e4ce58aea15e43734ccf99ca06a40d181ad199d33966ea81ab033e33926eacdd519a54e4e26b845925dd4e4632890889d3324c42d5890e9bfb3a646fe82051de53b1e1858ec6a3d713348f5538f850e0bd41bb538d8e4a1f629c5c2f505f937d66fa8e550406381a976d2ed0d8137560d28dd4a713135c2d691970a3d4e1e0e39060a70b2d9c1468b30a70715dc0b853818b1a1ada9bfc3e903ae0faa9bec4d70a3d4dee210937989da14729bbc5cb25b94dd6287851ca6e71364230806d0a4644349025371a6de11c2954d2a907154dbe341842d0cf54db60ae815b03b94ba60208492a59303bc35684d706864ba4904d2c90a3d47763e09208a263135c22f91dd22610b0e0aa815905854dae98387cea6d3138c96e53678b8218a43404cef89be16ac036811319de0f1a9b2c4df021d488626f9220a41348248d9536389f210729b0cff50dc54d7e698935d817635ba9adc1ef04554d662e081890b394d5e35e91170dd54d561ff8026a6a710e49a8c4c502814d3e2f38402a69b138c1f8534b81a6009a9a4c59f0d814d1e2a085cca68b00fc249532b8ad6077297fc03d25fd4566208841507f245641c5531d8b6e1f243a353198d964b32985c4b5098a0fba86bc55f1fb62cb684e817e85eb0bd45968d4121ad4bf686e9194a5c31524352517f85460b0217ac2ef165a0bd40a7917f21ad1dd68ca877525c145fe0a291bb0d564c8c8bf914925f945fe409881d209a437487b851f09e245fc4bd8aff20b227fa8bfd19522fe283a97ed1bb06e6454e37086cd0532396c01e930aa187454c28f4b2d85ea0bbc86189c3165a03a48dd814516c6291414692fca18746ec86b814f05ea0bbc861898113220a340a2931912964bf619e92510e6e1dc487fc6b10581430e06f90c3028a43fa861c14501d2037c28684cd06ca430c087872725fa4c745268db9054a0b0286bc14f05ea0bbc86b8b31138e2f3c06f84d3028a29248dd932b16cd4d0e9418388a62f3a9489cc1ff1dbd435e0a782f505de435c4be8145128e4c148dd898ca1af053c17a82ef262e46ec86b81451481435e06f93232686043c3938a4d028a280450890d722714d0e074814514014c5e17a814f26460bbc09780e523764d0c34e80df2186043c2788727209a4c5c8d3534396524c145af51bb86ca0dcc36891baa68342ec28f533f885a11d299ec3f708414cee30886e2a60b4c143b9c77324a14ce60f7831ca66f0a2c97a5101a2021c9a8fcc0fd23f144f622a83f7074244f26d3c2a11b4d4cd626884db13494cce3668298a66300dc9114a5994b21222997c5490c294cb6201850a8ee742f43b9532b82560cf487ac0ef21ea3f9a98bd0d725fa43fc59852fd867e0d0c50a50d7a1ae4c8c97e50d78d5a0cfc1a190d722ee283a97ec6ab25fa4c5a994c1ff041a082c75d5327840a081c77d53258a861a9298fc57b20e943fe5828a05068243fa98bc6ab263d4c1607792e0a5fb0d0497e50d78d564c5c580898d16be284434e930521ad4c8e26b9316a643184411552fd94024bf44ff531f96024bf457f50fd81ca43f298ec6b121fe2cc298dc4ef0a3d4c6607780e912954c5e26884df137d1236288848ca62b0f841e784c8a627163c2c684c8a62318c412b530da61a10d2863c455218d4c3e4e184d9179d4c361288432a6174bfc37186e70d9a4c262bd86a4a60f1e8c208530589de484287fcb05140a43fc4c052878ada4a1a981c15703fe059a88ac20504163a8272dce5b1e973d2c88a8f449e970a941548e329cb7396c7a58fa8a5fb1a7497e53018c220272966d2cd0a394bfe2bb822920e94bf62869210a5f7)))) (q (q (ReplayFast.packedGroup 6 0x52c6287880925922c0a58cd11b0dd92a3654694af09be039458c8bab0d562cbc8a7834322a20b04155806d24352c6607284df0a1e434c3e8910b022601b49648b18a95f2714964897ea95b476c5b254a988a6529e1a09318951b2a3457480e5294e476c5a554a795d2039426f845700da044c393910b209a1f449d1905916c92ba64e2898f0a1e2022546c47915d22eac4d484d90a1e039422d86ab252e430ca538a8c95d3115c574921901ca527c0368bcd0a1e46f290cd46913812ba623e834508f2486425784b3096a52a40369049010a0bbc57454a98da2142c1fa89c50a1e4e8c80e87cf12da48a43d1837506e61044773820f1ea1529e1778f50a4331b441a28479203a529c0369218a94f11f44e294a90a1e4e8c3e787a3294d52ae25984b515d152a61fa83f70a1614544dd54a7a42e1032a52c8070f05528e193916aa9430394833549fa5e612a48c2549d89ce119c866549b8676209c24f903ca93309ac13282fea92f0fdc0548131155a107a402c8050d8145c61af91710581225e1938896a29b0394355833b229a522682690dd29115256196826506c14b9636892e4a92702ec09b4fab86763eac27e90d0a2a303a48a8549182560ccc8b4527389de49caa47c29d05d945363be914d06b546162889184a91b1ad41d59036a29b137c8a6548b8696407a413c6ab06760d7c8b4877d09fa209a949d0ef09ce119c1d283e907e200ec94954898676521e90684fd234d521619a94839d024d8aa40cf010a523bdaa3fcfa50a523e4aa3ecee70a523bc2a3dc33301ca50348068d34a8f3413486e813509fa4832a3bc4df0d8146ae26f91aaa8eb3d442948f5aa8b30fdc1d094589d3b38149938e9ca6233d54757830b1e65356e13a8185102e07c41294d559ada35541028d5a9e8f151c0af854d26213a9e7538ec51e8e0c2c7c14ea7a8ea3aec1828ea6a8eb0c341838f40a65b0074241932ca8e717e43255089a11215aca045471a8e23c943338f2aa8e319c43358f1ea8df08bc11682ea9beb37d4a37820d03fe3b62a37cf29040e3a7a788c0f101a537fe77a8dff04223c42a36c0f500c551ae54594698d560b0aa33cef51dfe121c6cd54658752018aa31c3f107d651862b7839c86231394188545f80a200dc041545d84d629a28aec4d122b9297e23d85110f7d1e663558a5e8d871e641df46bb8d7612743614a59a1ba4d8a436c61b0de2450499e486b8d5a0b0a2f0c0af19b51616435886d004d0df60fb81ef01390c46a1f90fb0d462b3a161c4db0a220e1c34e8a58809f1aac26886bd0d2a0b0c16282c10d5611ec26885110f2a1b0435e837d0b0a013c2ad86cb0b5a05fc3a587c30bee18641fc85e106221efa970c53925c1516e3159032a8b31aac365861b15954bce26f80df25e5515e368901f064207dc04e545584ca0ca41ac52f18a224bc2a29c54702ba057c2a6863104a940be2d685ab12a52f5e5eb8c2e9ed340bc7b4545189be4602863c4cf218d486e26f921a8923133c24854338bd250ca633c15d18cd4f8e19c93e297474ea45d153ab889a4eaa8f5c50d23d54c9e0ff9326a61f4c8c987544f89be48121d1c37d074551360de92c4a723162c9c8538780724e1a99ac4df2669059e0a98166a72713842494a5189c629429b1c6cb066a48329aac61b26c61bba845c7b702690eb621c8437075a4d527e3c47d21153de623e84318a16025604a84309d330fdc9d8441d8d961072746c8dd24fa23226f0cf791eaa0abc70f4d4789c243e2670cd4719c206940d58de09ccb1454a214e4f9f8a3c5431c8fc69bbb1aac98c4173838e05ca428c85d0d3a2142424c85d0b5621226a3cd471d1a06747274ced8a1e4e4a667ce9912591f766678e650fba37740d38ceca51709dc945544b868242faa24c4a90265511e36886e2a27344e4706544589d60dfc1c085cb1fe1510e1c1847f28831b442855269868249a2a1fc4e5092550f61c1847f0a154dae287844107ee4dac958543b8f4e1f4aa1cc4eb07d54ab621f92ac9ccb333c6838e03033a3992a1bc1c920d950d62598492a867086c30a5431863e50bc19147eb811e1faaa0dc3ff08692096234882495d306141a582ea8bd7162c2f5855495b714542898ad995b22ba42258ada95b3113c2308ad8a5bf429409b511b89de13f488d4c3d89be4b7c8c64c118296296a606cc11187a31141058c0c987b0804a0d4c1198be30441028c3ca85f0d1c8555419801631ae00a809c984f5064613820b042231aa613cc11041e309aa16c9d10686298aa15c03f285315d41ce542796f6509622b8b70a84730ac64e820b18e5508631486250aa9507e37d86e0a83b307c61bcc4d040a323a611c5150a2611d2604c5150a2611d465a4beb8a2a145c4ee861b13ad2f660b0815f06451f5e0aa87d697af2f5c3398c39185606745f74bd797b2302461181a517ad2f6661b8bd9033e2faa61bc19d035630da9f9c05500fd2f7e9f98bdea83707fc60c5419992a317c1068c18a82f143c95254158a2619b437d54139d863faaa08c5dd03d1503e84e817aa81b04ac8d353f983864fe2a05c33b066a282aa04c5410c29501e281901ca7cf07cc0f88c6727ce065a9f9d3f317d6069c61153f383524fca62dc591182b19948444be198b630540d38be0a80b0f940415403a7b60962633c5450326009a5efcc1117be) (ReplayFast.packedGroup 6 0xd1407284df0d561bdca6991c50da211f486186930d421a8c371831f06421af439d94d10bea181c0b081f71026205440e80db01aa002c00993450aaa09fca108191209a1e8c85984af0b02096c089850b013e02e41fa8131082e13c427b812908261e541bd83b500960e8c4868008999b34c467182ad1999411607284df0d564bcc94c8b5f0dee46b45a4915b0d261af48228813103a29d482690b3050e0bbc95c81131de20cbca4951ad89be01b48d6811314ea1c34177881f1eb636dc15886bca5331aaca50519f8a2a0e947e3512383de0952861d2d729a1411626f919f28a1202605a80268baf0f0c28784d70bae0ae435691231012411449f8453170a14744a287d10f821af43499298a08b135c28791af0d7a457434990449013202407486ad05723f843e887c123661a4c8619299892e41c437b86e1238a4ccc72d480981d21ab415c84d72186456c3498808a187135c287938b0dee430c7ad5123a976175a843c67b0c5611c2822d15b12892206287851e9013143c94c45d78786220440485d71272135c287893f08a614743e8879b0f821aac37b904512761b2c966832f2572421c49a50458dee0d148e292b90d26448c49a45d790120f0c44084d70a1e532c229851d0f9e1f443d187c10d561af436086930dee1b9c2fa8611242a4bfc2eb904519c5532e26b86f708b63f848f687d10d5628a43e086bd0d264d0637384970c1a2b3a58cc2ad1c9520261e1888116324d0440486f729861a4c24b8ce5159d490e92181e2a953061412a48098a1e52a45c294d3101152a64d2869d29854d0626b850f2682471435594a8970b135c2878b8496330f0ca6c8fe10fa2442c072888109ae044ca65806d1fc21f4488587cd21ba413407294510d56416458c8a6f065e533aa6cc8811fc20394287845b237a53648ed9152a9b31f443e084d7297a47128a9c06d15f522068a9888129b2143c4a2845b0d56531626b851d15d21f42440d15329b6536426b86f729a6116c7f091ed29861f343e888831102283c34990dd0f821aac36586e10dce1bac360860d0c2e167ca6291a0a9b7135c287845b1fc247b43e787d113fe1e8c3e0910b09c6456c6b88693070a1af435d84a90b3e044c03292dd204a27f2404c8091315454e8a994d9a2b6535e34994c2a9a30d14a2b5153a2a65344a69850f0d564a94a6ad1771315516e234945aa9a70d1437b91c50da21b8c18f860d05261a92a68cfe10fa2442c3e087cd209a03948a984d729961aac82c8d4102261b04032806b0b3e2cac53954cf8dee4ae2a65c6ab29961a4c8e254cd80ca167c59554cb9fc21f443e084d70d7953261d3859ca2a7143c8a9915b26831a4c9a051538dee530c34991c522a54d0626b93408c1318242aa5069896641a2921d243010152a62878971295225d2a63c34122c153062fa9272a427202453051c58dee44221e1c3c302860f0c0a28b8f133a47145b9850f08a601b49098b8b09ae14743e8910b0f361f048de920b2069484e26b850f08a614743e8879b070e0f0425391bca38b0f0c0a28b8f133a135c287851f293e1f445c587c1297d463e0748774970b1a742de486b89ae147c3e887c12216484a1e1c3c3171e53044358b85231e1a4ca6494c6a31f135c2878b7308a614743e880f70b7a2e2c8c7943e970b53041e18b8f144221ac07b84d70a1e13aca65847d21f61a4c22d851f0f9a1f4482681150f821af435384a9094a1f548e28b84a9970f0c5c594c98d3a0f0c5c794c389ae491e2879340a2870fbc92383ec90d72c448a18b7329861a4c43594c7a2962e2a435cb11228621ac5b954c389ae143ca61514389d6450c34990fb0d3a2e2a8a1c6ad2285463e2728ad3070a208c8c781250b620bcc54154c58d6a0e9c8db54c388a614743e887c12971450e26b9142a9830f0c5c784d70a1e28844ce8fe10fa21f0437d86ab10121af48ba8b3ea97f138c87d94bd8d264a82a5dc4d70a1e48222ebc50f08a6175aa5cc6ad0d7952de1c38fc0a96706f4a58c055010516f622983870b7a14729a0c6ab268152be21b843b074a11e2a56c18d1ff14aee83884968787052c1e14ae98f8245721e1cae9148e143c4a484df0786147c3e887c10d56350435e93b714852cae17792ba95d32ba459594aea5870fd421a4b2b95d20f0ca5886d101ca1aac5958b2f229e0d0c160828b25852cae35584df1fc24b243e887c1293e1af49db8b2aa39b0df401e803703c52ba61e191cd15d20394a5994aca96b137c08986c100ca167c0f054b39fc21f443e0850f09be527c35588090d7a2d849dbc69322b52ba657491cd878647343688345063e0a4c1488321276e527c5e692d714a252cc3688321203a07e430a83730dc552ce496815f03f207dc0ca53b79fc21f4488587c109be1b441a283210d56460c35e869322121b941b993b70f5147361e189c50a1e1aac26b86d1068a0c8428f87d10f8240740fc86bd22ee1a4c4e088118dca138c4084a8d82be09ec0c281f903ee43bc8e643c3951a25245238a2d07864dcc50145d7877610521e1ca8d0d56252426f8a470a1e28b4229851d0f9a43743e887c12216175c50986cb0dd6185c376832f0fb21c941e189dd04f6061412d809f00da030a2ebc6ab09be28b41a286d106421af436086930bae442437282ef276e1ea4036810aa96352c45b2927d165d)) (q (ReplayFast.packedGroup 6 0x1aac99194f10bf24a6422e8a750b5a2012027c355025e0024948845d03ea26fc31993230d56013c4c686d1068e407c1908a5b03f217e41348db70c2a20142b585ad239a256a027c6ab10aa214c09586cb06824834415882d14be1f041fc86c10d7a16b42d085a50d2a256c3f08751009e25f48378349030a39b2027c3410d96483441687710f8220c441580ef009d4a468bd92910d561b4407281f5068e0c7c14594f325e62ca2a79d14f06860b02a77c6bd1026413486e9173234d4a468bd86d103ea0d540978009068a0c849488633203e296c1348db71dc61b749ce8eef055e37e28bdc1f522f553a603591aaa9cf0f942ea517b8d560394a4f906716bd19268bd864883eb053c0fa4f6984de3ba2257c37f288612bc87c41f583ea1a4c7b4837529ce1b9a7b4c355025e00240fa869329ce1b9c34983730c66125c8ad8479159e15bc7b454e783ea1a4c99954e19c463ac41028f5aa95b1ad43598ff4a667125c8ad9333159d50d629f854d0c294d5e36781fa83eb053c0fa532f9f463ca41058e54a62b138487d91f52725490e850831e9edb18e47b651e58a764cba63fc20b1cad1dd62f481fa882b3cdc7ac92ff05030a8471041f585020d540978009082a1b4437286e30d461a841b9836d06ea0c7c1908c7f03ea1dd46fad2d728ad1dd6319931483eb023c0b086330eea026c10e81f51b86428400b8df5010235c487783d91ed137d60f190ef29d1370e0b08291032931fe1bf9443095e124a3bad2c10bae00f401b92d72959105631993330da253bc30a822106420d94a73440f881e13b420a428198fe0a041aa812f0012370c3ba83730dce1a8c1b28fbd0bf253c4604809b19d5370e1778e8d06e61b8c366829906ca37d46e14e8d86820d0c580428186aa04bc0048c7f05020dcc1b2877525fe30223bac77506822632604cf851b860ab471c477581ca137c94a9356850331fca798355025e0024177828106e60d94746860b266642ac04d87750c661a8436d845d18123de40ae81890aa93de612a8f7904a537d67c282a31e9136de2fc82691ef60dd47754c7f86aa04bc0048c7f1bea53e4351924323ca36dc7ad809b19d653d28f2c6a30d4218cc1b6837523ca42146b8931588f217547b451e58456057c0f99435262a1aac8f284df01ca1af494a87c1208a29a2a1ac6330b9e15547b4837f1ae211e298ac1910d6a532a921c355025e00240b894f10bf253ea6fad15b29c131fea7c8c7f1be947964c68f39a60a25f263fc28106aa04bc004847d23ca08740b591510d4231fc1bb8f7b0dc6140c3198ef11e7219143218299275a0b747b88f75262a11e263fc355025e00241b686a10dae056c319847d24863a3422e94350aaa31fc0dc8f6908ea14541fe850a98ff094c12a933f18fe3de2a1ac6330312094c12a933f0b163da2921c18504a60954a6584bf1ef1479604d828129ee50d424b915b23ca490aa1ac6a10d460a04115836d02be07cca1a8e8d0aaa06240ed81d921de162c040805104b550d60c281db03b2532c9cf9434a9f736cc7aa82ad1c3d37d6a7c8355025e002431994f10bf23dec1ba8df5007a41d4351857d092d37d623e8c271bea00fc01b92d729d2125a6fac09d0bae3f7c36b8df4a9f3539ca794f399b6e3d6c1518f38a9cf4bfc04d94e729ef36dc7ad94f5855a388aa79d33306aa04bc004863329de1852a78cac5253225aaa77c5e70d9e18cc23e850b095e43ec22e86dd181153b61378ee2a9d7366477182a31db953a60f181d90b223fe2a73c6dd26661dd2a72c3d723c9538e2b592749eef3bac7bb863f1ed55386319847908ba3dbaa56c1d9295a078aa6fc3a900ee0fbaa6ec18703b9536e054841ea9b3014403f54d389a2137c4e054d18af6088c0b854cf830a532e17282eb01f60a727b9ceeb1ee618f47bb54bb8432175aa49c579286300fc1ce42db85ba0b6c2645357868229d29a0c4af0a154cce2b98575092d4aee26884db174d46b62719376a31f11049ba50c58aee41d22ebc08f01390ed6314859c850f15ec67540098786175c00486ad076a251c86286f7238a1b44349921b00d601b44ed8a2b050e1b8c30889ef25fe4bcca118a4108fa138c9a28fdf260143168c78a10876b00242eb83c3218a0ed28a8d15b2575431607786ad06861bdc36886e3229e0b041459430a18749f44c650458e6e4312666cec11d42082c6fb490d8e6e1e5688594508eeb456c1cc8496876b03bc1da877513190ed607786ad09be1bdc1a19151229e0b041518f8506ca3d6a06ac179296900262eb83c3001228044a380d514220d1435592f31482430c515806d0dee1b4495c86e3010a4bfc66643a383de096206ac4df0dee1aac36592f314820354197920d105a1f0435e869322b64d0206ac6cb0d561bdc26f888b110e4ae44ed806b01aa0a1430886e70dc61a4c35186bd26ae468440d881d0c2e40e4859867b0cfe51442cf85bf087a129c1e28a2a81ab27bc195826302ca34c478093871c6500262eb83c3001225f437b80d5131a0d14a6986d12572430c371895b134e0214308938300de338c4b5827f1a62082c68540d58d561bdc09586cb0682483441688310f8242f406a896b0c221b9c3498133093e1af206ac32b06923e12004c5d70786002437b86ab25e62ca494c8b01238a1b4435086e30c224b04a184009a08a) (q (ReplayFast.packedGroup 6 0x33bea519089243a40ec99a86d119de167c355833b2a2a526c409827129a61b02a34c06501954cd64c586ab06765454409915ca07726944d486ab06764574138903aa43b45f437a846b266a26144d2852b0d560ceca81915d096210e4409809f28f14226a5184571b861b44844921990aa4862844c3b30dea11aca8281f51f323f04196838712d1370ea34898a92db1e944028dc3294611f4289952922fa4b5c52886ab0676422436894430a1625b41389557104e03bca9b897892db144ca2186d106761aac8be89bb015254dca3c897f0efa03bca4a94f32a7a25b2844c98f2aae26226e1c7a5100a528c42995290d560ceca8a877d292a0d7c138898f12da4b94a45828b2aa225fa436c6ab2439215613885ab2935214e37a846b246120163d286ab100a265c1fb80a9088a21544cc851110a6264c8be899d0c3621b4210834306821eb44b989830f46522ca9148538a2213441c388530e5d21563d28805132e111405486ab108e144c23e8855132645f496b8a51133a21b41a1834112e6260c368953890ab0ecca9448058f4a21544cc847b0a2220144c98dc313061b44677859f0d3a1e9423d85111b86260c36884d10d56211c35c88130f825454822832f12e60c7c149948b211133be1d2846709ce33bc1f4857919761b926e1c6ab02560d0436587f1241a027c415901707ea1efa42ac7a52aba2674289847d100a264c96b8a5110aa260c368850b07fe0ff46e1951510261c743d0948d22b61a4c35d548d874a119c270845d0b3e52741f48065070a032c321840e9b872114423832f06860c7c6e1897290ab138423e86ab108a211c98287f123b625cc04f80e1202e1f54359948c900b1e94aae899d09b616ac42a89830b56136c22e86ab22661f048228973291612541348804aabb45f437a846b132648c422b8999070e07d47e0555b830a0772a8ac6ab21ba51e4a8a86f0a587027c961516782560ccc8b38134aab3139c233852aaaaf1174054886caaab17d420855538d564d8c833882d093e49eaaa8c0ef29e54a5683892950731553e09b8aad2a851eae26d872f0f561af2aa6d03b0d79552e19095498be2100aaa3c445204955163e09034aa87111420f472f88ae0fdc397554185961322a9fc4e121f554f614592e4a1131b4419081f903ee2f648be84e70a26515c01b803f2a76100c28584b707de0fac877852921121b8aa9dc4e7074a119c1f5548d87fa52342aa55398a1654de5ec834b225a0c7c190854103ee370c20150938702424aa9ac1f70805549e0729526aa67099c1968360aa43115c06547a5a29a1e92a88c34b0641541637a933aa52b15d41154ad18da20c8480f81f90c29279638e80c88f4b5414a99951109ce279407286d108ba1aac94a9521074a119c56887a52a6a1a4c37285f5197633bc2cf91ab00ca0fac1c2840eaa6b039426f86bd103a42cc089806528c600fc1f5529588ba4a52a82d51125ae2794368950525270cbca2b4dc385260a446e1929306014a560549294aa675444a99949f22fa2e2aa99d51113ca4b5c23e85130da2510c8be8a5117b2142ca82832f06860c8458881f903ee44b42018817291954c61be8322aa5f17d4207552b8e3a031aa88d5112a52527ca958b6eaa23279407284df293e54a4a888b6f0dea01b4355910902261a4c173552d9fbe100aa95c5ab00da1aac8d5552989c24d1498a49e5a29a2792a7ed1a129f9549e1388826a57b1aac7d552958c364cf43d987b10e7a20bc09884fd244933be23383a509ce4af4a4e4cbb8aea15ac1f44ad189be1f0488586c10226167c032949c93cb4a6426f86ab25e62cec2708ad1167e11746778b390c3632ec054933d09fa2792677c0e509be13845688b3f08ba33bc59a929521f5549640b94ad0fa94a5623386ab119e234407284df0d261a8435e9295103a29b4859811300ca527487783fd0c5a49da568d17d0dea2cd4918845708d62b42a91d51709295486a4f8b80aa3f0e1c22b85251f8154760e98300aa371e041af54ef89be1aac19d94eeaa33026440b551788ba17e42085515813e185c80d5513a09e031a85ac7bf0e6933be67790b5070a1a4c6a350b589be01b42d58113216a1aea568c0e5166a2ce403680a907422b42a88d49f1715543e0ff8e32aa1b18443724a5f87ee297aa85c65304ad542635190faaa0f0d2c12d55058d56137ca4388130d7a1a4c99986e4a90f413486e9486aa071aac36886170de220b43e086bd0d26442432986e4aa03013c889c12f02a143d6351860d0dc93f9e07290f51fce0a8c88954ff8d5a137c3be8781149a1f0488582c123660aac08754fd8dc61b843508ff4a9f70d0419d8b3c9c433d641568e209b47368c70b8f2f054e36baa7cc505087553d685b8196a9e314f42a285ce9e8f05747a352918a7a15142e6404f8296013a92dc53f0a8e173a908c4d1242148a621d865f0869483e27c840ca2f7088c9c34e6d85d60b94359829c809f053c0274db78b562152643c04124b5214e90787ac83eb33941ca404f83ea0d5409780092646013c17a885312b646ec2d6898d10ab1aac365834122ad214e0fa804f237645ea1fcc5f90c9d013e1fc86ab03ea013c12f8355025e0024991845d04f609dc4ad896b0b5a20162fc880487f3013c12f81f506aa04bc004863304f609dc1fc86d106ea321c642922887f3) (ReplayFast.packedGroup 6 0x1aac07284d710d6044c36094cd2b1925ee964897a901302bc404558da0b229caac5d2c915f55626964905915fd561e2618062ab0b064412d55838f1a1f92925c0a924950fe613483f8ab030d540978009136547fe03691fea51b0d2494653798e7241343d887cd26f2107aabfc515274e55fa8f5c0df23d54926227850f0a3a1f348268115249155fe2aa83f3225d494e278851ca4930fdc28dc0a924a504c6098924909e204543e6851aa6f71ce482687b10f9a4deaabec6e30dc21834352557ba5922c8aabcc355025e00245cd55778522034a743cd3d1c8606747435575831e51b2893c4bb01ea449aab9c1790c2e095aab8c3ab099155be8bb8b78a47f48fc013486b8a1a037c34e886aaadb06140ec556b87862df2a83c1852a0d55a60278964aacf54541ad555d8b565572ab2d4a3131d558e3c290f72745558622f8522aabf1af493dc81324f62072aaec4db067646baaabc7cb0ea1554e0278a9487470d2c1d1555195ae1e128d7c6ab22ae1b0427791aeaa9f350456151578d56455aaa2c5fd0fb61feaa9ed0e11fd5526e0278b5284db09b42d6949a974f1a745d35539809e2682a9bc6ab23724d8aa98c6a124bd548e0d093e0aa2b135c3be878524f7437487b927aaa2713bc9065503a592257aa80c18b28c952260b0815f063951ae672839ca7fb013c5cc53b38ade173a9bbc3a1087e0f02977c5750ae643e296ec7b30e7a04c2853c05d214d4aee8ed8b36a5270144013527ba6364832934c33701de45a2827d04f0191499ea8981349a6b1c9c69a521d8f0e0d72907c27106b947c60959268a3bf09941ae47b78f6e04ca8e4c43f24cd440e26b833b0d560394a44911b20771f348819008a06b1f2c3a34ef389ae4bba35dc69d0d7538d60e985d49b8738d440f47bd8f0e1ef26dbc49f20692f36315867a95e7127caa2496d82560ccc9d948ff84d60d7a42ac44123e11eae26b92d8809f1eac0a6804e8ed3136c6db46c9a9462d1a299c34327f90a3e19d903a80f30fdcaa1404f851e1eac027869322964722027c7ab00f223fc147804f29f60c44aa992bb16922d7c22b86ab0a220e1c24487b50f7643743d3920f0dd90a3e147807911fe1eac02785330d26452c34986d122121b9437d86111de514ce03c833b0d561eac18892bb0d7a204c40a87c121ba16ec82286ed16522c5c2779004856f0d2c0c2827d04b50a3e3d5828f00f223fc34e82b710aa14cc5798dc3179a522c13e896c8a6709ac2d8949a856f0c445d3428f80f20cec81d826b04e2099415c86ab060623fc3d58af31b864aec35e8813102a413486e94790ed61e8c37886ed0152029405080bf09fa13bc27c86c90d8e49cc099840d01d60dec2b085fd0fde1fcc3b487c70e860a3c31081670a660adc01986fc95e751ac1888a9e91ff1eac2758af30d2643ec47f91c980f21a74a518b5e95e7013c47f94fb00f21eac8e484eb15e6554c81d849f093609c4135945d16ca29d45ac807d26ed472603c87ab11fe013ca7d95532076097c138826b16ca477c53a503b8d56209c24f954c95e70cec35584eb24f64a4ca8048ff8f5613ac03c804f0da223fc349910921f61b9437d861115e63bce34e8aed165209945e2c0ef104d2bce336896c934b1ad48e4496d8d3a2bb419d8265065a0d2c77948ff80f21eac81d849f0936127426888ff0676517427592dd00fa2f149bb896d104e0cb41388af3134a2cba5e2c6d1164e48745e2545d81520fdcaa752dd92da209c196826b28ba269417f48ff893e201447f51df80fa0bcc2e591de91ff25b4413832d11fd40ee03c92dd2076540619d86ab0d7a55343e08271208a2cbaa46c4810d66132299ac26b15494b763d584eb00f240ec355833b24f64a4e03e85cb25ba1af43e08813208a51e40548b26a4f70cec35586bd2a9a1f04822945ca07701e43d588050d561af440f87872075486696b834b28ad422610e85d6a077525416188ff84d6522c17f48fb8f82104e355915c85870cec1af4079809e1eac16184eb211240ec36888fb11fe1aac90c8079171211f496b943f070a2014540929324f61af435d849f0b5a0f0c99a9479026e1e8439e88330dda1bc427784f90d8e551c2098b831a221454a2dc1fd247949ee027903b00f22e2416192d70f564a4ca1f83850d56204c40a90dd0f461bb4a3c84ef09f24cd4206845d078501e690c87ab0586201428884d12432013c35587ab058613ac844903b0da22a048ae8813102a206c2dd872109120e1403c80a9266a2e0c1e186fb291614541379235051231c203cc4eb28f20cbc190837d03de01e424a927b04c6031a99ac09f0152516c5c1527b887a11141f583a51705486602786ab058640ec3688b0f01de48645c4921da5ae53cc1459530a4331aac8ae87c1208940ee02787ab058613ac8448b3d29f640ea844c6930d3a43ec5c4503b8d96483441687c10d561af424f90668587013c5b887ab0d560c441618b889b871394569882319dd0e562ba839499df03dc179812495d30d2c80e49a5aa7a53ca4b6c33b0d563eac1ad849f24f61e02402c0f700fa0bcc81347ab809e54044b688050f4a33bc3d589a522fa1aac19d8dc304e2555c1af89b715d21e026e1c6ab1376370c4e049a593462694355833b1b8702a48ae947910251eae90c94a31b8633bc37a91090d561a4c16187ab136d))))) (q (q (q (ReplayFast.packedGroup 6 0x491ca8a86ab2206135c6fa91af0d7a0d7c1ad850f0d26147c95287cd21ba0cb490686f112c21b1431e86e50c22559235cc9790676491c3558b2b0012135c28c86bd0d26444c8a586b90a1e147c3e690dd241a1b148ff941e8d731aac8bb86b8a2270ceca8a835b0d56135c92386bd0d26440c6fa850f0a3e4a943e6898521ba0cb4aae920d12c25594362950c9beb3fdc4c34b2b92f200246fa84d70a321bec8848693165537d688991370da225e426b86ab067654549238df52432143c28f87cd21ba51e4378809f0c2e228c1ad86bd0d261b943089177065a02a4573524789ae49ea89bc6d112f2002428c91130622491c37d91090dc615cc89b524786221b4492391ff89ae143c28f87d90f0e1f443e086ab06761af41ad86930dca18448bb832d116622d48ff524786224866355833b259254541ad91b922ee0cb4a458adea37345dc58f503f86965614896502fa97a44224bcc00909ae444c817903f24e6143c28f87cd0fa243743e0897920eb1a74950503f89ae452c349924709ae2cdc35591b9298d40be88980090a321b44817956b0df6442437185f50ae640fc83a91378d4a1a2c97291e4a0eb135ca1f838520ea143c22c851f2876103a83ad21920e940fe28c86fb22121a4cab593490d5633b2817d1130012135c817939b0a1e147c3e887c128d244dc35586d10d7a1a4c88486e50c2219ac368903f273a027289bc6ab22ee44daa34d39b29ae452a9cec08f2a214e6e83a86ab243255ba817c6d12226002426b93490a1e147c3e687cf21ba1e8c355902f241a116c779869329821b92817c00922260c449a486ab205e135c287851f0fa21f043688bd9025e0cbc18f8321052655f435e86c10d26167c37286070c1a19b432981f728ae002c00985550d6a06442ce825b075602e2817d02f170a44da9a4c3111a822de2889c0090a32444a967d15103b94ae61058e4aa077446c07284d70d56521c81d4a93898a0baa538c33b2a2a2a4c28692a511fe29c2549c8ff15251ae626b8b51172e1ae49b15273966e4f945bc51ab8b8a46aa926c03d211147fe26b850f0a3e1f3c3d187cd21ba116c355833b259a46bc37886c72377344493951ab8b7e15528a4c33706bd44de9648b0ca0eb4b24584503f807e00dc9a483eca05f4b245834ff181ca52427bcc265018d3afe23285229beb452c3498c6f89ae2cae355833b2abd2b4619d835a955f113c5b64a8d991a08146254a5b9f463afc1018efe92f714f42a786a492f3531c59d48a789021a92428c075204d212634e94b8868b13ac7f842e78a1a40fa109c27104ca2ada004c4d70a3204bc1aa814b042618cc00486ab25920b9c4bb86f7068a261c1a087f1298e20c487b827f0692148c05f8f0a868b1bdc0a586d1068a1b8c19092b90c224e6c4aa896504c60594711836f1c111ae6418846121ee148a173d2c90d5614640a58355025e084c319800909ae03948ed86f70d720b9c13f928d14e201aca2891ab0e4e442c2cf90dd0fa2147c29184ef087a1bac30b868085cf084c0a586f709ae14641aa812f0c66002435592c901ca476c35c86d1068a0c7c149957d0dc6181c30892b9238a1a4c17386d1068a0c7c148829306422f6426b88a705fe07dc1fc8aaf150d1ae657e86d1238a4b9c96742e785ce5142109c14b0a32084cac0851902960d540978213001255ec0a582130a320d54097800901ca476c35c8b55068a135c1fc8df52af11ae628c8355025e00244358bba87f3118403691368427135c23285230f9e1e8c3e690dd022a4134109814b0d564b24a63881107f225e44b883470a2a1b4480e950322ee25ec23e850b07ea25dc287951687f3119426b85230d56084c3e887c11ef21ae41fc48118152493235cc14b10221ae481786c08d730d14368832103f207dc18f829105262f64177827b2956214434986a30d72167c4248b2b10460652428c6d115a21b92408c3450da20c840fc948b229220421fccf790d56084c26b84650a461f4c40387d90e4a1f443e0814b06aa522c4288a5b04d20fe435c859f205e51a459543f982960d54a458a5b23761b441a2869307f21b9413d8ad090a3135c23285230fa6201c3e887c102960d54a458a5b04d2214435e83f982961a744d789590b5a0fe2428c3450da20c7c1488293064246ec546827b0a7a510c42886a518dd3de626b84650a461f3486e94c70d56084c3e887c10296535483a82ef069206147bc89850b561ae4349906921f541d652e894e9ef30d2496b928d030a09ec172915b0d261a8481186d70d72532c00e859f097e076c7bc809ca083150c0409040955f4b5c52894e32126205c83a836f06e60b34a118fc68427039426b939d2b1211947f287cd0f9e1f443b087c10f36442c8ff91830d564b248ed94870d7a0cbc34982b30562456c57d901f0da22abc190826903ca084aac4d39d0296135c9c58fe50f9a1f4482687c1221621ac8c195890d561af434987a9299b1b4497f86e4a73b135c28c94cd273947fe036920b23fd538e52892d7032953362328fe50fa21f0488586ab2306533435e4f79843a3de2a66c69305660ac48ad915108f238a2846c4d72ac2117c84687d0a73b135ca6683451fca1f443e0910b0da246ec19086ab0d7a1a4c372939d0f52460a568c6d106424e74a718ad0a99b03947f287d1221651443e087cd209a) (ReplayFast.packedGroup 6 0x1eb439a8b2aa50715a41c5928302cd57ce19d927b139557c624e8112abdb00dc04047b58f6a4bc2af4c6f7267556f6036844b018556ce8fc84c8aac7139409255138d961bba8a3d5b32561415626b844716664ec408a87b10f9a20bca89851c9667135c35584f909da4b32597d56306bd1ed63da811523912c8e8a3810a962302048244b0384d6032255bc44b2405280e9c6852092ff4154a234213abd22c444bf8b2f2bda280c5998ab704262c0ca60845b16452ade4bf8b2f2bd22c445918fe90fb21e1c1b0835f292a0c9c1978ab7203e2c0a109d5e9162256e4109553daa7a0c9cade55ef81be43f2af6c97f165e1ae4599497fabd22c440a6897f028e280c8a68b32abd7039441345ed8bda100aa8dd10b2a3557a60a28a03164657a428c835507862ccaaf4c04f1665579e0b0815d05c936d62ae8db4ab2f16242ee9596abcb089c1118e448fbf1d2483590510a621f7a743d5e51bb6069474355e582c606ac74345b582fe4ef42da55e386760394a2e4ec98d561bc267ccec9077633e2af0c6ab25d9577e1dd8e3aabbb1ae402752118d3a48423c7c5ad0f1d576e2288798864b05840af8324a92303bca4855d989020a72aebc23b0875575643a95d3809e23c2ae8cb7d14423c260278b929e0f526424a826304d22a0a782cf051e1218d4783552daa5a142a1d8c3d100ae0ec2ae7c15d02be095a893c0f1224d53a62d694e8ab9b02ec089547b80da51eaae5d51506b94c9e2c690310ba93fb69938fed1f2218d47c953279f2a3e743208fa09c43388499493271d2d38866fd8e2d040637aa6becd7d0f523882705c2af1c1557261528280ab8f385c1548f2ea43f115c1c3921ea8030704a0055838056156c1dd84870716560c2dc55c5824204642644181805a060484e8fdaab87045486e9043094a1baaae0d5a9064556feaa8835c95af127456b55bd866a0d6aaddc0ef25ca0a2c73455b9869e407aadbc6cb219d56d60e18082ab674b743e651058efa441487890dd22e712748b954f386a253caad8c6ab21a156be7d28e33040e3b028c8d1911f621f32402c4d9100a0d6aad6c82323ed56ae4119314894311049ba84a10f991f161bd87c4ab530d1c0fd5081a1021f7a9efc5db27bd569e20383b9071147562ea856d23aa1a2c2e7931309c61a92ac9c1fd0c29384e25a82d500bd36fe2b794309b57164402fc061032e017c2644da587be564a6c2c015001a020a6bdcd7b2b4a369415782a11b5535ee6bd8d851c620aac7064d8585460ac47094d7b9af635fc1528d849b4b56946d282a91b7d569615982ad054e3d0aad1c015001a01faad0c2d303ae0d8c17c53f18c6e4fc2acfc2d727f1567609183e70109566e1f085d48e371c6c3ae55998ea21d7cacbc17f000a07aaacac0b726a5564e2b785d2ab23139c295558f89ba44eaa79c0ff016e0502925c0a9249654aa458c8b125e139a635894f29c2b06740d38e689b5b450c23c4d87ab1e36b46c382a31c2936b615682a11b59563e7198dc1054e3d12ac6cd3107763e3aac4c02100260272ac0c579159d55ee01a87410f1a059c2fc8388aaf30ff421d4fd98c7a190c7ec556f8c364b72976c4d725d955ae8428ceb0ae20fbaab2c45b1fd24e369c680c6aabb079c83d906eaa9f553c792863b1e39553e31f863d1f9154463458298aa1b15642c383bd0c8216daa81c55d0fae538e1c4878d0e95535e0e894d5823a01faa34c5690f1a51a27acc479029e2dca79bc49f094e0f12140cf3705023d62a63c517287953069ce94aba1be4d8a9cec4d70a454b7608a90dd0de549fe01c8174a4df37e470e81a31bad450685b927e858b1ac416248af84f2508433d44a18a1e49ba20dc4a108361efa379c423084212944574425889e492c3e6939d25b904d609b8135094e12a427d84fd084a450437952538f9a494aa34c0df0715512e2a4829c9b6b0eec1c44d7d9b5e36d41578d7ca89303a4a7f835aa0430cec810519182561b2c8c88522a04343748269020a4a704dc09a849f24a5492e08a904d24954dee39c937b0f62126c21152dd8a42148c27692dca6930cec2278df50f9a4d22852d0a528194e2e9c582faa4bf1acc92f52f1899e4bc29f3c15d27cd4aae1a592aaa43f133c90f410d89a60432a0fc6170de53ece26a8fb2a6f312943794fb388c202a49bc4fb18256437482686cb28953ebe7d98fb10c6a3eba9a4c0a9089e4d2429184f109da126c09a8aad29b54b7624f92dca73b13c429052dd81524b74210521da43a1f62939d23724e54de61d09378a737113c6fa5021826a04dc27e9020a6ab11849d15349889e14846fa87cca5b318bc21d510fa21e148a93dd04d21ba1bbc37884fd2891441619d877d0f0a441486e90f726364082939c7cd0a4149c60c481e0a43301b456e51ff80da2a3a8e1c48309020a6a58ccb191f3146e637884a526a944de26c92d8a2371c9c0895113a1ee42f486984f1234d402626c80e506861ac4904911b09e24022881d271106137d608a904d01522cae09b8135094e470a538c0e5026d0b9e26b82e692f34384a994805a1c2148a35ccb2b12f2002426b85190d560ceca8a92471bea1af41ad869322961ae4287851f254a1f3486e920d0d8a1b8437286fb0c220cb4aa746b992f22cac6fa86ab09ae0cec92386b90d7a1a4c8a592c9237220145384df58676)) (q (ReplayFast.packedGroup 6 0xc3c0fd841b11da0e8449284ed0a1a2b2c47c8617287e09f442393732942230443a83512951106e26b844f0d561b2ca22884711e23f8428787ff0f9a4b3446095c3065e061430b827d04a90c3e26b844f0d561b2c41a830306f2153c01281fd0c2223c41fb850f231e4b34a5387cd0f9e0cbc19f8875022a570c46094c701fe1b5c0a0809f083e4ec420d88ed061e0c242e5829d1e863d0479f8e0b8d2e3442595c44f0d960c0c2a7802511e20fdc287918f259a529c3e687cf065e0cfc43a81152b86230407f8141013e107c20d830f06120a747a249258d964b349d2832f067e1f3446090dd04fa06148cd86ea924304ac0729496914b01b403588a48b7b13342de442381521b2c228842291eb0a0470595c68e73440c8ca44998a1e0fdc227812b01522cac92484990f7d108e39e88330e721ec430d834126f2108a46bc33510ff1b2c30d86ee909f144ca1e44158da2531a004c00911ea105446b94a31249105620a884f001223d436894c710fe45344924415801223d420a89210a262494a51944311ad105649281430d7221fa004c925082a247c0048920923f144ca21441591ae105448f837f244e24943558145294221fa20ac0250a9e0a7446b848512f6004c29e841505ea33ac6bd4415890a25ec492869d028a105443f86f927ca248220ac4150dcd48fe0e7927ea44f50fc42740098012051443f52218a0e140c264505d8bb2158c2fe905d2771476e0c28288a29f4e3428e46df8dbe43e41bf85548c13183c30451498f961d7a8a0c55b07764242801c68b2a22408ca658025200544ce0e58286a1bf0fd430b94ae957f1b2c55f4ac7a1ee4df255fd20d21be4df2558ccd7034237624f8c61b2b8525fe36595b092cb03a44f04867a94a192a09bc147029e25fc09b814d12ca219c28c9639092a45343948af722fa2b72433c51910cd259624a851913e2013c5588519009e125419b8271229253fc4b249f184e2590455c49e180da1374a8d811292ff04dc4f0897f029e12540a68937157e27c491089f2957f053449b806d09ba03a40898727149a1bd44f986ad24361a4c88489e306623fca4bfc97f13e529561388339139746e44e5497f92fe053449b497f826e053c4f09141092a09c4434c3392c7d219e55c804f15611ca60729237229d0eb6410882300fd0e4e03685ab08c644cc40d881d207242ccafc4137829a04dc4b7814d072604dc28c9568826f0e4c0a78495026e45f437a83ad24621ca456e806d15e22b745728457070e489c82447298dea039428c804f29de476c3499109157d0eb61c9814f092a04dc8be846b229a2b744b18aea826f053c24a8393229a04dc1c9814f092a0cec28988970e520eb4578847d246904de1c9814f092a14a409b43ad958e549c5644137867603948a68af72c7a09c457595f306be185c3be8781209a442c09b958f013e40cc56e4393829a053c0a38495126e219c434897f13e209c44f9948513c61b441a5831f06420a4414981f903ee29542938529075a0194036806b13ce0bfc87783f107da424c1d383930aa90eb61a5831f05220c844f984df13e254d44f583ad096e141421a824b08650eb61a5831f05220c8443488670a2627a422e949f209227b4411923f1042014416683ad046651f2a9ac9f313e221a443384512bb64124b1985ad05fe01ec03b923e94ab442452a9446916301b4458497f828e27cc37a814f092a051c289964913da11f442994a313c61b441a5850b12fe54d41905649829a051c49b949f13d1591e5ec923e9fe703a47f9564584d60d8286cd27b21b1453e393958e858b03bc8a782c4ac871f343e88a4d22160b0415192f8ac830ce491b89caa3473ec48d1563d88a258f28dcd0dd022a186c22891b8ac7b0cec09a46f3ac7a4d8a09ac61b0de602a409a563fa9fe0d7ab1ec8fb1059458e8b186eeac7742743eb563992ca013c4b7512189ba4482b1bc3a12bc5258e054844b074203944b1958eac6b4ba498f563393e227cc2d589e6a28327c48be89e68e9b1d348a046c3899e0e1c21f83a10d8558c61f28478a4a70c8c345957c9f6702a47d9939b24a54a6e341929b0d0158be67f8ce70336335286ad0d504b136d60178db4ac5b39c40d48e60a5e3430497848b181be22c23b7c3430d6203a4365828d0edd58ae26c95f781d24602942c6b10ee703bc3b982c09fcf01bc7f3521f88b64a127f3c511243d1dbe095876e8e53134c0a389f32bee1ca48ba8ac88edf3f9c3b756298bc6195c30a56278ade2b3ab12c4c905ae53d29dec5872779588e2c185b72c061f8a9dec5b7277a4142b10c6750511587e0ab808b008a1bf2b08c1fd2c2158763e38620ac37139487c5617834a585ab0cc037227d585e2c383bb005e1584a8187d70bf24efab0ac1fd20c142460199090ac2707f43fc56118ae241cab07c1fd007241829c3c1fd270d5836029811b00fd4f060cf8587009a4f02b05c3d92bea02022fdc72d0bf541de0fe9076ac13144c37d56078ade51a601f839922b60e72856c66921591fa63f287e928d21c4c03945b58b0e16d20b9c03902e5581601d9280ac071d243eb560187660202affc6150d9e3f7aafec68f05394a9e26980e9254d57ee3089446abf33cdcac754ff81d253faafbc333025657ba93dc33b24f557d656983968de71cf441987390f6202a430d86f29657) (q (ReplayFast.packedGroup 6 0x4a4a81fd005184a08246055005842208146284fcd895a4d027d9c19d1e9716243848f43aaae188279fc583005a06ac1de8e9ba63a3f6a74cc67708f139c62308465173539a623e850a9c27133c8024db796e22dd435c8a16973311742328b989a7f115ca5b442f8a2a12dc217850a91eb35ec6be82c705f10a0647a95c7050123d6ae488f49a7b14a423c4ccf8ada1a9265fd02708f105ee0bd907b0f112cae2ee93e120f607aa18cc3190a152c46359909696070eec69f4a5987760e2a4e5c5590b061fb491685b692db198c99f492b86764412493c4c71c2524960179502923f15a4abd491d8666464248cc4d7235d0fe626e83f8906f00d441b491789be4be2488c50f243d243e01a928292171384ad548f18ac2569a2dec50f0b7923b610193de90fb075cace45658aca424243cc6d310f904060808878812b141404a48d7807244ca456c223286d22ae1149382812f025caa448a5ab9e40fa0cad5e7032920462288810914303bc73448498a2247f2268c4d1109121f6359953090f301dca804533867614ca427c19105d52136369925e9073073414348378ad24d0c0b34835800a000ca078fda8ed300fca15934d25011d662b18fda8d8706946eb4695834258ba2fdc5fb19ce39840d68e708bf717ec0d081a31a3517ee67f81a51dd1152e2fd854b24dd17eeb168dd68a97066c0cf8ee8895f158c9dc438d8ac217ec1c6444784e61d6483744158a76462209ccfc91f9a18d47e740e38da24b9a004c0e30da2213c004412d8da25412004c009025a04e42a540e381c604e4004812d0783013c46a4139825a1ae4004c0e3078204e4004814711b90f0620a8138801304e409680e300121054257884307820dfc6b8886b11b10f0642188d3088e4e8c3e8910b0f361f041d084d700da0fe41e0810b1b6e121c90588d8895f050c09cc4af0d2a222c09680090d560dfca1f813911061434a6244af8d2a002409680e310e2222c09c883711161aac9ce87d10f823fbc34984af23da220a34ac0e3123e21c209ac45102691616220850f093a129428e925520850e8e13c83a289db143c1fb93a12b861bac3e6849d0a3904b62768585025a22522d8c06b160516162c2800901c623a4010801b025e02e442e89310262185c09785b102a104c607280a9089e4dec09845b1884a2174054861b12660d1c13f825903de22ec2d89507201223322d8c85d0026006c456807f00d6098c65f458580120dfc096889509da24c4227943f12564ac43e6939b0676052c48444ed81c6247c474412d81c6105447440e381c604b42768145112913b609680e309da053c49844ed825a04ac365834121d2143c48e44a18d9640aa20fc33f259904b620f812d01c6013c0a78916883f1ae4096c0e3029604b209cc44110f904b6096813901c6002437b86ab106e137c18180130a9e0094010853d0036053c445844f0a461f343e890dd0f8246542c2928d053a33ac7a586bc88373adc74d820b1bdd04e6071814f001204b4445888d09ae1b2c30d9225106243dc8c7887c825b051407140e784e20d7a071c0e72946038a073c1391262002407384411239039e071813912620024073841b10ba04b44958feb0f9a4134879889521ba045428684cd0d960cd496690db094a233407f83510282027c20f83f71239106e096892b126213340a1896d112904e607180e722fa00244998271066a272a096c37f1ae1039e071800901ce04b4250841b1262244c26a81392ac1106e07180e7025a13b40739291025a333c20d45a99116152e027891689db002425084d7089a52ac29144a1922224cc49684472981106e2a58545125a002431886fb0c363f5a09cc7cd21ba235a096c1470a32039c096888d1266013c48c412d81c60024096891311ae20bc3d8913d123904b6004812d10f21124a2c887c825b1da428c813881cf038c073812d0836053428c884d10ba013c0a38836883700240a394a30742247444a843f124104b609680e28273013c485412da946244a073c0e30012039c489890f09ae4d8c41890f7231e242a073c12d0272002407380e2878b229441c40e789aa463c3e681151d3243741e2809f01ce46548e888cc878b1354a55918e82730024096813901c50de67608f0104063e9209cc44729822472096c917126200241d080e306fe10fc238812d02720de41dd83c5017609f478643c580120fdc49895430f6220bc9b14379801224c4238843f0026006c588843f07ee0e841bc94db0286222a1bcc4db06fe1ebc3cd83c1070e50fc4934139887e136c1d08139078a29643cb413986fe01b442b943f124e144434e86c2825b24c400985450a7a006c2e988ab010616c40378d3c81cf24c444a8913089e0ccc7d940e3883604e4484800909da24040a186ab0d96135c22788a1106a0dfc1bc80130702006c423807f00d64e743e687d121ba1f043cd910b0dd61af436090c928a2042c30f861d0b3e16a447684a301ce038c1f784e311e223e4250869501ba04b48f344ed828e106e484800910da21d2187c6b910e904e61878009120a114448486cb0c36489441890f702724e744804139920a0024484861b0d96489441787b1106242f422884ed094e106c0958341015204e2276d04311e10c3e4848009061e21b420dc14710e90c3e48486ab0d960c0c1bf854b0042240422784d71656) (ReplayFast.packedGroup 6 0xc664ac895285c7025c18c42e185c20b8c3a644f3959613cc566487f868221fa9c6c5170536470c347850aa6ff00f40ba537b82c2056c6bd537988a64e8a9adcd311c6606ac7cf534d869e18ac9a953438a1e2b5a710c32f04a535e66bc82b11c0d381627295ac8837106c71082051c0938867108e28a6831a1c35b4cf39a0208146795317a6820a9c98b53419b3607fc6c85329840a082c1568d8ca5131b441915115a502095274ece232512348a710c41b04023802702ceb703fe3bda666cccd1c0a543c7804e05a22a08047044df387020e0c21980089bcb388474e8de50402083c6f94de59c0a08246f24e9d9c424ca41088e9ca65707348365323811e4c7685593570dc54c3e7468a01067e2842973c08f03f5384e2888e12a56b057c940529da50219ea949cabf12f94a4633f858b0d054a0e36686a10dc14a063158009284149fe308935aa4df14249d391a0a4d715443598027052a1a4292fc4e5245f1fe49175249807206dc830522fac6a43e2916d3130ba5475e8eb81fa90930fdc4245227a1724e7290fc06d13a547f623292b51fc947b6232938d1fc9479e2878738a13f0c7484f8320a3b3119422d8a96a39f1ac439b87711fe525664aa838712b1214607a88509c3b3ba40d38e1ca35f0ac4a5c519b8d56135c779919189de4e62396c43d2739180e3968602a1e304ac19990f106b5463e07f835124c9462626e879b2216473a899c635245d44162af81ab1fb5440e29b940885a30b4426450eba61e4c8c26684d3138d42f62c39080a12f42f42ea4f459f0a425c7a250c982ba057c12a5097861a3b02623cc4719d142460c682eaa0f70bbc94e500585de533a732d1dd0fa131562b7856d21f1314e0078082988f311c73c4c4f849e39fa625c5772655311e0d58dd89887120caec4c419cca002261fc28d1e5d30ee1a7926495af1b2c19a835b21a22b5c3c24c21823a0212533ca670686275a5f4c50d1de52f565ea81a9034e2fa25eacbd5035a3082616c1a32789302e0ed854b05fd2ffe23e84b7095a50a41ca803b07e12fce01c81cb29a9159e28384810906159c190832305360b1c6204b2da77e4762374c1cd02e9159e621848109060a7461f8567181611f4152930918a9159e5ff8c4b17e600c46238c4f18761ba4616819f0b0e013459685668dd31ba4620811d289930ee62086e9023a312c5f98031188e313c61d81a9006e159c39f8749278a30b40df93f2989700c46238c4f0abe1ba462084b7095a0144625811d200a30ec0d485670e8e1f2401b847f236a488c0ae83b326fe30b49eb8c4918a618cc882933ea00b3104374811d00a207448da4c4b98821ba41598c5500a200c423e803b24d60ecca6b8c47189e157c61d81a90ace1d1c62587c9185a4f5c83d4c51807650a2625cc47189e161c0cf86e900761d1c3e4873f0e9211f461d93cd17e631441cd83b307b231243238c4a98a314fc23f4c498abe067c2c385b6988f2ffc84b82b318a92f6e1d980848dd32f6c6248c4b22062f6c3748c3b046e30b40ce802d188d31263748c3b18820dbc62486e9187619d46284c57876611e2628d0050df6315a624cbdb189e42446278bdb005a06ac2b387470f92157c3748c3b1892314462985830b6e18d48994c51989e2f6c01681ab0ace1d1438986e91876401462084bb18a22fcc0228073020a0dbc0a8823d028131463748c3b189e2f6c01681ab188f159c39f874921d51ba65ed90c917b61ba405d8bf28dd32f6c6239091189e1ba432d83b3200a10b423b46e997b6311c8488c4f076600b40d385670e7e1d246208c532a4630b405d81c10b222fcc8c486e90c723142623cbdb034e00b42b380bb17e61cfc3a490051882463c62791910dd22a9632d933e8dd3313c21e8bdb005a069c2b3873f0e924014620847d18a6548c6168c570382016ca00867115420b3c5528aa90a1a311c37492eca32318cc99f8c532a4618e46168c5718a2070462d518f834e00b42b380bb17e61d1c3e4873f0e92157c9eb8c53049e1f5c6165005a00a2f6c61d9105219146262b586670ba143260608c4aa00b2f6c0168c4918824014864819903a606ec2b38c4f185a1d1c3e4910518965434899c22718a144162948c56a00b00b4319900518a2158c8828c4f0356159c3a387c918ae198433b8c531896160c9ee5105895a19cc33a852aa193315c29490c88acf31240fe8566a1932f6c0168c4903fa432488285679fb6159c2af8c55212e313a882cc4b0e7e1d248759103817a2fca875c23f046e314c9f08c2ca1932f6c25b84ad035606746278c2d0baa16449d983ea989331241578c42a17b15bc1f5509188fa4242492c3bb1249312662a8c490dba315a802c4ad0cda43aa624cc49200a310a84bc48108fa333a624cc55212e310462b837118a2158c240847d0d4a15b42bc8c4f217a312401a8c4f212e310417f8fdb03a206ec39f8bdb2c0630b285ecc41033206ac180811d17b5425e61d8c4108fa310c1059097189e06a417f82f5092a0d5c6238c4109060a841578c3f18aa0b1c85050979886082c62b8c41090211f484b8c2d03360bfc0eb82f517b600b485e8c532a461d2c3a08fdb055e155c3528c54a17b196409b86faa12f310c1058c4103820bfc0d38bdb27f20b241508c3ea1230ecc1dd926d189141ee1278c5288ff00dc23f8483011a)))) (q (q (ReplayFast.packedGroup 6 0x410c3db889716d11ede07282711e02419c5ab833b08ba3e1490787b727f61dfc27884fb0bf24c1a833c12b2989410e784899129962722784c04f0d564df44d994cb130d2ee6b168f0901ca25fc5a08fb10682419c3938135093a2e1caac913b16e925fe02792ba884310845dc95ab142625fc5254bb99772252c51c8a15284209c422e86cb06b6458c3c1861b0e4228fc065955900da28ba5dccbb909be1aac8b5827107260d846e18a090efa1a4caac90dd0dc22834362902a977345ac49d478f94724f7452245cda812283a210c93d1446288450386ab0d9610847d3861b143655641c98a168843288450c878f08ba288c30b9225105a20bc88587b10842285c23985ab0c5e3e7c94385cc8843137caac8a1b07ee410c21084a72b991e3e5108a231e021e3c7d3861b1436556450b85ab00da3e7c5dc8d308f1f3c0422e8617046608e411f92251d8239fc6b7882f100e192c3c7864d28e6176c2d090809e133c245be562d932a013c4cf448d81be134c24654abac5a576ca55562d943e2844b11d16b149152aea558b90ac072d4c0278b668f7f1efc4d855ff85f63d6aa67c14f22ca533aafcc2391cfd533ea6795db16ce49f41a095c8abb757745a992991361533e4a38a11148e28d4524911108ba28047cc928d13b616b40358f9f29ce34c28b2c14d02964594a6795dd16f62d4caed91a2a99f2e44a678bd2abb72dec1388bbea2cb287c5088a4722ca2922aecd0570c2957267c283491661570e23a8bb308a23e62823c941128a0e1c49f4473a08e11cc7cc55ada29a2da228dc3f70a3556aead58a21066a284aad5c33b06822cfa9fdc353045e08f411d823505723b047d38d6f1cfe4fec85450b586760d0459b4a5f825642d243fc04f17a520ae4d889470f7f013c4e345b58ab216d23d6c6cb14be20ac43f451b8f7e1cd43d6851aab4f07f480a86e526ae3792acec1a11bc5213e35a884ea5c756741b292e2ab3b3d6c1b68f4caaf70d0c803521d8c364872ab8c06d00d629e2971c3731f0913ce1f992e28893112426e86b10c360e84279410181660402ab4d23f1a6155861b3836b1dc5424635a9090a94f1844a5393a295bf186c56f555183124452aa4c52907d5550e3568dc39b861af2971d2e30641512619c944889db110427649cb8c6a272aa9ac03f2be90b161a182c4aa6316243104181833a0602a8dc59326814c9629b9324a69b02dc9a64a598aba29629f7c63b27dd249e25d89268a7b0e0429e5105805a4412478c02f11e1539601f94e4812b140404a550f813257fa3f4c0310fd154360d29622a24f13048934921888a24829e0c55f2781484606f9210a267160c8995507a1260fc286ad2812b0a4352a81c4191e9554062d695da9d0f3a1c82452ab830a4aac41192e903b1536e28a86b52ae1535e21584c8a4070fdc90154d58c2e19fa919d58f175914f629e854f2465533e5b38a49299709c48d14b5187020e0c5a854c586661edaa55c9c71492225c5b354a9a3425412a53c1ef274d435694090d4a40710fc90143ad88fa0eb2a52c82100fd4cd60428d30a4cb09c499a4325869e0c92871d0e31fd10c961929264a2bf43441ad84a9093a457aa4bc4a710a9441e5269106a8b310d4004544582ba057c129544385162282a1ec38715b950de19c833b1409508619a833b1429468e19d91a2929b114c4a6540f86720cd45805233a5020e0c91980088b2b1654816511d8d8a4472a04ca09070e282aa00c08d04ad4f961a7901c878f16bc1e353dd870e28ba248c3a1087e12429d2c28327494f162ba83eca77f01ec0ee53b39ffa0a6a9d8d37f04554e9e83f822aa74b183c2e38682a71304b409b40c980da112c064537d81ca3eaa99ec67d0a5219ea90ec443267947c62d69451095251da8b8c3fd0be528ce5199014955b1cbc55691f0a1c3115c824503ba95e11d2761c509063d3a0628486e0977b3d541068e169777425c1f84bb983aa175237cc6f925152b3626b8acc97633ec43e68ebf093e12748334b979d864b6a5bcc2b125412d4621d8008963f5144254938895bf113496e4a33a0c608aa4d7c3731e011d3619c84d906b64384867435d89b2436c3a680e9105a20c488590f702260304291414982922de4519835c82932e5c4d78adf163e0bc45198b5102922ee45de84d71f621f3475f91f317752b7e519927d16a126be5198b51068205245dc89af20762ef2519c14917722b7c5bc81451d0228ca56fcbb115bd4386277955095bf2c7c35890e115be48745bc93a5067228cc1a781430da20c7c4d7828b04ca03a48b8521da43a2c7a870cb1f02922ee49be8b79028a4384519537da74a56e4519521d972e05245dc90e1a012052c4d74b97828a28ca566cebf01cf4384073435d96a20c9c1ae4149829228cc566814f16f105260a48b9716f13b0e138921c92b309c4761435da74a28cc1ae814717710d769d38b1f219e1b1419c895916a24e94519937d0fb21e1c1ae8265069e407456f537da74e2c7c86784ef26fa2ef29d3c95916a22ec69d28a33274e4ebc5d853a7a74a28cc5cb8bb9028626bc26c844f0a461f643c3948b292a2b7a9d2cbbd159a1ae45dc53a38c224052740c6b917792e5e0a38a33159b2b341388265177604dc8be814d025a2e5c5de89af28f62d42566cbbd2bd605344d74959a2d62ef23a6ce8121b5) (q (ReplayFast.packedGroup 6 0x12541718ccd0f7e00f4a2b42e384fa3c040a7849512423e9464e8c9b05c6057cac486d12212142c18f868b012e46642e08aee92430834719803d06f921b60148343014e04b4436490b8da20c82436c27d1e02099409b47bf993632741a582e30f7e44243ab92888f7f333409b42e3848e0924171846b25a90d1e7d28f011d820de43c4875b0e860d1c7199215007a34c404e80bb0e3302346b74347895e422a053c34300520d1c053901f03de0c0c38c8fa51936327482b86d122124b94309850b0d16026420195592a521a9238cc2751e023b040fe81990bea1e24115906b0eca09cc32186391f3e3e9c0e7825126bd0d1e64d8c9d068e0d2c80f92348e2f0acc6e04347829a0d1a223cfa71cfe17647a54421924224fa1a3c3552bfd0d0e1a38343005210840a19179028a4ebc05880ad088e1c5c9d7834d057218cc0cc827d030a3c0473f87190f7e0ecc2e58f9f0b0e41bc3a887c9189216dc719855d0ff31fe47c747bf88e23e641328ad88e3309f4a44853d27ca07bc89186d30c524a043048aca8e2f0c047ad442188420d0a296c3b308e110860a181452bfd0d1e1a18029068e4ebc210434780520d0c0538421069e02dc0f78ffd213d0d0e014852d06860d1c38b834b10d91c5e1a383432276410c2d3c0ef0d623eaa1a3c3430b4e3c0450f82652bf627ba1a1c5a71e020d1c7c2814b0e2e0d0c94687bf22ca3c240358e7f1a62063c8da4343868644ea38bc14b0b4e3c0451a89470e2e4a3452489db0e32527c784806b148239fc69892d7031e01fa38bc14b128e4acc1a385a705fa4e3c38b901f011a027401b92d71a6201b451547179e0235bc05d8d31006e06fc1be82528b4f09fc2d3871710db3e1419d90428e2f18cc181823b047a08bc11a8d6f1f4e3b0473f808b0bba16240f6875f0f96188420c8f990cde511a2d3c27f02a209f413c825f143e276c52489ef0d560d843c087c102ca4574719925f148114b601485a71e0221b40a888c5121614b47c2871705e63d6a296cf01118a066401480a703de3b04210841703fa0c0c5948d6f04a209347d38e7f0bba50442c495990eb61f2c38295312a4618fc2964b299e02231405f80bb0a59242e5238271143d23169328b8f04de2a02436c0e3014d169e05385a7203d1c5e19d8343161d169e053827703de3b04210841703fa0c0c11d823d046a35bc7d394af1cfe022c97585890a12013438b875b064602ac382828b1142060a296cf991a6201f423c40a79936327491a40298052051c014890b014e0d447c28143028a53cc07f8141015a02c4223852d001232747ad833511b62d4c5ac8b67088a527c7cc8b5f08e24b5c2718493231e0f2406982cd1f8d14b619a898c888f0ae43198b7b170611147cc84710a5a3c042d38199030a172c73f8f9f0b0e111c0fe809d007a4efa2d3c99b150201ac69883e500fe3e7c01c90068a5b09f413c90e6814f00a448591630b4e503c7c2813f1ade169c5dc8f010c6609ac05f80bb1f3234c401b919d014e02042388187082e18ac73f8fa704ae3d2c85585d91f49029e5dc8f011b8202ec69880370b4e503c05f8f9904d618cc64d8c9d076640641ec83e51f1e35c47cf837b006621b405386c5267648f2053d0cf2b6223145948b270a5a035c05380a3256d467653495b714e9169e0a285a6a2c7050c0144bb984fa09fc0a1919c8e331c640428d3100d62ee2873ca81133601ac69895a31dc942d601b94d8a11748546984acb82d608aa38cc08512b61edc69847178bba1c6438b870520f24f240f58199155b07f4144497fab1a3e7a485c029028e242a22ad3ab174211545d9490b884200a40a2814329e657fa436c98d22d6271a2d3cb3d161e44444cd442188ea3e642108bbf088a2f1a210c4751f321174ae143ad87862f4a014c421075a439c8b180290b4e45140a6886d12fe242c5568acb112e2d5a565c8972c6e2d72556cb9d169a2e94a5084a52bc5242e2358f99155a115c85a890b16ad2ab68a28b4d0676242e095890a92ff039495e486da28a053495d812b0666242c490886d137a2ab44da486d809e21b44d64921aa7226aa485d14508d618ac7cc852b096210e404f908b01824cc469848b1932601bc4a845a7a28a0534b1680e512fe2dfc5a08b751242115c2358f98805345140a680291595168e90f893f00de24d2014c14d057245149fd93dd00da34c4042827d030a3c0473f8265005228e4458890b148900a60cc8f5b03ae072c7cf8e330b46169c837874b0e82059c7ed8f8f00524c5490053fb9296528c49d53dd945e45ac504520f9282115c49f4acb857218cc49e8a19140e285c365920f08ae01b40cc827d030a3e646988f01144639fc23586ab14360fdc1d08acb0b12111c9bec1fd2429487e035921ea2c7458c87352bb9322013c4c3492196fe2dd44908b86a41f0214ab88d30a2c70534aff50e7a2c653ecb0190e720854596aa98aa6a2c7287c52494a3142144ee590804f1661410e5bd804f172124861d08920a00f06a471943ad829e0eb4b01812b0296576c1a086cb200e57221d6c42104fe3c045088a351492052c1d6928d14020cfc97143ad928e32744ed806b1a623d6c9718085067e2804784949f1cfe290416b84e307593c260d1819b03423e7cab48e32977301b454547b780de269a210d165299e52ac2108bb91e12) (ReplayFast.packedGroup 6 0xde41a183b307ca1d947cf8d6f0c864ef4223ce7f00aa2fcc7ad43439f4a11e42388417068635bc5e68633039e0df432d8055088d079e78080471c66079c0d4819b1eb63e7c73f93f9079f0b246c3437d806e50120f3cfa51e0238cc10680470052079c1d983cf1f3219142988f8f273e1a0c1be845b15c50df67d28e331e02079c1d98f9904560df43dfc0bf1add0df6780820d1f3214c47c7939f1f3e116c899837c8a63101c41b43cf876608342b183d907ca3e3c7cf81670c861d1c38587c90b6e14c42fe41e79f4a3c04719820d03ce3e6432283cf0d061e4622d8e70879f158c9cf8f8f02ce101c3fb874683cf3e947808e33006e146423c8471082e2f34319820d273e196c7c78fa702ce176439f87c72a6239fc02a95b4808f011c01e81e704460f3c0cc9060879f34c47d288ad1f3e088c01e94bb013a3b0404685db1ade0f3c3c88e7f2c2e1fe23c8c223007a06cc83043cf85fe06cc85e8e7e83cf011c01e8d3100523c040f38199035a05d47cf41e783ce07f41bc94472645079e7808d310a32079c0258f011a620f3c1d9935d0ecb3e947cf85591e02190c01e808d013a087476085db0d8e39fc1278fa70cf64f5c2c184750fc6105cb0e46c78b0e16dc3e49598879f3c04698935d26e211e20f3cf011a623e940258f011a624d7428c8d3103ce0f841e794e51f1e158401e8aa51f4e1b1c73f81b92ad51b1e2ec86390dfe548a144c7db0bf9079e9ae8571007a11e42388aa50c66105c7d385d903ce39fc0dc8cea83cf548caab9530808f34c47d280291c66158c0238f01034e083425787470f92079c1d980bb1ade1b1c7cf864327ae312414446c7809608340d380bb1ade14645528fa70c724172342d5230633090c73f41e79a6200a4023851903ce0c648438478863300a47198f01034e3e9410681e70a3211e4319865b20ba3e9a0f3cf01009703047cc40479c6634c47d28319040e3b04023819d0095011e7d28e330632081c76082331f4e097c2b18d31005a146402383b303ce3e64a5d803f1b823e3c3428f9f10da1f943f4878d008a55941c44685a97600fc7c783b304663e9c33a8475082e1764118822d1ade39fc7d98709123e1d2a0f3c2071d8208c405e8d6e809708b473f40479f4a08cc7d385d90ac600b40a985191932079c7cc94bb08f200fc33a8dc11f1e3e7c1bd87650776160c3f187e50fd214d43c6804700960acc1c586af0d8e0a9c266868483cf08cc0f38f8f0e8b00fca5d41e783ce3e9c7d28637087a101c5438b9b0fea19e218cce330ac634c428c83191f321e4425787450e7e1d1ca72803f0f8e1f247cf94bb1d821efc1d9886d1f4e25b46b787df2bf11efe7cc851908f211c43198663082e3ffc7d347919c6634c464d8c9d03324d6c0ce86751cfe3d6c23a84790b22566c49383a509920b5c20a93808e8b3e3c1bd8f990ac634c4016851902ce1cfc3a287470e261f243b284790766243c3c8809b05fe1fd47cf886d1f4e25b41198d6f0f7e3b02436c63527a91fd60e98f5a8f233e3c7cc85191a62158c0b387470f921d9423c83b329761e4476047bf808a587c03980d71b811e4648792b10fb21c940b3873f20d6097c3c88e7f046e4f7c6b747918fbe031a3b2c6330cea198c7cf8fa707764f5218cce331a62326c64e843d0eca3e3c01f831903324d6c0ce96270ade0f6c1e58e7f1eb6518c2c889271f8e0b5c2e794f504f231aa18cc03f0ac634c425787470e16116c23294bb063217fa3b2ce330ac634c41dc840711e220dc3c8819d0fea39fc9f882391f4d11ce0e39084844b066467541738aee08940b943c58caa4cfa1cac96d047235bc73f819f0fbe1cfc0b3437d84963e9a1a3c1fd21890d0e01c805126de073c04143198bb63b02096cf991f4a1a0c203812c83d315d456741e7877a0ee47cf812dac4e3e3a083c6150bd23332053c2c905ed00a61a1814d0052029c0969145010a34c408381e71e020d1c17f81e9115633340a680851a620d1c1be803f2a523e3c0a78319293255c21a3c1a7035a38cc7ad932b1f3d07a67d28f0106060bfc490834683cf05348a280851a62097c13f94470cde19a49188f99028e3e7c1ca83bd1f1e079c455935a83cf0c6454789d32bd629e2083c14d228a0214698830304f207bc7808ec1020e079c0d388ab1c65079e0fe81e70e7e03047cc82290cce38cc8828f9e83cf1d2483592eb03ce07a46b780050a6217740bf8289989e3e9a083cec11e0207f40a69145010a34c431983031f4a08ac3c4809920e21d6c8358f8f20ca1d944788f9908d621b40a680851a62326c64e80bb04e635bc0a385250b4602e46e0952900ba016418c84c9020e1a9c7d5412d825a053c1448f071e0104b664d8c9d0f7e511c096955920ae0b8e368952c825b511c780814d010a34c409681a7034206b47198e7f1f3e15dc895412d829a02146988473288e3c040f78ec103fa0c0c1e286d122124b945ec868b11563fd41718581025a1cfa436c1ad27623e7a3dfc1ef060609dc1138ec103fa053464d8c9d1f4a1e243ad87430f7e139c1118e330136370401887591b0e3d6ca8e82f726b60b34a5247bf83fa021469882231c6612bc2ea935a85c738cc0b395811f1d04b664d8c9d0a16105c83587c725d635bc21884291f4e3e642ee863f0c41029e1a18029014e09f40a7812d10da))) (q (ReplayFast.packedGroup 6 0x20660298818985b40046164ccb90fa583498948038bbe200c6fd4cc3a052164c3184c999d563d541038e169733118c5cc4c8b9cd6344c0ce8e1698d70c0ca884c4f9c5e081c75e4c47950e01b44aa4bb997723e241de8d2497730edc1dc8d289737115c22d8a8a95632ac47cd4b2999ae34ac1038cf695c705848014acf959e39aa48fc91f1f252b667598e25040e3e0a567c19f1c2d2b2e985814092432484623490f921e39ea558ce2b040e3ae2490c921033e069466b4aa59aa2081c6ac49219c5634a40ce8e78923f3adc1038e28921f37641038e5c8bd71b3494385ea91330eec9e04837a05254b2401c19d1a011fe605e8d608fef047c08b84c882e7056c0b947f59e7a38a41538dba8fb7145cad947c7a3f20502098c95d02622a722b2d0650ac90f3e1e78d27017e330a3dfc03927e51d9605c8ccb0eb3016405c4719827e054238bc469001246aa342cc971916121c6024683a0d6565a325d0012a4518567a981ad1a25180e1068f9a8687015401b83428bff17fc66b81ad1c5517fe0d481a71a51177e55881a7033633a2298c5830b1239e2223c2c921410e661d983988833025c28543cf818202ec6b443958b123d0c9f0431982be0fcc9ab41e7806e58320e1c569006a067402483b929c64f220bfc3bd2a190006000817e82e715ec940412d80a2020a044c19b041a158c9f887ef0fe61d243a193c900021d62025c05503860df2023c3d720e100a601480470096022409681731c6504b664e8c9b0112089c0258037013a079c7cf8091011a52ec760812d1f320c6432b87912206481c81643198abe3e646b78fa70c7610642ee8fff0ffa1f9c18c81992b4604747ad43198b063d2c2db8e7f076606f46c241e78cd215aca87412d8112089c0258037013a02346b7809129763b0412f85f50a32326c64e843d0cde079c223812d08f211d47cf85570ae633941d994af1f523e3c30b8239006a39fc2c393bd20a2192c3a5875110061e343e485bb05660e2c17385b881134bfc0444107882e14b2044c04b01123e647808037020e027404687be820f012c0448f991c663c040fe82211d82041c7cf864703520e542f183cf07660c647c7837f285615d42038e7f02ba165c44c915a880f06a41fdc55f0b0e31243f187e50e921d040bf80011fb50f3e0d496051f1e0edc18c43959f3e157c78081a91f323e9c340879107664f5c3f187e520d61d049ec80031fb5041e1108ec103fa4e7c7c781071f4e19441ca819927210e563c883b3273e0c647c74107806e326c64e810707660f4c1f383190332066c7ad8e7f2b3e5834264431988b620da083c037020e06640cd808300aa39fa083d3030e7e1d248359597215239fc6b781c328bd02267198f01006e17d428c843d020e3e7c0d483cf0bae02747608ccd01120c647d38655248a11e467283b307290f3e28c81071f3e06a421e85f503fa088476083191f4e195499f84791ade0ecc1ec808b072b3e3c981890f106e1cfc28692b120d61f3c0f587a30bbe104218cc1071f3e157c0d4831907660f649eb8f8f0fca1d049814319820e3e7c31e81a908e2581420b8f8f1ffe40d498141078cce58c2025cc9b193a012c1138107007a22ac4568577033206cc7cf96291f4e04b47cc863b1f4e39fc01e9089013a3b0404685dd2a0635ba096c2270cde543c04e41079c66041c7cf855f26b604b47cc8d310096089c64d8c9d2b124e5418c83ed007e15d43b4923d074e468218cc3bd0a321e440f48b990cae3e3c7d385830b6e1f943c6845b1b69041e083804a825b38cc025866f025a15cc38b8fa8825b089c64d8c9d2bb1041e1138c9b193a415c856404ba5fe34c4780804b1a623c047198519020e3e7c09683b3063244140fe8ccd272a175cac4808f0bd21dd40078dc11b0e0acc7ad8fa9214215cc34582c9059a1854896928129910c662af81a70e8e1f2405d93d71ade0f147d3412d9c66157c6988f01034e11e432a8fa703d23e3cac693d70fc61f943a4874102ce02ec66686851add041e7198f010ad6199c09681fd020d04b6a728f8f0ad214643338479076610f40d385f52772243c41b873f0a1a4ac43a4906b0f9e02ec3d18d6f08220f141fd8fa727b2548c18c8ec0808f00a4023812d22f600dc7d28c9b193a38cc1ca8199080e3e7c0cf8f5b1cfe5834a26805502460f3ca7a44078a3238cc2238f99033200dca5d8ec1040e158c2ed939f1f1e00d420385310766180c1c44531a73e3e3c203803729763b042ed879128be18cc32e8d6f0bfe414c7d34447833200dc64d8c9d03ce3e7c0cf8f5b1cfe5834a2680550246020ca7a83d105af0b5c26443959f4a00dca5d8ec1040e14641ca8f99088e0bfc13c91d8888f07447ad4395806e52ec76082070ac6176c0f38f9f088e0ecc1ec8f8f072a059c7d387470f9221b2223c1e71f3e00dca5d8ec108f2198c7d38583088e517c0418d6f00aa420473f4447806e52ec76081bd050639fc04e90810e31079e33a9630825b011c0148f0103ce04b491f8f9f0346111a1a1d60d01060f441f19624825b3e94780851906863e64322803721123b041bc85db025a0ecc2988f9f0d06156436391d9036e39fa298cf991f4a4e7c0e78f8f23b2101c33f844f0c562a42096c51906863e643c88683025a073c2308a8686873c0401b8fa5276a3e3c2b090891d82) (q (ReplayFast.packedGroup 6 0x4a1c23d8511253619ec21e862b0a3626e2098c0c50dee18443738285274e07940af95e90d8a052c07181310d461ae417e80e509b2117c095831586824164971831521f9117e5ab936f14ed0c5639a82a306290bf6362923905fa21744ae908b136a04ac93784692342116c28789ab2006189c88c84d5223e19ec41487d08263031437b86110dce0a149d3815f2bd21b34362814b01c64c244bd86a50a6e4a1c94d867b087a185c31582450d7204c43ee806505fa03948de83098a1e14340a442fda472422c4de8499136906be0a582fc818b052c07180c505ea0bbc0a781af061228544a5911114090c261848459128e44447f944598d961aac20f9111042627ec8988ced276e27e220fc9410a1e107a184ca131422282c49d89f5211a3f847328a08835f06bc184910d1fe63a349c2928486133de45d889c91006084a0d7c1af221a4c147f941af835e4b2410941af89ae3afc3e88bb10f82135c84694bf2b1503160a787310296038c1848a111492291c4a38a3513b61b2c355826f0b5a137c035845d0d82455c409881b065e43743a9872104ee48940d7861702f2096c04f80c486131cc40a580e30612217c4e791d913be27744ea886310c2219436586ab273a135c287845f19da4bb496687cd0ffe274c2d085a527a209dc86e8443244a275c30b8beb0c3218f431a83a51a821a5c3e185e113b21d2c23e84e325ae41bc16a95251ccd0c261aa8795142a28e4525894b1fd21b2c22c850f26de09bc26c92eb0f9a128c25489af013e437422192cd06121bac51f90df0ef51e563ca8b61878628da3cac4650b5a1e544a08a738a1e5782398c14f0296038c3988a7322ca052c071873114e62d8488b89c696c3052c071873124a229ce1aa8a7316c22ec45544b6186aa29cc5d8937094e729cc5d889c9271e2f0a539cbb125324402398c355221a1cc44a78a770d5603941fc90b914de1a4c8ad886b14e51cc65b08b690e6226425b0c77916c142e626b8b610d7a42e475f4ff3a27628023bcc6ab0ef1293e5278ff282631ae4098500d81ca11146fa945d0e4e126c089413381ca51448068132883f135c4a089390d56116c20f5251921a20aa91cc9910d7224ea8e7cb01232f48e4afb510d96ce526c508473181ca136403587311fc91e567f287790fa212a43ca4b6187862d52539ca7329d22d827bcca15132240245824f49a39e4942763c5c11fe619ec3b88f789ccb138c73247738d620a343b94e159d8e3d223bcc4d70b5a465c75f43158ef20c52486d05901ca243258fcfe5221a2c7a667c415199d33c667893a91c2a5672678d3a919c6066c67853a99a1638547045165a2ca276a9c7c0e526dd4dc61e18a96a6df143c22d9296a2030f0c4d94af395e61f4279dce25054e3cea48bc0e9122e440439d50d389b2039439890d298a7408c6298124a6bb147c3e6935d1f6248dc582535d942a44d4502535ba4122ae2629c01718a54d2e91b8212a68f24ec4358a14a67755847ad532ba3421b921e3c06f078d2abe2308aaea6533ed41838ed0a62f18d478c531580d6331a981cffd05394bc69918ccca5d701ac13791fca58b11a41f64f79905a507a22fc45f0b564bb24f8c45b229d26be1b789ae8887110c4f8464b888a3de20bfc63b02fd06860d0864a985b068c6164343837e0d0a1fdc19f07f53e2601d960a880f07fc203435d86720d72300c19d0c01115622a8f88a57b120c285486d8ab221b293fc27924fd1a5612f86948f7f06dc3df41e783a2079a493c4c1124d14f62a9853ca1ab511486a48a596a22292947d329262d40161a49004a4d7153c935469582f21a52931c0b70012498a36ac6d5251d24ae19d892aa26b44d48ca52bba4fa2cc295bc33f06822802959d2810cf942fe2278b7692571df4495904d21ba13c427790bea53f057c94f8140a51b01b4905526586620d6a91ec18903b9453e287914ea43f118422d8b6aa40f1f443cd910b2415044603680e501be4bc40884bbb898612cc5dd486790ce0d82900d17927653de60548df50e3a3de28c3c26b230d384e3498e12a3ff067c678519d912e28c28c8c06d2a4145ee26e806d08ae471a8b1c59f115d457613e8300a2934fac29950378c3644ca029c05300ae40da899c4df0d56484434e91908f5b04ac3d6512b930646544b9511b809e052288bc0e5294201ac7d8849d2235439e29c9346a18b27441a08a6c8a6714cc862508ba116252a862d3e313ed42f6231806d1a31422e1a08990a11305a440b5051a0a22722843c4511be941864fa93631409169e2d38212a0a71144ab742d185a60b42828c949009e26ca821c511082140d69b191171fdd401eb16893ca00701ac03789aaa00347fc4ae4fb3a0ae1552693cbb91a4d0b5e04c934a85ab0b5416b4f3d96f63cf4229844116d929660178a589f57111422d8b829f5308847724f8997462eac5df843f178d349e7c88d2707763e1a7c1d1a10d223fd222ad3a908a93d2e1c0838328b13d0e21480969dcb023c7724f3d96e210fc5c14f0986060a72401c4d90edd177e40185df1cc53ace540845b14f539c61f280848c2b18547714db5823a4b122ffc5ff1bf634040d58ef88ff30f3c3fc8d008fbf06e41f28039296118168a493ee8c03081c3ef452f8c0214bc3024d85898e561a692cd6d040635623fcc7f91ded1f7e3ef873f095d) (ReplayFast.packedGroup 6 0x4f2c2cb8cb727da30e42af8181106a2fbcaae93db18462fec65a83270c8e30b22d2c9a50a06582437044ff89ca4d12251c5291d3112665578f3c88bf286435c8b7e8847135c6e1441f8412353a17ec4d7089a2b7c84a42c5977a3b8a13bc6dd2c3506be88089c882d35444892829881ab108ca0640c58a0e140c98991a0815f031406a86f9028a02ba071d1a126c102be06a80c5029606bc0b489c7149247cc13b80e306922f4c5b394a10d960d0482c86a7093a04d439e8bc910661bbc30b8717126224bc032806b154e06148f1956d05d602bc8444169818a03541a495e70296038c8f981af058a107c44a8a4b142a13642328fe50d961f343e8879b221628e42218a3f05fa277c805818508be05ac0b4873109fe401417582951012356a22fc0c52516117c36b8d7c88bf031413b956d00ca41ec2cf8185112a0d2408980e11e6e0bac5178ffb09fd0bf67f287d90e4a1194035924e858b031406a83492bce052c071827723e606bc16280e505fa2da4474845f1fca402c0c287cd209a04544088b5d093205ac0b48731094613fc80287010b4a410227fc5152bce131c35a86b31cda15541fe92bc8947418c11486e489332d5c287956d00ca434a17ed2a51762143c5e142c593922ec44c841af81aa052c07182fd018a0d2413b91f30932222c4a38a11148e1aac26f86cb072628ac0d78185146a527c52084a3105a12849128a3b0c2e0e948f182550bc202d439b41af948e276c035826f29da0b1467f923f035d12660a580e305fa20ac94c910c85fb1ae406a80c523e60d545b082fd01aa126426b80e31d7e1f443e0910b09fd1cde0f981850692031480595e704ee3fec57187310dca52b410f90052ada01ec93547318d9a468435a900489ff1aac0c28349018a402caf3827725421b04a5a86930b3e038483d8e6d212205ac01282951fea4caa251c7c1276e1af217ec0d5018a052c35c91f312921aac17e917722621a4c4a2915b127d12660a586b9018a03541a495e701c609dc8f9835509322d8435584d71d7e1f343e890dd0f821cc44e788650d961284435922513ae0e4c36089d90c2e274c2cf86350b4a52b47b94499926a1de44a4445989ca421497482872c350b162d68f6881ab053c16280d508b205145024459828a0b1406a8a0101aa0b140a5893901c627d426f80c508b245bc37b8611065e1b9c92394bc88b324e4435845913fd0b160a7814b01c60354162841f028a444450a441f828a252a162c145058a052c07180d5094603141aa841f16c245bc37b8611065e1b9c923918a883f4dcc7f287cd0fa243743e0919523662824349915b09fd0b160a580e301aa05144a3893b0d96107a06ac14b0e6e0354071814f025e2c0424c929912f9035639b812f029609dc07180d5029e1262099d27d132103560a7812f261e430c26f80d5026604ac8e740d58d5a03bc062904524fa0b143e0910b01aa29d239bc12f02961ae439b898109b22c9428780e326b91cde0a5812f01c649f480492388e6b13bcabd473189be297230cc7910c311cb68278a708e2f0394807461997322eac22b8bbe8b4b467c2d0c09b2a31146e083862089ff4d1c50744a988b6118451240dd809e25da06bc0dd01ae1c0a251d111142112665b392bb1491102652f940c880b0fcc013831f052e13ca1b2d35119b61f1a18ad0c122410a1604292d729b106be6cc82ad1bf103160a280c4821b3b841858ea0818b0314af486f70c221b9c36282850296038c08682f505de053c35181af062a28445248947110e222c50086ab256e3b1c8d043158d260bf418a8a15147228147f086b1067e293a18ac4d90d2610120d7c10d029e0bbc0a580e3035e3a341b2831516ce3d24598431581c6052c06286f70c2257a437386cd021a0bbc0a782f50d4606bc1b28e8d0d8a0a143558315260a416446388c90e7a468441992d2862b236c46e831486cb263479c89c6835f031437b86110dce043417a86a305de57a436680e3035e136435c836520b21dbc8268b250f9a3f821b2c8e711d20c568d085c1115d06be08682ef0296038c35c898121161dcc4c8410d818a57a437b86110dce1a4c36686cf050a052c0a7810d035e29244a38a3513b6221c445831514821a8c8d09291115e10f403584df110e167c38b92af1456206c40e903921663cdca28431581be123486092be835f052c062814f021a57a437b86110dce1a4c3668285035e4e9c0af836505fa0c54351840913be28e444a806b08b63f848d087d90e4a030c95a809f2b09102634982fd09b2101636286ab0d7a4e6440e861721ee1cb433f43158dce1a4c4bd86a50a6e4a1c94d867b087a185c8cd91eb14890bf64a594c3128104c62878ef2821b0314af486f70c221b9c34986cd050a052c07193a702be07941b2813105fa039408686a3080a0c545538bc1126201ac1a090592342403439b92911792442c2349232862b04ac36284df062910160728b6714ea237435584df28a21c3440f91630d7d043607290eb080a10245538bcf178201ac06f851102191026095890d068257bc54f440596be2d4c8c28b6685fb184437393a702be1a4c36686cf0d8a26344e389b110ae0d0409582fd0d46468494888af1362256c2cf87171ce2589c4d387b709b634dc5f38d33255e102420284fe85fb263409588570c221b9c35289bf0a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d24a1f8aeb0a2a11dc17fc6d1248107de09b86b9117622e40878641029625bc57284d901ca143c22d935b254a4a5c1a48ac905fe1b440c2827b05de1b54190906903ee48bc955907b18aa2c4223bcac9282e2b9215bc145092a0adc3b98757028611da3b9c2b70a2e043c320847d026e050ca798967089e1dcc4b0896f09ae4e743e887c10da24a8492091e08ee70adc0a18145092a528c4b7447792be1cc44b042b7828a04dc26c810f0c82125415b86ab0eae11dc19a8339155653cc560844f0a461f443e0879b22163fbc94686930ee511de15b84950eae1aac09b84d9021e1904a8a924706b63fbc34994a308ee2aac07f94f306a22b040a0809f20aa1dce8ad8abc8eaf1b4428b810f0c8211f41a786d5064207dc9208493096a050405b8402856f1d5c5648495021e190436887730a2e043c320847d288204dc5728fe10fb21c943e8910b08b61364082810f0c8214646b88add242a01b48c892052092526455c847908e2109c21482b68ee7145c23e92408eaf125419a8137064e438c572469f89ae3772277d24720e9043e3ab8495026e1334286851f0f9a1f3c3d18773021e1ae419d90d9254a408430b809f15921a7c572845b09a1043e087814309dd1dce0878143026e1334286851f0fa21f043498773254227ca3bcc34b109e44b23b9c137099a143428f87cf0b761a4c24487cd0eae125419d90d92042185c04f869f826e1ae4266850d0a3e1f34073939b15ee2bac57288a328791346a97901481cf133428680e70a3d043e09b84cd0a1a147c3e887c1021e1a7c4af84d112dd1a7e0878137254e350455c410f821e04dc3ab84951a8254f4564410f8ee653cc09b84cd0a1a147c3e887c1021e1de409b84cd0a1a147c3e8910b01be350490c810a821f04dc3bd810f1a822baa087c3b322f2027c09b844f026e451c30f861d099a143428f87d122161f3c2dd87cd022a037c6a091eb0916043c08588b70d321a7c01794970f891dee87681368ef3104c4b74773826e13bc35c896f026e1dbe26692d08eaf12141aa8c1089df27cc3559177026f04dc277473781ca0cec4f047318d960c9c86744ef8e621254277873715891d4e19a8fb122d91cc60a5896b09de2b140a289ef23265282277caf509de1cc40a1896a8e632bd4398875313dd13be27789ee8ea71d4c0828145092a0d3c17d86d1063e137c55a86ad0672512423b8f61122e0ab43ab8e188ea7051424a8af529e61cdc56280ff06a20504056814312d61b5420187530c81100e3688517080639a23a9c6ab25e62b8239bd4a315e91cc657a84ef809e2b82189c4f109de0c4a37cc44f09b24b7484a4647a5ae424c7e346418c8204dc57646418c8227b43238737156645e404f814312d213643988495116622d49d78ae7089e148c3e687d10fb2045482992dd0f821c9430e861f0df2066457892a10d561b0434d86970a6a1f8c0a492030b6d1cde32089ed028625a426c8731092a191c07486b106720d7427786c50a3e441c3e647318c8205144f646478c8e2b0a38bc3090a3d191e32089ed0c8e051424a4647866a191a37cc2ff29324a8a323c64712d23fdc3c290f71fc2052233cc77d0f0a045487b93c28c8f19040a189ec8c831ae4578458184be16042cb463b841e080c755454586f208041078eda88ef03a415882a5258e4be21dad5af076a395c1048df6876b08141088eda86d323cc30d890286230c841639288800b001418882f101ee0da4427431188ee0ed418883a70a8615142a085472356001435a85370c8218ec33191b68c831ad432b91b68c774a0433c44778a86001418883a7076a15142a0854723561ad433091b6876b0ed4002822722050ed623e84e501ee0c444d296090a061b8a175cd49033a3a3a174c63b0c6e3934745819d1a8909de1938f5a8303553c7968fd70c8e3f3a002c6b50a86150407b84e508fa001492f818103220bac1748277134a4c4c60583b5062e475a1dac4e51bca07a424942778d6a03dc23e84e503220ba417594db0a2630c413b82ff181617042e18adb08ee32d41a486fa84ef309c6068317215506060c882f305e2001492f84e503020ed413b8641185e4fb41ef84928c83001492f82f105e606041da851309fe0bfc6069423011e4c0437d4277a4be190417f942303d209da320ce05185d0ed62818513184e1b8c17f86fb023a2f5a002d14b000a02bc35a85470a8614dc27f8181097a140c3719609076a1be41648641015e582427285470a8a150c2a084ff235647da37cc2f3274e03dc35a819105da034c2a3808f0a8a009c25e82472aea01d425e85470a8a009c7029574876b1ad407b83b503220ba21dac191030202bc00285030dc6582435a85470a8a150c2a080f709ca0bac1da85c123564ec418b8c52876b1ad40c080af000a140c3719609097a0ed2320d2810b390606272847d01ee13fc0c045a58b4a3c5478f86371e4116962d286410c763c9a2d2d3171e2d165e727863f0c8a3f4a2c0c63d0c8e3f2a002c2290c2202bc27f80f709ca11f411080052c36169494a40058c2213fc07b84e5020a11f436e8005030326945694005844207f42c082b9193a30ac6398c59030232f42ee85970b2230e40cd906f21021d2c3a78bfb0e8241e438993db02ce07ac5f78caf0006001494a83b300e5165e25e86b5236d06066398c2b0b02) (ReplayFast.packedGroup 6 0x11d40b28cb48457307460f850a82cb06540b28445089e2efa0cac45108ba11945d94165978e116c5da4023a3d2498a00fc611021d004e0b28013120e004c0b2822b04a6211400f886b11ed007e0b2801304a62114115801f08ee456c475401f82ca004c04e88cf04561a4c146801f0d7221ca00fc00900260594129822b09ae15442a6815f0046004400f815d0a7e1aac36592a12732204c30b90dd0dda0cbc0ca94f304aa0c0413e8368851b1a4c009816504a6211411584d702be058445f82fb29720a347518813149a4bec1838f2e84a7050c009816510e61ae41154165813a094c12f816484a70bb447386ab002608ac19282ef06b2043c196810502b6058421186932b8e457412942ed84560bbc26c832706260d9c44b815d02c2528c36583351122434407f86a706a20bb21b3d4a311950d66192815f02b618441ac42ef86ce0bbc448814310b50bbe1b394a3013a0bbc437436786ce08ac04e86b911cd0d9e199822b064a24ac0af815b06b60d7c194825f06c74c84087435984f202621a4c0f705d90c9611580130a32056c0b086fb1b0d0bc636e802885df050c41f42bb92b23afa115c01305de0aec0a38873045623ba177c16505760bbc0a3825f05e2224404e948310dd0bc60b2825f05e202747f8914d11cd0c3e19391a285e30aec0a6885b009e212a13ac275021d0bbe0af816105760cbc18e801305de233c1a0814710e50bbe0af8161065e0c7419d8335028e21ba15dc0090026008c00888fd05760cec19c8335110e231c46d80ff0da20c9215dc01311fa059412f82bb064e027446d42bb85de0d643be90dd05750bbe36286cb17b2236a15dd20d125d094e0ad81611dbe37ec1548efe8457013c483416582b6057c04c81650dba4dea0b2c15b02c2361a04cc22b1bca043a009c09902be056c0b2825f06d60d8c0094165815e043c0af815b1bca33340ad816106ce0dfa04ec6d117b1026604c815f015e043c0ad809d04fe379204ec011003e4c0204cc15f02c20c74057810f013a02640b28209040a50d4057810f02be056c6f283b506e2387a0b2c0af021e057c0ad816104a6379c1058165061e3a4a129c8e102be056c0ae85470a7e0a846f48ded1ba60aec45e82ef1136239c2e785ad1be102660af8161063a2384057810f02b6057404c945304a64324216841b029e119446d40998132057c0b0831d015e043c0ad801102ba006413d889b02ca38946ec82bb117a579c178883f00fe01ac66b409982be058418e80af021e056c7528e0d01320594187c27b11350276057810f02be056c0b0832b013a0c3c1a48e0d040e3a9c7a2837106ff1b741404349861e02bc087832b061a3d341b88f84861f02bc087832b02be058475583711e890276057810f0656057c0ad8161013a4a3c6f5409d82be056c04c830d1bfa07fc712409982b6058489c40258132043a010d01d021d006e3c0910b0efa437482691a722e6460a009c0af021e388c99d82051d6100260098009013a009418780208013009400d837f287e3104004814511a2211c8888756813b009404e8147028a240204ec01b06fe50fc6208021013a215c46e9299111502760128021029e5752012cc410042009404e88dd028e23540278870813b528c01040259882006c1bf80250d2602741a483811ae2234a1c0c021004a1a4c26b9536869300849aa8af307f1027600d837f287e310401094a31085009600d837f092d008600d837f004224c40a78909188250fc0a388e910ba225c44a40218036002428a837f004a154c0108c41287e23a442e84d9013a242419388970626225446694c701fe1b1419a90d1100a1a9c23086471225027600d837f287e217426c8c4111d21b2c0a2889506823ec488987cd1062148c377843d0c2e37ca00dc009013a006c23583488037006c04e851900260e04ae989088703006c04e851918820e041e088e88703006ca518933064e532a00dc0131882006c44a887511061bcc438410d867624ac1af409d8026006c00485a9013a119421e8df30c2e18ac482888d21b224a204ec01b0b520274184801318824a9446888d9092a43643e686170ef6408204ec0131882006c43a8871066a006c44a888310e2222c286869e8027004c01080af0139006e0a39589015e531c3628c4100120e0c1c0853d016e050ca7986fb08763d2c875843d08f21dcc3ca8271021a00241c08383016e10ec0a1853d06fe004c00d8275047a53c403f8aca821b185c2a78025053e3c047708da105561edc086830504923c2a3dbd39911d11e5649988e5298224b22d4c5a912611e4693982128ef7027c5a847778db2142a3b9c00911f22344480850d254a21d439c8757a9e62302320d4f302a115161088e0886f315141bc8ea104123caa24ac3090a410d263158df286270cc4932828d0efa1e143bb90f70626147a15ec32721e10ade96b913e82b302ec06092de82ab05540ac82bc83ef03a48e5413792562b42087c2b7026e07dc1a4893709b227cc08786932542207487b8fe913d1043e087864103ee0adc09b8349126e27cc23b915b13cd11de26c806d08c24d543e887c10f36442c90592a086930adc0fb810f0c82452c349814b092a0d244f1943f08fa04dc17f89f30a2a135c4f592a1089e489a1a4c2b7294627ca0fbc2b7021e190423e81370a321ae40fb849502a2)) (q (ReplayFast.packedGroup 6 0x15ac91885230a123b0c82586e092d71bd45774969841638f24b3c20b19b125861058e3a92bf0eac4acc5c115a925260f782310c5642ac33f49458c5608c433fc46b0dea19fa0f6c5dd011607b23bcc58b0ef124de06f80729267072cb07493196822cf435c8a068bdb109c2f6492d83e60952432c51710c9169670e892d035637e2215c5a504b10ec621583b1125f0e9c238492d835a3872471c45b2849210e421885988b611741d6484396f611945be464788ca118451645a7ab8a05422d2c2cf04ad165e26c90a48b03034c01344ef869e4bd21aac5a50b02190c2cb42ed84921bca0d7c59d070501e6176899d00f225241aa84ef065a06bc42b821289df01e44a482ed133a06bc2d3435586aa263a03cc079028e0eb203cc355131e0d3c03c80f901fe13bc0f7909e89df0bb44ce807901fe084c19c832d05da267413295cb139101e61aa898f069e050405b89bb089e027c176899d13663fa43e6811500f2126c4398265229d0d5647182ed828a252417681af04250bb60a2894910864b244e441af85da26744218519035d0bb64e4833b05da1214a69812f09de414202ec05d004d0bb628f89c105da0eb40a3851f20a10bb628f82ed06aa2522176c51f0a320514497898f0da20d3418f8291064245e404980ff0a2e21644e486fb09ae4424a2386930d460bb495086b5103a191c87b892c925f147c0a288e2925b4d544d443558a3e0d544c792a50a1e26ca1aac6d10a3e217c1aa899d12560cec494c32d23bd0d5628c851f06aa06ba471c99d2946272228fc14b029a147a3c8c42d07821b9228fc6fb029a00a41d683c30a3e44243c884d702861a4c63792a1146e20742878ac68f23147c8849447028615cc04e8bc31496143c19688e317a21edc002845b0f21238e196850f099a482446fc8470425147e28f832716d1147e28f832716a9147e0a1851f064e284a28fd5ab0a1e135c28f87cd0f9e43743d1832d064e237c4718c6f123249ec906845b0d2e46ea1e1cb7d07862e4a42ec6ab09ae557a0fec1fd10b9244e0fe931c8b4307f497342ff83fa0bfa15bc1fd056d043e2d0810e8f6f1edc0874405880a043a486d339021d02be057810e921307f489f490783fa4bc216bc2d7021d1dce3b9810e920b07f4a0c490383fa3b9218cc1fd063113ce279810e92034e8c08748f9a94e043a1d1c3a3021d1826304810e91ef57ec08748f3a7ca043a475ca33021d23a69d8810e91cb4e9408748e1a4fe043a46ec1fd264523660fe910291ab07f492448d383fa3c1a3bac1fd0ee9154e2a9810e91a307f48ed48cf83fa42b2466c1fd2489232e0fe9618919307f4b1048c783fa4902460d5e5021d05f60fe817c917f07f483948bd83fa56a245dc1fd26ad22e6891810e916f07f49ca48b583fa4c7a459d505021d22be0fe91e4914707f4a1a45d783fa175a286c50d021d226e972810e912b07f48364891a7d2043a446d3e7021d222ea03810e910f07f49c1488383fa4b0243fc1fd246921e60fe905e90eb07f482d442383fa108a439d01f021d0f061e0810e8c17182c08742298452043a10ec21d021d088e111810e844f089c08742218442043a04dc09b021d087e10f810e8437086c08742198432043a0f9c1f3021d07c60f8810e82e307f40b842838506043a13cc279021d07ee0fe81fa8c27184c087416b82d6043a438cffb021d183e307810e82db05b4087486581fe2692071c0e3021d218e67286a31a8d102636584089087053c1d6cbbf10860d541d6485da646511c884910323ca17a43edc573070509ee13d87da909f1f1c31d8f54908b12042a486cd2a59210e4228843021e2174523884f2b76084a42fcae9021d2176421885bab72043a42bd5bb021d213e4218847a916043a422cb8f16ca528c5e94843908a210c5234845971e21145b283290df600a2422c84506a22e3c13280ff02821b441908231065a1bec7804845971e0cb4422476d8eda0ce487f4845971e210c523884516ca0d3c0a189c504ca084c07483610efa29345c783390d624cdc160484584262e3c198945525fa1df2421c87f177d20fe1949066906b0ca48d148298ace20a410081ff182d20a662e8205181d205ead3808f013120460a39148901f45944ef8309254a29da404c6b913b9200e80190008fff1b4405795c125e91f6e05790828f8f3bac74a82091dc51a0e3a486828f8b3e4c714820d1ded1de62f78382801300243bc45a180121682062c00901891ede00494fc81c700240714405801210123cac00910110d9600483648ef7002494f42d780120b5a3b9c0091f0517ae00485ea8633002418c475780121f6a379c0090f8d13ce00484f28c23002486a4609801252a2301c00924dd1746004918e8b53002461d455580122c422a9c0090c11154600491988a9f00248fc45478012449a29ec0092c8d148e004957e8a1b0024a5644978012205a23bc00921dd10b600491a08847002440743f380120fca1e0c0091fe90e0e0048554804f0024013438184023aba1bfc2111a3a0674739437186e239341028ed286e308441048df086d73dd471181ab1a450da61b48e2b0c063be21b4c3690416084478f43699c9a083c7014367840233421acc57f25650c967188e55041e381a189cd791bf507be0f7810e85df0ecc2e842ed801211f443c8fb2851b310c28542538a2a) (q (ReplayFast.packedGroup 6 0x23fa393d4410ddf025c48546c7812e4d3c04c464b917e241a313c82925fe27a2308c5e92b25180e591835e852303fc1a6917906420c7c02882910ef517365a4915b16bd16d648291b489fb039419d835f22d21df43c084fd21ba442caf886ec89ab13544a643118da20c421e3c463078d10fe21f884883ef134c0fb4525815e224227bc013085913d60af877889e706fc6da44ab917a02ba24fc34b29120fcc18f86d505260e0a24ec1610d160e0a24dc1a30d8d0b5e04d82d6877f184c3b9436383ae332a170d48909e509861a5861083eb0cec32540ef86ae3c72076c7bb0f4e0e1c288954681bb189c4af40198dea45140a3814d01ba006449f8a2501da28a4077938922121a4ca4a87bd091903be06e86f5228a05340a38019127e03b45148a09066a1b2c06f832722bd03b637a895280af528c50440198dea254c06e86f5029a051c8a28019241e07d48238f8f1f82015c36883271275015e45986e304ca19bc789401981ba1bd48a28147029a144c036895303ea006445986e10d26015c9be8d3117da1274a208523012d015e077937d1a75006637a914500da03b44a981f501ba051c0a686d10032007c02b8d311a760ca42e64057a6fa007a00cc6cf0da21b34284850703ea01b40a685130dce1a4c0778d3b2bda005c00c805700a2098429288210d6a0e0c2bd90231b0d09867e084350896115c51840ef8f1e1734355903481db1bd44a986f5028e037407689fb08ae0984036914503ea27fc1c391891f1e34ec7b3882d039607448308e411e26082c9c440ed80da137419c80e912ca044c1328727223a22ca06ec2e101da03bc06e833b0dea4514289836304ca57ac1df86d1288e19bc3038c712a590efe5ae864b16ad0d8e47b801f0dce1a4ca778b5d16ae58dc5a642e1912e0372076c0ef01ba0cec13086f5228a146491881f5026603b43658fb120b21df439e94551066007c14194d50ddd04ce29584ad2462144ca208097026503be06e80e504c21bd48a2851908d6148c42981f501de099441f80ed0da24424191906304fa3332077c46b11660a0c472836302b6180a076c0ed169a013c5a140ed80da03b45ab8d3f16c503b6072833b290e34d206ec6f5228a051c0a6851901da0374235852310a607d407789b50d5604cc4c387f1013e27ba099c6d124a64422077c04f08ae52dc4e140ed8a32108206ec6f512a61bd48a2814d0a3207d406e911b1385037637a814d067604cc06e951f067626d44d680a928f20b8206ec5190dea053407780dd04c20cec09981990a5610f407689b5135a37d4170c81320e903b6295843d228a053431985130a32013c2888387137a32b47d683a11bea0fdca2e82e10f2e1e8420580ed1d0a16d41df40dd81ba2602099d145029a132c24f849b0a5611ac09984f509b6133c0a68953138504ce8a284df09ba134c4a98ba881df1bd409984cb0a5611ac8a2814d12a6126c077833b095613d4267814928ba26da27ac9a128ba268a255d27d0e525904269826511ee2d1a099c0ef095641143dc87c10dea45140a3814d0a3213d421083a10266013c413918d135a097c2cf8aee8267451428c814d028e10844de8133136a214c8848e13138513d693e87292c8209948a688f7169912ae25584f709ea55ea4a9d1452a5112ae35884ab208909864a98261029a14644f08955009e25724f0c2610dea45140a3814d0a322784037842093c309ac4a9833b04c21bd40a69145010a34c469c8d0b0476331405489ef135a268c4d982790cde0ca4a23898892a7098437a814d228a02140a38935241e24fc2d189e3230e350c337944712a624ea130c6f5029a45140a3826113c62784196832711ee273a4f0c6f5028e05348a28261010a27b44f1832d04f1254e194827884c30cec4f08261015229c4826877d11fe278413086f5228a051c0a6851901520cec4a99013151e58dc54c49e18dea05348a28085028e1464235852b0996278419d80e513e6254c6a18a33017e4042519d5eb1292115c54c49f386761bd403589ed1a7208ec4f749e18dea11ac29584b1095a148c0a69145010a051c2d189e30c5610cc28488b3093b33f4289820528b600f467142618dea45140a3814d13e628cc19d80e504c22a2413289e084c3039419d826106be45a43be878109fa437488586ed093a4602519c32d13c527ce37a814d228a02140a3851904f227b44eb8a9d009e2a424f1c5a32669154e13c818513c644542a9816b013127be235862b25a927b6135806b1a1527ae6798cd293d3159c4f48201041231a24f4cc5d0406324a4f3c29105f5278e2a1853704fa55424b3c9671a052776031802693b334741048cf4916355c445849c9993227246f482111d5d272610282091c3d27164df8c0f138330941078c16937f26fc105821118d126fe649820d18b926ee81f85671926081c60b49b990ea142a4d9c06f21c1148e235862b0a461bd496a49afaab60bec0f1496b92d63c5a4d4d049133b330405f8cfe931f344ca3a86c3817a35921bfd397159e263c1bf86c2931f0dfc66a497b99aa082c67f496f92f6263c4b78cd2931f08341078cd692f7342466f820b1a5525ae1088e0092a7168c623804f2001148e118852312d525264e98a8f2bd6254a4a2ca7908ae29ea291c94908d6091c049815f0a4625124b7c2111a01148e2f487750cca) (ReplayFast.packedGroup 6 0xd4413f88490282004413e823f046e0c041724377a0ae54b2172c6691afa2534172857306ee415c24e4011811a069413c801126020ed20d2c27f034a09f413c866d060227220d2c1a5007e09fc32b815f045e08c404786f302a11ee636888ba834b1ee403286770ce60fb413e82790cae19b44ae8231046e1eec1b883bd12be06ac0d2892092bf2a2c22d8a8692bb09fc32b837f23a20542458c23111611ee61bf866d04f21ee407f91d1109222c6465877a8f73195c13f81508caf1bd432b46758a320064803806b13a229ec3d28a848caf09f413c814d120a46d413f91450cae19bc33a88b10ef72ca43dc8211040a33ea33ac6570cea19bc13c91452a5249b413e814d120a46d413f822d0ef62574458c0191161257669882111a95195e1bf814d04fe09f429584b3096a195c180946e8caf09e41da814d04fe09f4180865692a712cc25891b68caf144c29584ad20ae195c1bf8d7d0db654b496a8237047641a222fc45f16f5249617c8d7c9023240c408491fa142368a44cc77b122608446a58d771d223f5444c8fc292273e947cf8f8f1cfe585c698477b9ca239046f18ce32c2e395a1bfc27f04fa0be41bf471b876a09e20d2c231046e0dc438d81a50ef521e63dd822d1d0d2126117823102811e9e71486771c651b7e13f827d1d6516d662787a686ff004c1bf4499a88e244a1bfc37f0cda126413c832d1eb50dfe24c827904fa05bc13c89c9046608bc1188903297616d46be837f0dbe145c0a084b509764d1442486d1288e07e433b93532a59212697087ea8dbf25749f5437f84f2272411785b5045a08c4119827d029a050c92e93eb288e19dc33987bd08720dfc5338339089e29a22dacf4d1ebe084470c449992a6257c0a384990c1a19bc334866d0a2e09e413f827d0b6a24941f68bff0ed250ac46384b1074e4a0c36d86de893309e413e85b510f21264373944729a223744e4449984f209fc13e86610cee19cc1f6891f11621264424822f2b2921e643c803f0bae27224afc95304fe09f44ae914906a6257c8be815092bf02144588d1492bb09fc4ae866d0cae19bc0a881330a464b5411d890a92bb511c37a815092a709e413f827d029a050c4a9895d288e405433b867329a227243de822d12060dfc759495d8cda442436882790f2e490c11790a12511254e8a483531e9a254c7af866d1ec5254e10882091c32493475649259162348a48fc08511624122476d21f284d23163558be8907f39446f181a519c50d2617c834906012046465825c8e37377c72681a519bd1c2e7cd89251f151c0673b8f872c2e3e422f9c5f30e02300c1568c128e030a8c1508bfc8c4f03d40789401004d17f66fc8a531cc117be2f785e3013117ce63a8c17054e301223fc051004d108e006944686ef120425b84b90cae16742a8436f86f600cc52c961f0f1502ae055836788fa321a130c1b911290946012802683fb07f4135826f171507f653f8271154102ae25b84ad015622b4111938707dd02ae05581fd015d02ae97f803d02b6141c2828481096e12b405583ef07d655ac2e585710dd211dc2e181b9117e08742f98481090612e4130808d267e009c12882e10e02204463d4261804a1fc2055c4b7095a48fc1f481fd249a159c0ad847f00ca4bfc01e8483004a009c021807529be41fc6758557015614a41808c848157054409780ab180231741588c6c815702ac6498c07056232e2055c47d015618cc1308bf117ea0ac45fc42618bb623b43af870b0bf902ae21e8475118a105c18485210fb21c9406188ed01161c6c05541fda49a189a006c37706de0032043c9eb04160d9a006c37725fe02bc211815f285e42ac047814525ea1b441b989051baa240c01481fd22120034306868b04c255f49e3847d0a2a142c7a180871c9638240608ce2810f082c04347a19852082c6384423a5fe02bc1bb837319990d9e1b38cd286ef4bfc6be80af0ae61b7436d891f06ee053c0a2942f0f4220fc4ae89530845257645b84812501108e41f80af0ae61b7436d891f06ee50bc45b883728b6108c007803d0d164a244ae483f8dba247c1bb942f015e051445b85730db6053c3d0883f12a6516c01e8ccc92a74bfc606483f897212dc24088290aa24d6445547a1920a2334ac987a1107e4f1c4848515007a20a4285483f8f4240ec41f8f9912a6415c63182011899254e2b3820118c1247e36d86dd015e22dc13f81fd25fe1e8448f850b12a6326a4aed0231b45254e2b382051851253635a8a930b39247e28a85010a2605946118c8f0456081462648f783261672448c8910dba22f2472d0572b2522f61b98d7c85bb0b7435b489186ea0262429c3eb03aa0fa2424c9d91a2520fe21e816520661862419d1d9075a117454a4827903201fa410ce4304223f123ffc8bb0a151fc625d84b7090627723decf511ed6084470d47798ef22b6220fcd55154a084420f47bb923e1eec10482111bdd1eee76682051c891ee6668820919bd107e20f8d548f4f3b5c7d082051ca51e862f38e810ae6564a1b8c37115610036007800d0c0e471485087fe8f2f00740078dd48f1f58540b8800f21351dee1048dd28ee71dcc66647798ef208241028e368ef337b41088ec48c974424373801f0c1a192a220c44123811dce97f83788e7b0ce41af877d0f0a437487b931b21b51ca619d92370efa)))) (q (q (ReplayFast.packedGroup 6 0x1e721fac1bb1a56293c10ac94d1ea906ee0328d6d1c5a34ac016804502a602f47c98dbd0376086475d808b21521d6c3ae874320ca44147cd94e51f160dec2b481670e0e01bc06c838a8377293c36f81bb03a63d520ddce2d1ada34ac52780bd0dbe08546de81bb1c5a3aec0cc8d6d0c2e39ec0ef87090e960a9c4e090791e823e8c0f6870118d508560cc8dbd04be324c64a81e50e8a12ac10a8f8b0ec608b43958e7b0e120a9c3a58f411eaa1e3418d81d30a163e6c38583f52086296252ece7b037706ec7aa4a5b8606408a529c6df149f0dd47d24a47890e0dba519c7091cf5289644a821c93ff3e8c4e08dbc8feb15b424e4607819a1c0a2f3c1ad034e3e6c44a8e2c8bcb41c464389d31f8d15360df8e7a8a9319c47d244b99cf606d47aa449f848639ea237c28d2b2510de0098382835f12e40d7442fa6be3c02146c28d001a181c2f285490a9a150429c8c2320ae229c370852904fd0a3697f828d086e17942f185e7085e144c2f98376851b17942f384370a264af42a485410a720a3424f829a886f179c30585e30c0e14e421b9277117e11ba150c2a10fe911be0b285e70bd217941158a8d186e415a22ac165155a106a21bd2ff086e181c2f285e70a72182c2f484550c32239411582050acd10de30385e50bce14e430585e908aa1864646850a885f10dc217843288ab144c28a846f08aa22fca0e49f39c963e641028ed092bf2e6c4af8461152927be6928d6093db41dc80a43198ada0c6424e831e93d357f46bd49e3885a1b924b5c4e5268a151a34ac1a70d2a375a2d2c5a512d5278692a937888ff00dc046847e8c0b181485449dd93ba3f5c7ea86391e4927767ec8f2b0c6a190c79649d99b9e374431a8dcc8437511c10d890a93a712cc93c4955807e175a45ec3b5015d1f1eaef81768def1a8435183828c7714e40b8414f841e08246c6414b829e052a2d1c08d0ec913d66ca82011b3d0e0677d8f9b0c7a3e821b6c7c70c760e047aa414b94b6052c794414f94b6083c1008ed88297082474f4145917a1b740578375138a309c44884ab0636231c28581f9029e0db445e868b028a15b424e84f50b22096c7a1837f029635c437b8618829722f42b6904a828b22f40a780af06ea2714613889109560c6c463890312de142c1fa814b028a0dcc34591cd0b4a168c6b88375015e25bc0a58145029e0dcc34986a521d61bdc2b685a522ca20cc184851d0f9e1f443d187c112aa432c9508aa292ab2554a8b80788b47200c8b286b90b450c96192932e93830ac41598e2c864b0c94108820d1dfd24b6782892d0c8618e47dc492d925a3eda4dfcb6f01be264a4dec039068d26e628a94d6936f136488749a98bb6126a0d7c4b7090206ba4d0cfab16f525ae68d93bb19a925762ca8256929b074436f492d8c7a3eea490c335139d1cd693984f10e69238e26b90bb26a90bb612582ec914f11f445348cb84ea002485848bb8ce6074c55648b1802a005ca2581fa91330d444964879935202ec0608d66901345e498147ff8ce638d23e2c2c727a501768f486f300ba1d5a150c2a11b520ab470842a185460a846c142f584d20bd2255c08f10ea1ffa17ac26305ea234c554814f028a20241d642f584be02642eb890312de0994060837f11324b5c01f84ab26164efc0f1824104860bd40a08b9316fa577451044ab84be0264481896f04ca22643cb87c5184e023c45885c30b920c6428588750d8e127c23383c30132309c28588750be2023c255887921424052458c26504c6234c554814f26e1226623c8f59029a01b403c4879863e26e23e2c9bf13811e3e16481b50f1d10062008e688e4f1a8c350800507051c6e004929c8dbf0024556430b844e511a0bdc30b02f519866508ca50c6a328a32bc15b02be02622a8d54b0a1513fe76e82a51dc50dfe3e2896b041e082c72242e584ea095213fc6e50dc2154437d427d869a1c9a13cd3ff00fd069637a86e6801309f413c816f0011004601e8908801300243368279034a19dc008827f0476107c172811d13910b963dd80bd0ef509fe008814306fe0694004866d04f219cc1b889bb0cee1eec330865704fe09f43bc825d011a232c45883bd12160b9427f84eb219a0fc4261876489ff36dc196833b1242274a1bfc2790f2e00440d280090cee19b411b8235083e1eec1bf8d7d1b46242c811437f817a04743bd400986fe13fc00880f7001219bc33481a50cae09e413e87970e36558ca1583ed06d63dc44af86df065a2ee2424c34b12151c6e38d8d871023408c163890a8e37442472d95fd0dc100261bf84ff002203dc38d8279002635f42b98da30f2e0024811471b823a0042380c2c70592097227fc71b034b09e40478811034a19cc24c42e597ae4f3a0d2c81105ca08b411882790c6606943a28898834b195c047837f00222044172822d045e09e413e86770f721b9427f81a50af20fb4424832d12421c045dc895e8e033e4c380904890930b9433b8279011e195c008837f0f722044372822f04fa09fc0a184ff034a15e41f690f50d2636dc424887914fe2a042de8a7a909309fc471845e89ff023c2d092e109fe3752408c01104f2175c27f808f06fe42ac306866d04f2127c2a187b92af90b96116822f0466204413c41a5863e127c34580050d49004632b827f02a20dfc13c80ff109206941da851701fe) (q (ReplayFast.packedGroup 6 0x355a0d1cccd0346199c0d3890303b9069e66685e91b0e06140c481a70a76220a0d1cccd0bd2361c9b381a3048a1a040e087f51af9068e9b38d87199a17a40d181a7893a192a0d1c9031895066e3d08c9a82f34ae478e40a7910e361a025c0a700963e840bc8fa50cbe068c37d417983ce029e0258fa1014e3bec7c980bf1ada030469580511eaa2fcc091c24b0131029e5278f5500963e8409680a70b16074c36f88cb13fd029e0918d2b025a38b40258fa10466029c73d8f9b02f21e5c6de82b31f460a9c7a0817f902242820bcd63b2209059e0a68078825b07140bf4123842a09d47aa811d0601029e02582391f41012e0cd8efb014e3e4c091804b017e00446b64123814e3e4c02582231df6048c05f8d6c8247012c11180a71f2600f40918617025a34ac0b3867d034e53640a6883282cf012c0e78166825b012c1118efb0376029e02580a7097204b4695819b1df602ec6b6804b0022066c77d812d1a5605e4053804b007a02ec6b681a3087a056c30b821d035a06dc0d0863307020734a3f87190c4e32fa0dbc12d1a56066c77d80bb1ada06b409f95230e9641e4025821d1d76504418185dd014e068c21e812304e20e5420b835328fe023409f87590e320bcc8138470835b066c0bc86170096087412a40a7825a34ac0cd8efb014e39eca91874b0f1a012c6de803d02ea421483f8f9b1f1645047d140a7809600f41438fa3014e068c09191511b7a421453f84871f15029e0968d2b03363bec05d8d6d009600f402d808d034610f40ad8c93192a09947aa947f035a05442a780a705ad06b608c812129ea0b2416b41a39f4a0dcc7aa412d8096069c0db8e7b035a01440cd8efb03463aec2ee804b0072185c096837d07660f647cd83811f161574008849a836f324c64a8708835b066c0d18ebb009600e477d81231ada022cab98e7b036e52c43ef83b307b23e6c7c5855d27ae1f8c83588d527b1068e025821d0096068c0d3c1cb1ea9068eb07804a8337012c0cd81c51ea9066e527804b02ff1b7c11141238096048c0cc81a6824706640258efb024634ac0d685e71f3608744744123809600f477d81990c2e048c3df8e7b03463e6c51282788247012c0cc812302de0872091cf5502460664025803d2c1a3bec0bf86171926325475d819b1f36068c73d8055085653d20cdcf551b7a048c0cc804b007a58341438fa302fe35b46498c950ae222541b190a91b4a48b43ad8f8b076615920bfc04b02fe34ac0cc819b1df6069e5298222833706640d6937f1f3505fe02581990072066ca6c4167a6fe012e716804b02fe059c0d38d2b00a206646498c9506fa3e6c0cf872a834f069c0ce82f4833704747aa4167809605fc0cd8099037a34ac48180511df638b47c48f8b0ad2059c3a387c91eaa047499883b307ca4f5c7cd41bd87ea39ec025819b013205fc7168c93192a06f46de82a71e82127c2a680b7083212aa2a6c099192632549e384290a93142c18d84aa893f02d44588419863610621fac04b03360f4e1218098837b066c77d817f1c5a548c84e81bc83cf10f4a3f419b9eaa38b40cd8d2b009608dc73d93e10e961d040bf8231037a07443a887c90e9e1c4c75d85dd0b123e947c5837b0f1a0124016815306ea22ec7cd855f0e160eec52c85110f8601cc2dc86a92421074601f890883373d54527817f009638b40e8894d1b7a00c40cd8633046e08c473d8ebb0d06539c39f91ef1f35066e7168dbd0062293c4a6817f03360ecc1f28f9b0abe160c74d419b83a230820bfc04b1c5a185c7c9817f1a5601447aa819b03ce293c0e883d3129a36f47cd8fed0062157c2c191ef0e8e1f242db83b3076e020c01d8f8a83cf012c0bf8d2b1eaa079c2a6804b1f2605fc6958f551df618fc1fa8e2d1f3600dc046811d24460ecc6ea83fa87eb075c0f3c11d2169066e71681e71df602640cd849e83cf066471683d31f36067c0f343d39b7a324c64a803706c63e9433990b113823e8a17acefb03cf08dc73d417f9c5a05fc17a81e71ea90bd67c986171f363fb42af8f3e83cf05fc0dd8efb1f26012c71682371cf6079c1188eba83cf0674057802d03ce0414a8e417f83763bec0bf8f5503a6294a0f3d3e10e9e1c4c2ee804900e6112c231839482ff06ec77d8e2d1f263e6c2af8a4f0dbe05fc52e41bb81823e4a025cd6d03763bec02580bb1a5506fe3388478837b44140b38f9b29ca3e2a025c1bd009606ec6b685491f36160c01b8efb1c5a06a404c808f1b7a00c40df8dd523dd06fe6498c950e7e1d249e6872a837b06ec77d81bd1ad9012e0dd8efb1ada012c0dec0bf1f25012e02581bd037e3d520dec04b033200dc0dd8099011e35b47168e7b009a4f243a587411baa10f40b38f8b07b251fc23c404b806e06ec77d8d6d1c5a012c73d804d03364f243a58741037a059c7c583d92a6a02120dec1bb0bae0262025c03703763bec716804b29623e6c1d983d90abe06a49eb8f8b0fca00d43a082f51fb506ee6b68e2d192632540dd8d2b07ea086475d90a90eb61c140f38f9307a606f4380872b9cf61c261a18f54837b06640de8a328e031c240cf94e71f350f4e33b8fa483cf00240dd8d2b07ea086475d8d6d21521d7c3e593ef1f36075401b8c93192a3e940f3859127f252cc1e983e705aa42c46f041e78c2e324c64a825d1eaa079c43e87ff2b42) (ReplayFast.packedGroup 6 0xebe173814705f90b9e00683af01260fd40a1899309b20b9c5b98ebf0fa21f0420c869325422dd220cc00d16ea00341d782e701260fd40a1899309b22dcc75f87cd21ba1bec37091090d8a2cd4815919504fa190458342e7801a0ebc04982e716de0fd40a1899308323f8c3e887c10f9a43745ba84d925421a4c24f9333202a2cd48ca94f3160d127e00683af01262dac28783f50286264c26c8b750d5610647f187d10f821b042cf92a10d261f3c3d187cd21ba09f423883f700125554211c6e50cfa1b148d24419801a487a173c00d16ea0ebc0498feb0f9e16ec173800d090a0fd40a189be87eb003450b83af01261ae45ba43af801a2dac0a38a17029a0ebc4c943e78bc615cc3159592875f1e945ba43a382860d6e1f382fd083228ba17ec00d06b60bf431986fb01261ae431984d70c8e3afca6087d114121f0481742fd86b60bf428f83af0746015a1adc14305fb00340a8800d2946024c1ad86330df60bf44c282711fca21a43e68afb23a253cc04f83f485fb108c8bc809f275e0bf413e442389ae108c4ba842f84e21cf2211c6ab1fca1f443e091751fdd0d6e09784230d56024c26b8143085e1b24a518b4b130a0d6c19c8afb29e64744004827d013e1be42278617273a19e43e894950f82007c238922b0d810d6e4c286ab09ae545448c924711fe0d7c1ad859f0d7a29bc12f8b790d26245c57d91d1030a4cc4967442f8d5645dc0494423801a0ebc37d8a2d075e024c26b91090d264a8440e924721ee0ce49ce821329e62e8a20cc00d0df644243498093083231bc5d744198126100e138810c87eb2b7c13e43e787020ebe04983af0da223cca4a878521ee4e7421e844f269a09f21d7c00d0702024c1d7815100120f9c8848901202a452c132866b095228a434e8f1a87cf21dc26b86932542207492390f7065e0ce47f586d513f21c9c51443af87020e8e35c80928703024c1c08a2f067624ac1d787cd204249ec91b809f0c2e2c6c49483a2875f3fa45ce438181260e040a189ab09b21d3458d9179013e216c13289f117390e06196885a81270e0400683af16920fd458b8b71069a45e45d686ab07ce269c26f890b0126216c9d786d5065a09942018ba71b850fd60068b7107ce269c1d78b4910b613bc145826507c90f9e0a18381870228aa1f2c33901d21db21d7c00d16e2528c5d64381a7fa2eb2128c09b04a103be0778fb484fb2e9413e8381144e013c5ca438184fa051c5d0427d801a0f941d78b9f08fa2e945b684d70702289c28b94a30e7a2d1413e8b1487cb00345b68ba50702289c132885b29462d121d7c3af134621ac5d243af8702050c51343818d722e92080c00d02a20d440068151020215ec45384e310ca087483f815b001a1a843db85530df5040683f80ff0a2e15ec0ad90630d4a0b5c080884486871994333834286fb1a3c3448d7a86eb0dd412b859d07564f1a1bac3af11ed0dce164908f032d0d8e09f825486873e3c69883b91f310c6e00689a108b642fa18bc34304260d8c00f8317139a0c6c0068a6b2946298a18bc00d14d60c5c5348a6318de1a4c53290150a1e484a1b1c00d14c6099436f800d14c60be41968ee28687003418b8a6914c629ac26b8ebf0fb21e1ca99831714d229ac35c89cd001a0c5c5348a6b14c6135c15d800d14c6216c1938a60862f0c5c0a389cc8637216c530431794ca14640278a6a85ef003417b40d981b2366a06bc099007a012c74b808b02ae340402280731b36519c06b875b116a4fd20bec17d048a1e3c77f8e971dbe366c0678a4685eb0394ac742e9847610d20a2c5bd056247ea057c0a704f50036057800d028a0dcc6d1400d8846003213dc2e9042b085413d8e32842b085463f42e99e02085479542cf87ce209a0f3c1e70c290a1e143804a8527132c24990ea850f3e7c31a8fa6815f00340579077299909ee106804a801b02bc14388dd050e09ec00688bc84f709ec14380af0ee60a1c46e80ae850f02bc1ba8287112242ac13c428786e60dd405792ff117e41dc29c85a10296053c158884e84f302644e28c270955053e0a7804b1b22080c6cd414f829e13d2115cb050d7227d2100c63b0b41079e0f3820904023baa10ac20f0a89079e74a820f1d5d07367c88ecb040a390a0ded0c5067624820ddc0f1004d06de546822a834f069c79d8db8835b1c9c17c41a7834e36041518e0e834f0ab46d341a3859e0b646d1419b99c20ba474341799c360ab47a840018b0e1d0c382800123dd029e66690ab014e069c0d19423001a3ea467881ad0ae635ec18b831b02f2195412d8f430336142a0bccccd0bae00fc0bc83ed128a00644af41ad999a42ac2f49109035a0924314849d25e906b666685e921561b4405381a702be508c34081ad1b460c5c12d8f43035e142a0d6cccd21561b440538681035a3ea40d19423001a06dc0a3814d08d619d45f68376836f508c0cd8471288210a445282f8835b508c234819b06ed029e0d381a3199a42ac2f4866702f244247d48cf1035a16fc3fa80a6835b257c291813282f305e47cc41a78346333485585e902be00340d3856b0b220e0c05382930d1624920d3cccd0486240c4aa842f199a091434089030486069c7788ccd04860914a1186330bea3c4ca388c711c12358c79685690686160c68581ab077601142db87e91b41069e1058ce30176))) (q (ReplayFast.packedGroup 6 0x2c00a80171202541a02ed0b705fa234c82b815d29ea068c1f2814723a20d44a79808d00ba19ac23a405d917e274c01f942b0aea017424e933287cb0544a4e8529278e1fe20d1c15d024a0b2494782d6817f234c2798ee280c305740f283e5006e0154a5891b5023e045c030866b07a21f0c611825105ae120c85194f480c307941f284f31ea207941f28055236a045c0a1811f017e249402a91b5029a00dca5888d3115624a41f483a500c205949e3865303460962494c05502ba2ffc62894f520ae1c9c9994925a7b62fda1f2c15d05fa249421e80c1079e22fc5f18be5011a016c01f83e4924b0bf446988ab120205741e7841b117e323c646808d00b6026c1f2c769285615d482b8027098a0e9c1f29332924350ac48ec6dd2665240633588fd8a52148a17ec01b03d20bf469e88be91ab199401b88d529b118462b5861091ef12d424b8daa91eb23d432286371df923d677b86391f2923be4b783690776389a476cee3115a322a474c3bb1de92356a2f84eb27b600dc60a925b0db2151c98948d38dbe089a1a1c3a305fb0d0c17e48d19a5a3e341dd8f9c919333a473a83bb1cf122fe1f68d2700351b1e04c86c70eed13fe27f8eee88a73fac3e787a308a5134688489010a45114e22985bd070e1a4c2684775a0ee1b920fdc77503f64b8437248bd84ea0c0245dc077003522c61d2801a914f148c01444e789ce006a452d5910035227e0749642889b113456f87cd1fc52276004943291230574005801500b61bca443c2d305ed21fe00482750c4d1c6627383e8801b003438c41ad801a06b2096c00d02591156006845490fb003447647c5801a1f1243bc00d1175213e006942c83fb00340fe4349801a0d22421c00d124909fe006827e906b0034759445f801a117a419c00d2ba1204600689e69007003449847ff801a26ba1e1c00d07851f7e00688428b4f00342d347c3801a234a299c00d0a651ed60069148837b00340de47a5801a44aa3d0c00d200d1e7600695aa8f0b003452b4773801a23d23b6c00d11a11d7e00696088eb300344644751801a1e923a7c00d28291d1e006889e8e8b003444e42f9801a0be23a1c00d15011d0600688fc8dbf003436f4151801a054239fc00d14f51cf60068b768e57003450c4713801a2dfa385c00d16111c260068b7c8e0300345bd46fb801a23ba36ac00d170d1b260068b808d5300344cb468f801a29f2340c00d167119fe0068a1a8cf300345854675801a2e0a328c00d1675192e00689988c8f00345864641801a2e2231dc00d1719189e0068a828c2b00344e845e7801a2a122eec00d132916e6006899e8b6f00344cd4597801a25ca2b4c00d12a115960068b408abf0034536455d801a2be22a6c00d166d151600689828a73003459e4301801a0c02291c00d0df513f60068a2289eb003450f44ef801a2882274c00d13ed12e60068a1c89530034503449f801a24f21a9c00d06a512460068b1288d700345c9443f801a2e42210c00d17150f9e0068b3e83ff003458740878c56002433f800d08d60f9c332865125aa148caac801b0cd2007c29584e92662004420d84570032265403689eb010e335c0ff8cf687eb12746d143e78dea002457742fb801a0bea1f2c49d01a50ebe21f87b50c6a12421d1c3ed00350e0603e801a86b749dc00d42fd92fe19ac69342e7804a026c8f682e5813e1bca13ec0250d8d09b68aa8fe284cf0ccc2cb409389ae0c9c15d405780d613f200dc2e700360bf41d182e700360bf40a6814700ae099428c95eb0841006e02b82e7012600640a3814d175e09a451789ab067620d45a6827d2a66006c06f953f1751024e02b82e704da2ebc1338093145e20d41ad8b4c81270b9c02b826d175e024c0a189ab12f23f92136c2e70126015c1c08b4d066a0ca41368a2f028626ac13284d907ca56fa136c2e707020f9c5a64057875e09b402b8a2f169a0b941f3c093254a0f962878b9c85cb015c173826d169a0c9c1d78a2f0032532c5d7405784da0ebc17382fd029a015c173914d0ea62612136c3af05ce0f9417e801904da28b48a6816684db0b9c1f282fd029a0ebc1d182e704e20b9c1368bc52bd657cc4a482e512e90f961d782e7145e0f940498019029a2ebc4d582712c8213f4af98b1b10060b9630b81ef0696061417243e5875e0b9c28c835a875f0b9c0a382fd075e216c5a643af85ce051c17e8093066a0c9c8718b9c82cf00640b343a385ce00640a3814d127e28b413883af14121b441d1832d2a6628bc3c086ab10d2137c3e089f91b8641d41a5869314521b5437284e125de564a1d7c2e7290a28ba1d1c2e7108e226c4fc828b07c909f6173827107460cecaf5963d04fa0ebc1f382e70da209c4af5964110be2c6a1f3c63307ea106425b85050a52511c6548c7107ce575a20cc5130a5221fa1fac5130c660b9c5ce85f905d221fc36e832d00950ba625b850505d10ebe22e8b9c87470e8c049814d075e1082174cc9f05d231821d1c3af08ca0b9c28c82fd13560e8c5a6891d145d0ebe1fa83af028626aa1fac14701261194173827109b23f943ec87870e4a0fd420c80cb06be1cf419a9152883347440a3809305ce09c404f91ec87eb00340a380931fca1f3408283f522f2027c829864104f90fd60a380931fca1f643c382e704e247b404f82e706be0cbc97a8ffd2141) (q (ReplayFast.packedGroup 6 0xbc2b58031005e01cc0248c5f18ba2392039c02f17c62f9447240498182323c64688e4806300bc3328f011f3203046984015805e01240308031002a00bc6fd828d2b2615cc77f82b31b3501862b5866708dd012697f802e802b19ac00a402f80920184926802e80c30044024402f83423a5c4f7808b1a0201140ab81bf1dea012403082611df224140a780d9005e06640f3817102fa14dc2158196805f06846808e97037e3bd4017837b0092018413080731df2035c1b78ee3019e1e3c76f40d99a023bd4017837b1df21c3c38886fd0f1a036452c41bfac2601220d0c04900c2098401881d112aa27bc05d81e480c3018402481bf0386584c77c8e6300960684b0b8ef48387584402441bf8096068402480bb13de0744b08803080c34934024c1c3013225540248031042a19c447e40498406271461380990092366c0df81c31bf60f8403085910ada07f42e981c11b45080e04c8d9b037e2554249820c83fb16443fa85f10a9106fe02580990092091477e85d912aa3bd41bd8dfb0ac625bc0a9807306d217fc2c1886d0fc61f9429a878d14b21a6419287971b360a9c76f8447058901260e1809912aa012400d8073011e37ec04c8d9b05660c941019393037e1262024c96f1cc601242ef804b1bf6158c04c89551dea023c1d98dd525ae366c3f481fd0bf231241068ef8840715b46fd82a7040508366fd82b3064a0a9c2b68203a0963b7a0fec02d071205243c98715126d070e3fc8203009607f44e28c2712de026413c80c1049637ec47a8efd048617642ef8e63072a11140e182ff1de9080e1bf81fdac26584445f41a19a02080c67b4031834200c20f2c04b12de080c9268cf6834322fc0d08be317ca34c4335804b12de080c01e8cf7011e1ee4a2d41a184c622fc05d8029000619ac025820d034200441e941a193de49346a84031805209a413283c30a5222fa00acf011a6202bc05d80111add000e00a8677000619ac04c804b0062309c1b4896f04f227144aa81f905c64b1400d88ef0776083477a4031802a19dc32f866b00060774294804b0c6600c46748d2919ae34b42c385d900020fec3fe851a8063012c0188ef91cf23e747159523213a12ba018c04b006239f482e8dd88063012c02481e5006238ba001c0150a52000a039cd0111d23be2003ceb907763ad2001c03d002a19ac025865f0cee18cc92681fd07660a240018e631cfa39e472e85d90a6221b42ac815704061f8c3e4906b0ece4fd4a088273000e1b2c19a85350d5e4342001c0031df23bf42ac950c800702ec03985db000501ce05d8eb91d7a356448481e48007012410181a91f3a35aca918b2b0d0606843a580030e1e41e40399411020a0cd40068f808353080c0d442899a0233a46948cf70ab2080c4d441fd803641c423888c911a2105c2ec8531072a340467b95310f96080cacc41e58bb2156437f87d68353156424d4015801222fc3fc803f011a005497f815b0afa19f48388c8709c60fc4a8384c501a6456c3459280802b00243fc81dd002a048c33e41a3820a01ac1808d128213176c1444031810a00b40188cc91b36190c1fd83b3184236ba042c587033e435a02ec05d180a11f42ea80ab182e0acc6678c9680bb0174012809b002a175420a875f021214dc2b6856f0ae20214291814d028e149c29481a3177654ec3b28301131d068e293814d104e46d400b8055098e053435b8773060239b208fc45d08a22a42084c75f0baa496c02e80250136005402585cf20fa163c2c68591023e068cb03946107b640c43498757021e06a428c814d05ee36bc7ab94751a2618dc0608833042601e447681092a862aa20d4c1510dae25aa0d1c58f0a46149caa4411f8b1a163c3fb82ce810b15b480a405d8a461b7c00a88950f86317c02e827880c30acc192405d8a52149c44a86df102e0bfc85885d52362163c2c68037017d005600a86650ad60174030808511ca15ac33288d31156009411086dd0d8e51a49c885d52a76235480d40858cca234c23e8c5d285607f436e868480c30054332852280bb308c1e7401591a622ac02e80150a26145460c8c5f192231140d482210f86099433587430d1e113c647401580c20054291406191a6051c293852900c20bf43fc89d3293a047c2d14061829a46d404283a90e3232ec1f2401580c2194c335805d11a622ac17e83430ff200fc3b4890917fe12c426283a5075208849e38deb002a0d8a030c8ab00c2047436e8d7c823f12dc23e942b07d1018601b95a32601017602e803700c2149c08f95a32602148a030c05d11a601840f281a328be542c02e81a3010a053429141a39202068c1d28cbb07d20f9636e94688347234c45581a3079e01740f283e5029a46d4ad183a90e322ffc36343e591a622ac1e781e508aa05940128c8d0d8d0f3e289851502ca323a0d1c3b300c2234c45586330346306462f8c91080e30ca0d1c05d006e22ac0d183e9104a130c25b83a706ee209c82b837d023a004c3ed8d7c8347017448e8c50817f1fdc413405d83ca234c45582fd00ba068c05f83cf117e0fc4866808d17fe12f4363405d85fa234c45581e518be317402e82fd017e1fe4866808d0d8d02fe33585291242450a030c1e511a622ac0308c5f18ba37ec05f82fd03460054490930a83470bf402ec52709c650ac45f866b0a45005617e815d00ba) (ReplayFast.packedGroup 6 0x182048c87d06360fb49b4942a802b0fb400d8091019e005468240cf876e0ef4681409187da024400d406187da006c00380cf00c204cc1dc8d0704163372099c9691e1d033e1f6801b000e033c09983bd12c20052099c967000d033e1db83bb2091024678a8d0707723c3a039cc0d10523f7c36c8ccc80c3390c1058f148093012404787b900c21b9424c8903000e04cc36f8dd5249a00fc04880730ce61d7c1178231019e07e418c812d2a5a30741088cb0819f1fac255828921cd0246024808f1baa00fc3dc80610dca126404887eb10ea085c9c992e0812301240478061093208c4117822d0cee375401f924d0dbe1ee4372890302be07e418f868b0a52128c23b821708ea36b41d2930b03be141428080ce80c30124481889d215615cc88480910a520182048c049113a15d42f488cf0266001c82483ed003601b40308519029a051c19687a080c301240af808f113a14ec2b987b90a6e09fa024c6df00c204cc04887bb039208240e38261003641c402440918dbe0184099828d02c627cc36e86d90cda4ccca158177006e37543a78091036e516a0bbc8cf039a001c0fa904900360eec67c82051c75058e14688cf0266058c0e382610aee05dc00d907108de19b47e483bb1f810126024800680c30994337846f0ae615d42bb80610dbe4ccc15b847908ea0e941a2815129e6148c9c594e0856f19bc23785730aee1e5c45785290553442414ec29d1af50a9e004852284cb002447e86e720ee0ed2104cecb1f8a08247c841c9915a1eea099c1c90266002430c4133887a072400d844b08ae05340a38265010e1bd409989ad0e7a28c45db947b169d09960a681c90036115c231825f0e122f0c1328078851312b425b885284c322b4b0983ec83eb564c46793c48393097c00481c902ca14640a6814703a220cc1308a4b178607d45e5426182ca14640a681d1106601e4130844504cb57ac51b4261976a013c51e41d188ba11445db89ad146257ac39e41c9887a0a240e8843d04c207241d2800904ca08ec05b890b0f3a1de2144c00905121b7a0e8c43d04c2002436f81d10513228c1d2879708de15ac2ba83ed00f611fca0d8dd483a3119422e843d03920e943cb88b704ca074423f823b000e54ec3ef890b06522d4a132c9bb0a2a10f421a841f0a1202f4a2d80370ef509861188233206507261d285150dbe09840e381c90bca12d486642618dbe071c0e483ec842f19dc23a8231046652ba10ac4df2a010836233801a840f17042e3801f13c505f60f9817c8407344c060947483fb137418a848a8157485c8c440818a3200643d0403980a200e403f81cf01023204aac8467074a1c64643915b0dae0194028803900fe073c0e38c810102119c1d2871902b6321c8ad924d25fe0adc04380ab0f7e144c734843107fa0d5403c8255065e1a4c37b837515aa131c353821305ae486c074828b25ee292a0f6c523030107a68b289d50d722a620f3c5b7222207fa0f2c0091799070e275801a837f095412b834f278d06cea44840483430bec6d1417d851a026206ac55f0ad21a3c06a861482e33a546af8ee91dda1814773412d8b1e162c21c40d987760ee41b4867106fd035e34a85fc814f37fc1078dff041638fa024ccf904120122039c3ed0036208402482110f8d01265818fbe805f0cc419e8614802b3c341dd8f14800f029c0248015000e22b409686df036600bc039804a814f0054003812d1a2500be0038577005d022e04885ec80e73d4c7a796171cd5001e00a80070472005400382330116197405380d7002a001c119808b0cba029c3bd8049009601cc1dc801b0dbe172400a800704661974053877b047e107c05e87bb014e22dc2c5842d11fa1b8a053c56b1199022e00a80070466185c024825f117e10f4331823f047a029c2fa88d90bc623344858797115e15cc3188427114e405c28c814d028e006c06c806d19ae34bc154808a81b301e443387a0814f012400a80070466012c3bd8371121e585c039ce27040e3ad2003c073002a08b40034073814e01ca067c4b30282169a039c0730052148c02488bf0a5200a2039c01500921b7c0cc80730006244a053c0150dbe074c6898015000e002436f81d30462029c6be8da318ee31e4345815f095607e423b841908f1029e05386110095029e2fa86c30f79022e14e8d0e800f001c0458049117e15ac017408b8116001c039846f0ae622bc3cb80a72b4a0a744248882814f01cc47e8dc0800f022c024801500961dec2da82071d6a3b0436f8199019e107c02280a71d72001c43687e91b21033e0258237121e585c1b880a790ee2722045ce2f0092389c04580a7002a335c06780d78f761d640e989c8819f012c47880bd0f1635443a482370dbe243c0cc93e0814f0124713808b009615846f58cd7002a22fc1b8843d077618d436f950d0332376443687e320d61e9c3b68237046a084c20f8779067e07b2045c0491c4e335c00a825f0bea01cc10b87630ec243dc3bf808b117e38ac21e83bb0b061b7c237801b033215cc5288e311afe560c243939d06c238cc294864081171b7c0e98e1680e7012400a866f0cd222fa024d613007e24242eb801500921dec20f80bd0f76002447e803f0bae0ed4024c575005f0054004846e802b00bc00a857508de07a4a1592ff014e1b748ad403187de006a00ac015117e))))) (q (q (q (ReplayFast.packedGroup 6 0x194210915b27261a4c02086bf0b3e1ffa0b7c0790022413482c83e7108e4d2a0b1d10b0fa204cc0b1814d075a3fa43844163a2161f4403c813302b61464419415b875a3f84384414f87564b620a5c011108d04ce09981010022237c00888568267040428f8079112e56b2080c51f00f2292c26f86ab02020eb409990750d7a290c349953e826713bc28f80792946284c00888df022f20748598813149a1aac26f92f901d20ce48bf94488203147c28c815081e3010427a8a49003e0a0ca518a110da249340a88323287e23aa067c83f05d606ac8ff40c181f655da03ec4b729f10126236801a808f0044459404380221e42020c0110452011c021801100fa0bec64380410afa1ba483884e302b600e402480f1019e426406040f1990e41c4271857d06ce056c00887b7021e2692067c0470a4641c41e480470086004403e82fb0afa42140ad865f12b2030621681010dc9012603e8060808f00e42be8c8720e2010403e80430dd242140da81c5008e004410e949d22fa144c17d84e306ce056c0878025028e13243b2895c808f004417d815b13a61ad429487b6808700e40ad9071009203c484285cb0372170c0088c870d420f042be838309ee1edc10e80cf022e0d9c3af8fdf033240a412a8c8720e2138c1e583670ebe132410e80470082056c29182dd2702034c15c8027008653ac0608203054636cc6c7817b1b11030668680c11e61045e2be84f7043a056c1c183670ebe3f7c020815b0a9e131c643907109c640a48b8876504ad03c6024857d20e2056c00890850b8610b411486e481b3191431b8eec809315f4643815b002201243db80cf007249c4842404982b6321c020907109c6033c1b380390022012484286a10dae078406c909907e21bdc26284bd043a3f7ca8380f101a6061400882991216093443c817081e312f481440d98072033c0249085190e056c020907100fa0d9c1e480d902b614a42718011004a1d5c0a840d983c2166437b84bf098e1b5c200934103160b7c2c040cf808215f467580bf802209d203ec011044600e4643907109c6056c008807d024a2144053c0f104a101f601c804106ce321c838857d08b206d48a8883925fe138c677815b0022087403e814d0286004405385230a3e1edc12989dd074e164cae240a78d4246b49e3871b222a005c36b835321420c8a03ec011043a046422c81b522a220e497f86a109c633bc0ad946500fa1edc0ad8011043a1a84271814d05ae0a6435b85230faa05cc0df407d89c6004484c814d05ae0a64a238523235a197c0df40778ebe32d201cc03900ee321c838807d08b101de01c811d00ee524c6be4077802200e401d95f500ea004c128811705ae0f341ec807d029a452c52886a100ee15040718523022e050c0a68623014e55dc039831b012209ac05f940b06be033c2279515176d033e8869485178102fe18d845b088a4434a518bc8814f0044470829880ef00e48a586a1007657d40098077002201d408b82d7029a1c9c14c944711c2148a048c1e908b6459203bc011007200ecafa807504a2120c1e683dd07b201f40a6939f0c16007c6289333044e1c9c36e8253017e546c0c0851e80e705e46d84053850619f41768098807301cc01d8053073a15e41cb83cd07ba004c01c8011004a024403b802700221b942818507202a14ec6bd80d10532488404782df04ea21c2048c0730076014c1ce8579202a14ec01c91d3002e0a72029c039273e00ec048857923ea123c1e680a723a60c0400b80531b46408c85086d105220542029c0170d4211f4008851300a6033c81190a10d6a0b6c17040cf8602368a053c011004a004c03b802700c2029c06984970341029e23e801101a21324067957710224d0485b80a6819f1a8423e80110532023c16f80a784ea076a048c07300721b9480a915b1576005c4f4408f859a5502039d605079a0f6401d8c51007201cc36e94f70dba48c4008860b00261bdc271847d05f621940a840739afa004c00882fb0a1a01847e38025092d00e6008822908e641c41e6803b0afa4ed4643836702b64e7c0088049210a01dc01c86d10dae48c40a8810104a254448f4403980c21a843df8011043a056c3718fdf00e6051c01c8257205220dc317838280e7138c0ad815102021d5c291951b0cf9018628b851302a101268a88c86802301244818010809301840248099002224cc030804906d901860088fa9002200dc6ea804900e626f4008c0490022024405380cf011e11bc2b585750a520182047c0910092026404780cf102e1b5c4e280a70a2600442eb803f27264b8499281fb083254b4030953b1ff1033e048804904f6024402489070022033a053c091002201240538ccd11ba09ec067c6d10dc215cc23740a78022148a048c09125fe41dc024814b000e0ac40a74091811e1ee497f87748023012404880110dc61b3c36885a106f1004606780a7007a1bd4048800700924934008816f116a0cac19686e50a7215942a686c50d56135c287836d08b64b340da8e20819f029c04889ec814f02440248817138a309c36b8279118e0124048896f000e029c06c801b0dea026440b86d7184e27140fc952d08d20e9480c943902a102be2e0871a81234bfc3068091010e1bd48be85130f2e54a442286a505510246003832d25fe012405786650cd6024420d85d7007e) (ReplayFast.packedGroup 6 0x23c37b8043085a1a4209bc7c1221647c2041c0550105043618a810d029a0322086c315021a04dc0a28143063d051601c943e826f07dc18c8143142a3fac3ec83250f0e0b0c53b8381028a04da0fbc1431fd61f64392806506320c9435c845b170a0e040fb89ce821b0c5428c831902e204340a1822a8243081c03c410d821a0c8c34e8323021a0c942428329038604848fd8387028a1ea46438f4e8653050c50a810d1fd61f643c3831919de0ca2191c10d064a050c7f587d90f0e0c642de81c319de0c8c35c832994ee0b0e13582c2864b050c5ab86b91415043618c8143063e452c272869319de0c8c35c8a7704d60432191ca152986282a18fcb630d72283a18cc5190286200a18ac9870a8a0c54064831900f2210441e8011003e264426b86ab11021f343e890dd0f824a8436086930d2e1b94362920d0dd63444004804b06ae2de46cf4319862a0c644c48545063e58f449d431f863226244c380c90a1e151496d87cd022a05c44b891d1013e487218cc31f063224ea18fc0c90806151218cc54502e253cc4b84315930e264428c804f028e24ea189c4e501ee33bc092914b08b205f40d642eb916210e415ac62b00f10a0e0bb84c884270e7c8e388b083ef09ac065417182e207dc141814304250a0e064828325962d8a141d2c90191084e0648a1524b2283a0fbc17101920ae40a1914b287e1a4ca8881f7142a135ca5c881d21ee3fa450541f785720cdc020828282e305c4064821300f2032419c8acd132105c606482f505720bec009801f002203240b8883d1082264419c885d2a2a246434982a50d2e23fc3728d7d129e1b340b5829925023ccc6888f3482e305c40a180c903ee264419c956683ef1d340644171819205c40fb874d127507de0b880c9226e1eac4c84171857205c48a59511287e01040fb828386a6069a0fbc2b90f6905c615c80c902e207dc3da90e483ef283c3d58b6282e303240a181710e9a262a0b8c0c9067243920aac00900f1045e3c187210195015e1358056819314e40648a7504d62d9c08b8315131a01ac39984df142203fc0b8832f02aa05045ac8301042a01e400490b519fd045e0648a750a7209ac58081170e5207dc4c6410b850601e2064c315131a14e40648a11229a2d9a064c315131a14e45b384df0022042c08b80ff02e20cbc0aa814104ea2d6404f82eb0d261a7415a83610f06173439080c885d70c544c68b670216045c07f853909be05c41978141013e05545ac8185002209d4355819911b63fbc409881b20a61c8403c80c9003e071c04d85d105d60c4c30b86250c5244cc37b8b5e8627145c33d88990dae4cb2175c0111e521b9479186c513964e6215ac6930d3a0abc5af9151062505c6355954d06be1a4c3be90dd241a1b1437286e1003e148a08bc5391602503cb1f410b862a26345b384df0a72042c580940f2892045c8d781708217004429c827101362d9c26f86ab0a2e066446d82b929e603fc1a891d1030a174405880ad056a0d5c18c882d0f82442c7f7947716f21a6c08582eb1b150c66241825f16ce483476486c50c2e142c04b8254856b0ad4a4f8b52856b14e41388079003e012c04f8b5904be004404d819911b62d7c2c08b53108a0a2c2228553012e092c73486c5056a1a4c10385cd0a5a19f215ac4df0d563fbc9cc881510361dac39082b520ba030a18ad60303ef050c5084155867653cc50840bd866e09c41af877d209a29c40528a4d02aa1e04885877f0f4653fc9348129024e13ec278896503ee460c30184d300d202f45ab82fd882210342b0837b255107de5ab845d082210342b0837b00661bf43c581f707150b8e458843885c3153c013817724c1084e03c84d9085d040600882e680f30404109851f00f20b841d682f505c50406080827905f90bfe458801a85fb0c5417f82fd00220b84080835104ea148c785431585fe0bf4008810105c20eb4171833529e609d45ad8523089e11d478e42ff85fa04048e894f3013e147c03c82e1075a11d485a9565176a2a5c227806b20910bf608082e10a460d4408082e304be0b84014832716aa53cc42c847501dd0bd619c86b109b21d341ae889f26350bb600d946104110bae2c3806700da2cb2171c3c305c3051c08042dd916210d2167c4bd0b290b1600884d08353190c0d442b782be0bb20e0c1c105f10aa648f8d7c800f25ec00341638022058a0cfc011077d00060cf80008437004410d429d8a1e1102148c0110c110a3600887b68403080410e42898022238213fc011113509ee00883c0834b007c0d242798022216a132c0110049007e008801e84c3004430940838766020a129c3b30735085e1d9839684230ecc2ea401b87e2006a105c3e9003508261f5801a840b0e4400d420388d2006a0fdc3d7003507e61ec801a83eb0f6c00d41df87a2006a0edc3cd003507361e5801a83930f2400d41c78b96006a03dc07b003507162e1801a837f16fc00d41b9871e006a0dbc5c5003506d62e4801a83430f7c00d418b87aa006a0bdc3e3003501d603a801a82f3138c00d41778752006a0b9c3a7003505c6356891682df0d042044163801223e20add06109d104ce00888728227002488a40e38022038a080c133020205341e141018266058c080801100f20394235945110fe189c35584df02de1f340ad881326ca0bd408980df0036)) (q (ReplayFast.packedGroup 6 0x66423a85150876142401f81510a8e08940924229841e08e411b800900fa11d2107c10703f607e4020820f0082041c0fc818b039207ec5ef85a505aa066417c422585aa0be2107cbd50357319460781ab17b907966538c1b055e32220d9cffd271906a68b281e90a1e14843e787a3053a102c5998a9c820f03e4083852d0352048ca7281090c1e07940d980b721f612c491d92288367452c0a841a998ae041e08381238af2042601f8398820f54fc07cc03f042d034e2bc8398811b03e40698ffd069e5442044c20300f1021e008800704460e7a01ed44100ad001e67f81070726347c01e8d19000e347431c839100f100f608383931a3e33fc31f8079072e267401e8099010e090cb174087807a02644ce8243011a00f466a8cff1a3a041c1c98d1f0c7e01e40ec8ce70112111441a80870d1d023601e809919fe344c4ce8357048e345201ec1070726347c68e85d919fe344c107863f133a00f410e8cf5011a339c2c481090d0656643f787cb0c4211142974109820e15c4112408d843a33d42b8803d011a344c2c8805b049a06cc1528d14820f33fc0838d19133a042413185a50bf608a412781a28213041c0848cff1a32267468d8d13000e34740d182690246344c107821d19ea06a41278ce684d3083c01f826d03c605ac1cc41099a32346c68b83b70745001e6898395000e08a2083ccff073e041c1a3807904d208a2083c39f1a36041c0848cff0332347432180790ab2344c1078d230cbe347c2c1839b0fda1fcc3f385b3210a345c1bd821d20fe33d469081571c150e6e68e8cff0c8601e4691865f1a3e17642c185591a26083c29684172a8a1882084c5291a45041e67f8d1b1a3a190c03c839f020e0e6c32f8d22820f347467f864300f2348c32f8d1f0ab2344c107821d19ea04243f287fb27ae041c7ff439f9a260e561ca8cd4873733fc68d8d1d0c864cf403c43478cd6348a003cd1319fe001c107803d068e34721cbc6651a450e561568cc687270e4c32d88fd1a450e4e67f8d19072601e43228d1d1a461b741cb8cff072a4bfc1cd43959a420e54689439b9a3a19141c98078872f348468988ad072b0abc66a43938cb2348a1c8c6711a450e3e02480788717015c1c4c1591e890c162ce843682b30c140ac437f88a21194593437990e6015a1b9c37300f10dd60b2847520910dce42c8465064e1c02182ce15060e0c14754437180f22164232891486df3dec7ba86351ef90db67b183071d610cf619e805686d300bc02b425389ce138412940d99eee03647b68ee686cf368c11194ea815f1a8c057828c86c7070c272825286bb05cc0e28030817b1bd405e435585ee1ed41a98f5c868b139c45882ec8687021c03c433d869e2432196c1ef00ad0cae12480988653070c1c08124850703d4141427984f2015a192c17909250c8e00c873c814f03d4053431f87fa1bda18cc17300350c5601f853c85d33f3428584c10a2604940a842e793ba19ec03c42e588ae118438042cf865e0c1c161c90b00ad0a961838056843f087c0e781a2850b071c03c426d8c8a115c230844b00f22a540438a908353176c0d4422b806e03dc03f42158a7614dc1b941a386aa05c633e807882b30c7402b410d97b622c4a6c807f086a141440c40e1959a0cbc08040c9813600941728a0280af043407080c902b2015c00885650d56137c0b8819903461574a7991d10d02027c227886b0df23f8c32887cf0fa21e8c3e0879b22164a84360854d251a143c1fb89cb0821068e08681a310d619420d1c10d26e605e42a691dd0fa23fa20b8c10d01c2032402b855f02e21574488854c82e3015c2af810d01c203240ac856509be0414a7991d10d020c04227886b1fc619443e882850f82068c5bc931482b3038402b880281c3015c2b280e1028e12a2070c519009e153205ec0491149015e0ac80c901c2051c47380c9021a006403c8a15284204d402b80bd16ba29dc5828b5708ba006403c82710e6e004413a80250a26139c10688b105d23c0c103930d036a0ff42aa84c90136125a070c10d02b2032400c807904e257ac0b8886913ea1aac1c984e7141611740708215141a22c4103859f28ee206c39088070c9a185c21c809f018d085603c8a0b08ba043426f8011082e186c3cc82150b3e273c13a8c611e320b3c103c20b0072006a070c86f021a1aac1c984e70022144c294820d141a08544e7827528fa52046389037141e218c14686b502e6132404780e11dc20a8c152873a82e305640a380c882b30434103815916c62d5c0b8876f142905c622d810d1fd61f3408a851902e22c1411594f323a22d7404f8855094e26da115c0df02190566103851902e22c140ac810d29e647445ae809f089e3f8c3e687cf16ae04543d1850f240640940bc921682b3081c08684d9142a50840728b5708b6143c869815904d9081e28c810d020a0544008820704e22b34197810d00260b9a103c07900221aac086851902e204148bb820705f62bfc115935508c201b490388e2845745dc57f817915fa116c098869321f201046be4207801253cc8e8809f040e113c22d8b4e840f007c355810d09b214647f187cd0fa21f6486e87c10e4a4a84a3b85b10d26167c37284230d8a483437582070a5a272a103c04b06ae0ac46cf403b8076085a0fbc275008205f40dc847d2ab655b40e681c50aaa) (q (ReplayFast.packedGroup 6 0x216197815d001a0124020817d070602140c281870f6a07bc18e83f3052e0c52042c32f037a0fcc01040498aea15bc0d1400d801a14a40244063847a0caa024c08d010a041c006804900f207ec0e481f903160104031808b01aa057c0678235045a0a1c289836b011e05620afc0d50472033a06ac07913ba026412287dc811702340428107001a012403c820d03f607e402081470116277404c81ef048a077406a408b810a023413a8107001a01240fd808b00f20c041b7408b84ea097c083800d028e083421e8617047a08cc0458861249622a2045c1070392062c0068513041a018c41b8049198648840878cc3244240b42a1815f213e022c02b415f81a20c741c5406382be041c006848309760234024807903f607240fc8041028e06a432b89dd01320944125824500c506a6283847d011a041c006804900f207ec0fc8275035600fc0129431043214fc3f8823b047e06a20d5c507046a08b411c81a98cc20c840de415f811a141c083800d009201e40fd81f9008209bc0d5815f046a08b411c86610642159c152828682bf041c02081f903f6033a06ac1bd00ae0c0413b80d4812f0db47ad408d820e003404b820d0a26062c046409788fa50aa047c08f05f50236a1583770db643ea045c29f071102160a6800c805f470c2f9402d814e558a006c00d044200b4a4986e5005a010404594310a7614dca49810703f60034042824b03f2090c0ee824703de07c40af820f0392062c0178143060235f2017c6c50a06141c21e802f021e132435381bd101e459426b8309259900be281850700ae0c5c017892d00f2080c05c86b7214d021608381f90082022c0fd808d29ba00340f8815f007e009c241800d0082022c08381f903f602340ee8241247a556c01681ef03e2057c0e4818b073a1bcc2bc87b503ca14ec35b808509910236016803f011a11d404b865f28d5025e0068041005a041c0f7803f073a15e4a1481f102be07240fc818b012e09043f881a903e6140c37241f385a20b6c14041a986a635f40a188870ead025e020808b005a00fc1ce857904b635ec10a8d7c811b041c101802d007e0e742918ce481170864006402d801a086408381fb008207e4107800d03e207bc0dc8205005a08841738523020e08140dc800d041e07ec0e481f90316010410181f103de00b400481f302be0884045809704860774046859d097e1ad499682f90551025e04580090442025c23e81f302be06a41c1923d044a167425f850a844b025c23e81f103e6057c12086f302a20ba40d690fa8353057c2a1808d8dee1b92045c00904420b9c0f9815f0352022c120808c835300240f9815f048602360ee808d0a8610b2046c3830b3a1ad436b88428117140c004847d03e207cc0af86f304b61b341c190b7010b029c0a8402d82be08cc1228249049617b40ee86f3005a197c94081bd19560df4734402d88ea18bc136400d801a010404284750c5e18b4083818b005a004c37b90fa810b0024045402d808200340468085020e07ec0fc80fd001208e411e81a90a463a0c0168fbd1ae634e43008e388353010411380fda8560262046d33f12da022e32a8098801b0214107843d070a003412f82750012022c04f8225011a031c38f87210f461f4c24a8a9513b62a7c933851123510236006800908ea022c05a8225020e07242f0827503f2062c23e82050026009c0a880a71e2226e409282cd05f1022e00981070392003400484750876142413a81fb03f2062c045825d011a50c411380fd28da25ac16b8125058e0be207ec07902a2474429182f706dd023608381c9001a002423a808d0875022e08381c9001a002423a843b011602362ba85792475022e08381c9001a002423a843b0a1208d403e95790a2a062ca188205011609a40a8408ba29625ac85b84c90d0e0e0a006c00d2b9e095c020803f013250ac2ba817d020e07ec0fc818b004a022ca6e8189004e0e0c87d868b1e221ffa045c041013215d4a348041004a02642fa817d010a083c21e83850116145c28a81a8811750ac23e803f020e062c36d86f7032242dc633808d0a8e0542006c0130082041c0c581f902fa0264a1581fb010a022c12681dd001a43ec05381ad0249022e04c90fb0dba3022042c041020e062c07e8085013250ac17890fa810b002413a820f065e242c0428225037902161978085001211d403c827504be097403e815d04c5021607e832f0082083c04280990caa50ac0458475005211f428a877681fb0cbc020824f01fa02642ba8655078a50ac0458475288a053c136c515085a39a207ec24f065e083c042c275047e004c48581bd1ffa050407e8250805b37dc67e8ed51aba397c01680450109093e167824f0026002423a807904ea097c197856704c700fc134820f020e07242f0803f0a2a07e40c5843d02a2029c264812504c606e4136809f016a031c2c08721059a1f4c18b84950e860cdc4ed426d8a2a0cbc12e843b05aa142418b802106d1098e10781070392062c131946884d30024112836484c71a4c28a8151014e1324353916503d233b42f3833b13bd093e020810703160264a1590fb0dba37dc1568d9684530c5c19c884e841f010408381fb03f2083c3ee80cf0cee148a112c0b708e9083e0ae820f046e08d41128ffd11220942112c229041e041c0c581f9039208e411b800902ba) (ReplayFast.packedGroup 6 0x4c004800d00ee518423e800904ea029c8a593271195025e0268049001201e4006846308ba114423282e31765023e0248227009a0154024800900f209d400680410336023c04b845108ca2a6a04bc049001a002403c804d0a4604e2047c03f001a023a026c03f001a0134047c43905c612c410b8399010b15e487d404d828e0154024804d04320972026c0850092002403c827504be0cbc047804d0d1e025c30a404d811e012411780850a260154004807904ea003402080d91c8e354c6ed8def0b120134854875b0e0a060c15c80d51c8616b427e80a90da9035660e856f0b9e4c9c70d811905ed023e024822f010a015413a800d0082023c06c8e471aa6376c6f78589009a42a43ad870503060ae406a8e1a81b302142898055007e01240048275001a03642b785cf04220734129858d034241240ce8c351cde0b44ae282f681b301040068055010a00e4743408f809209d412f808f00920cbc004807904be03648dc877c81b30cbc1af4097a10e02a4a95408f829a275c4ab95eb1539021602a8049001201e413a825f001a118c22e845105c60534041825d065e051c042805706961cf458e96411461021603c845108ba1cf4228845d023e26b41af877d0f02413409b90f3147d020e10c804880ab020c0248237001a002403c805508c60b8c0a681648107020c0428057009208dc006800900f2015423182e3046a00fc13a808f02ca01e42e7846308a211749f984e7001a006c262814101231cf48ce89ac811f021402b8049046e0034004807900aa118c171845108ba15d42b78fed064e1cf2041c08500ae012411b800d001201e402a846305c608b411a803f04ea097c0c8808327e6023c273852305ee025a041c08301e60502041c07908ca11440a68675147652441bf4055809208b411a803f001201e413a800d044e0244a2680550106070c0d081db01b2015c445831d0642141c07e93f70456428a07ed44d02ba029c85b40918092089c1168235001201e413a800d010a015c06c856f0b220bbc0068049001201e411a822d044e021402b80d9046e09d404885ce81b33fb47d783071d9a3b2c31a8ece81af4ca401440918322023c25a81c302820d52042c049045a08d4485405f80822c646e54049807e003404881a3010a017c06b859b0ed20104042809100be035c0c8804903320be415f4049801a024402480850332017c2a180d7032203642cc81930b361fdc03f40d98082120c23e888d01f9035e02080390fb903560a682f680bf0034048808503320124020817d00be4fb43ee854b01aa035c17b83630236036400981ae81b313241cc81da81af010402f800d009205f421b848100820244042854b0fba4fb400681a3009250ac110839904aa05e40ed82d081ab012417c82d30d6643241c1405f801a02440d1808503320124020817d02ba0e0c02f84c30d664fdc3b4405f80820034042809101aa035c03c804902fa05741c184810346066406c825300be060421686dd00721a4416485a481b307b403c40d780f2144c0f640d5801a0354048c08503320034024804102fa00fc9cf839d073211f40fa81cd0122035c0ae838301b2041c260892711ee3a740f88c5b0131041e0ae847d033242bc9108be106020be416481ad0d2103662aa868d0d0e0be414040d7833207340fa804102fa30bc6788c150cae02641c1842d03e2035c26486870dc9035e61784c7092e035c14181ba81af066417b80d7010d024601f800d00920e649cf8091010a01042c881bf0a4633c2048c091001a012406c8109037d0366020808501224e7c2c880790332053413783010bf9034e0df8078812302140cc800d0092004c14885ce811b034c0674085810a023412a800d012208840d140d5803e068a048c04102fa0034024808d219236fc08494690122033e0e286f6812300340249469008205f404690c91b7e04249cf808504aa088404883830b1a06fc03c88b92192033c14c8ae306260c02067c34901b10246343868b0692368a046c085001a0124020817d011a145c012809108fa00fc0848179027e573c12b82e30a9e0884a9680c5034502360468091801a0124a18408d8072021400680490082023408480cf0122068c32b8099039a029c016824728da1f1416b4091829a0e142fa81e922ca0244207943b1fd1033e0068049021251a423e804102fa05440309231019e1b7404c40cf848e0b8c36b952c811b11f40068049008205f40ee81d9021205e40e281cd038e004c14686f70ebe452c16882fa81170344989849c810b00e4020800d007e021412080fd00920e640bc817d01160094a34808d011f164418c408d88fa05741c1808d093a1a1c0c7852500bd02360ae8251032e03ec16c8580811709340068041007e0124120839905c603f423e815d02fa06140c4838304fa51a4344849d0a4a142a042c00d00920104042817d28d2022c0c4808c811700340249469073a11f40848179010a01040be808b011b12740d3408b8b3616642c8831903464fcc11094030fed02160ae800d009201040be832f010a022c0c4838302ba009401f94690de61a2c011408b810a145c197815d001a0124020817d004a22444398057011602341c18197090253cca96408d83220cfc18b408b8a2e05742839469007e0424a4986890a9e05e485b8382810b02140c881890451)))) (q (q (ReplayFast.packedGroup 6 0x5f499680ef0dae0b9c3fa8079264903be008802d020a02f400e800f0032054415b8009043a042c00980fb002e160414a801f024215fc0ec955b008658040ef8ad4817b004404d802d0026041400c85d102a101c600c95371661016e6ba8f99027e03ba016c05b017a00b409185b8805b02f407884cb028a177422d93750f9a437425a802d00e206648b0832f028253cc04f86a9040605e4325869d118905160ad802c81e300b40a180bd028a17742dc850f08b6135c28e87d10f8252f487d80f0828b00b40a2815ba94609e20a2c0bd024700b44da850f04f20c9c56b40f1817a00b409180f1138654f413c40f181e21f3486e802d26c609e2091c0f10fa21f0432584130b7103c600c90eb0e2e02f601682790032016c4e394a30b6d01c613c802c80b7050c0164047816e19d2016c04700b601c40168327024603c2016c0bd00b6058c008801f009600b4184814508b63fa43e687d10fb243743cd87872c8a059c4478893148a277c078873902b60cd436580f70dda544c25286af1a22135419440f1803203c20b3c14521c60cbca51811e828b28e46a08148805b004400981450059058e0b180bd00b6048c0b393431471059e0b1812322d6016a0b1c0bd00b600640b18a45294603c607881be82c702f402d84cd1fd64394a0987d104d61f0483a89df05e650da05ec0130032004405e943f22961394a8486a1031e0002091d43f0082064a05ec05b061202f415e80f18326418c09c40bd80320af40df4071808e016c05e812301e20c9c03840f1802200640b180f10325048e09180192275048e93e9443027102f602d80bd01fb1d4c09b40bd80b602f4061c327026d02f609b807180b60064b11405b803207e4008805b00e250fc25c872b08b64ac427e88fb0fa101c6395845b0a1e006403880010cfe185c1fb858527421bac37886c50d960206197802080b7016c04080aba87e048c8a5408180b602ac04086b9038e18ea02dc0ab1fd21f64392845b0022070c02d8071011222c41758209013e0194061405b81563fa43e68011010207ec1968155084a4e6c30b832f04aa096402d8025017102ae00c845e810300640f9407180320ad4000404782a2006628c8147029a00640b387a0803300640388963017900660238147003213f426f808101fa14aa040c071028e139c27081a480e3051c1a18071003219fa038c34300e2006436a40718686146402781c8808f00641c7814d028e0d0c023872b0e7a258c2ee40478686011c28c81470cfe013c36a4047871e05340a380810e5e127c26e806d034a011c270881f0f3e4ddc1c28204808f051c1c780810e5e1c340238155029a127c03684dd2392185c901809f087a13f40d284e1289e01c4274861523c60cbc90680ab105902063d7879b0f820e3c1d0814d028e020424f84dd00da45ec9bb84b9070a1384102d0f90d264a8427e40818f6605340a380810e4a01b492b40478d8a011a0d2c72b097214441c380ed09121a4c0d2420393c2480a100c5e70ea218520fcc1f909e907ee33f86b90da907e6380804f087d07d627e843f025e07cea0b845e83e308fc004418780d6021a057c18700110126319804880f302bc03c41ef8c66315a0f6c303291d07a6319847483cb0c0cafe41db8c660dc202bc6ef00ad014e0298078836f06dc03c41d986b201e2078c0f100f10736319837483930c8c03c40bd817a01e2040c08100f10176319805c838f114c02b41bf858a015a001c00300f106960d28078837b0c0c10041bb8436015a0d7c30b00ad06b62a880568033006403c41ab92b201e206ec0dd00f1030606080568353154c03c41a7a402015a0d1c8f300ad068642f805682c7015c0b18078803f007c03c4047808e01e204ec09d00ad05a61818168833b0c4402b419b860614ca0adc30302b5066618187a4832f4a2402b419380ae0a2403c4113822601e20c7d28100f1062e31990b0830f18cc83e41838b52015a0c0c633212d0596426805682bf405402b415da88e015a0acc62300f1052e3198f46827309fc02b41378296015a010c02100ad04ce8bc8056823f04cc02b411b8da6015a08cc6d100ad041e14b805681fb1bd403c40f38ce601e206cc67100f1035632f8078816b18a403c40a986060a6204bc6330a45023e1a5805681170d3c02b4083869a015a02cc30306a5015693182e0809b139c10440498b1a173a01fc8192c010026000803f00120e6410b85792a7d002600085130092013401f800904ea00342738055029a051ca6c808300360bb423e93c70ade016499385ce810705dc9e340558092013400688b10866000427383fd0a0a02d401f8275029a01fc00d83450ade00040a6804d0a26012401f800904ea097ca9f925b0f2a0c0404583668003012402a800900f209d400680410002117423280830aea15bc54a80390335020e0068049001201e40008463007e020c0b2839d116205e4103408381060124026823b00420004004808f054e0122047c05706e600a2041c049001201e40008463039a0034284843302c9000602480090a4601240268231047601540048275001a01046598cb51c963e647448fcf1f6a05647688fdd0eb600047e48f7123aa0abc7e84077823a01ca026c039009a015401f8049001209d404780970106097403b85170ade003409e85cf0a4632cc993407782a2) (q (ReplayFast.packedGroup 6 0x765928147003357ac4fd4007800604140a8800716422c94a608278800f00041388003012e3c740828151000e01ac00c94850106047a00cc0bf1531001e00082710032001c5e04019800209c400e91fc801f09d41938ef680070044000846308ba000c0a3814d003222c400786fb109621eca93891a801f0004001843d08c6139c1038027038a06d401681d5039e075c0be83f5001d00b6000843d08c6000c2738207004e06d40a3814d0032013401682dd07fa026c6df808d28d100b60008463087a000c026804109ce081c01381b5038a10b40a3814d0032144c016835b008602fc2f74043a25e0e0a016c00108c610f4001804d012a0022013c001087a118c2738207028e053400c8513004e01340c080ae804f026c0008463087a0434a6c804905ba15b42b5923a80330004228845d0e7a09c40e8400f800210f4231800309ce081c2cf845d029a051c228800f0122008c13883350032027c16e82e32476185c2fa86492a25008e2ee872b25321c4a00cc00104e252148b38a38801f000421e846309ce081c0a681470a26057c130800f008607142c5830100321414641835b0c7e074200cd31302724eb408f400f8a8612040b2800f0d1a04e2007c00102be098423184e7029a051c289843d033e13240688103103251a4026400380021194231845d087a06540ed8701116209c40078207012e1c0400186931782528c14782791469003e000845d08ca1c0423181c31782056c0a84007a90a09e2001ce810dc217ac1ad4001803200b40828151000200b400386932196001c00180190026008c013843d05ca0c6c0bc88b102b21a840078206804f00b400084d9000e1a4c0018fe30fa21f0401392a10e2501460608250804f0004287802d1fc61f4488580230006009c02894f3092203a4b1591bf07f2179c032828502f2022417f40518002004c01180270006001c35186a1002200b47f187cd022a1b541fb8279031e4444004849123a2027c2498ab702f1009e000802d1fc61f443e084d9297a001a011c001000e1a4c0018149298618ea00ec09f23a100060018019003a190423e81f9005a10fc26f8741000e1a4c00886a10d464a84409881b21ba1c8401180ff004e0cbc0a0809f29e6063c33a80012b7a0c92013c0110a2e48348b086c5010604cc7ef809b035a02cc060802680470064001802d003f07e408281e704f1007600c8003087e00b4a4f8700801f06dc0698382800f007400f86e50d9a1b9c001801902aa195c0288043000e06dc06c82e50045001e00e801f0dce001c06a800300320ad418d800f005a04141808db11e620a8c7a84023805a04140114007803e055432b86e50d9a0144021801d002200b4082800902e215fc180805300da2f6c0034053803a00b40828011003e055432b86e50d9a01440218301001e13fc0b6843d0aae1b140af808900a601ac003807900fd014e00180190bce1d0c39f87470e8a1a3c13986ab026213b430f861d0ece1a5c3f0405182aa007400f923b0dce057c0088003005a006405a800900a205c4029817300e2019403580310e86132c0bc8953061244d418b4071803e48ec00e8155016a1b9c028817100a60044004800f02be00b40828071006e01fc6bd8079837a4ffa038c1730062254c17b808680a7006401681050a5a053c05b815080a3000c01681050032034c06c82e5004701b45ed9048803b007c37286cf0d9a004400c810b0cae048400e8023086e063c06e8171125e06aa011c01102d615fc01c955a803b004400f810b0cae003c37286cd005a041400e804302d60bec140401d803200b40828151016a062400f80110216195c04d800f1af6008c10e8256801f003c00f86e50d8a057c00c8011000600b4028806500da01ac034801d0bce20d43a1873f0e8e1d1435592991fc6143c09886150f9a1f3c976855b21ba1e8c37594f31396160c347936b0d2e456200ec00f02c2007c37286cf0d9a00440858121003a078c0f0816b031a10da028c00f02c2004402880530216048493a800f02c2004400f815f0dca1b34029810f0136014404386cf0a06141c001802d020a00640b581e5086e005c84880dd2c020c6c0b982db02f63dbc6d882b11ea1014e0288087005a041400f86e50d9a057c008809b00fe005c7844051805a0414180801d803a004400f86e50d9a003c16382c902c2042c09081dd043a06a200ec011003e1b94366802501360064016810502a2003c16582c702820b3416481610d9e1b9c01c805100fe04840e580530afe03541d88304801f007c0384003803e000c007801d00e3057c37286cd01510076001800f005a041400c815118d609e2007c02d020a006400182fb003e00446d18041043a0a4c0cb9311064e30fc7978f4f1b5e3aac06f80db0556176c1868071071a116c4024003826e02f407d800f003a005c0168013002204141938581052a01e4180807f1eb6021c0368003036e034c0798175008605f424e4003805a041400c8079060202f400b800f00fe021c0368187064e3d6c00980fb003a160414a8151003e012c00880031ea60b6416f89cb10121e147ab4079817a004c00780fb003a005c2c08295003200b40828151003e00440858079013205ac0c28351022501e6008810b017a004c00780fb003a005c2c08295005a0414030801902a2007c10e82b729e6) (ReplayFast.packedGroup 6 0x5743e785f5260d008e0038fe90f9a437428784fb09f243a437686b109d1007e0038023004a01b401b801f070e001c0008053209200ec00e8fc0803f001c01b801f004a1374011810502a2014c32093750f9a0454a7980a90d9100de003802300a600940008043006e00fc0438675017e1b5201bc007004604140a8801f004a0004029835123a2092c00e8f99265200da021c023020a0544a79801e807f00747e7401f800e008c012800100da1374082806102a2014c02186cb00aa011c00f850f26ea44d43e8879b225202dc035861700fa10e425884c3042600fc411864680d7001c01284dd00861b2c00f850f226a014c9ba87cd21ba48942484055800e008c04384ed01de07fa023c007004619d433c850f2269010e0118105006100de003802300a60094000801100da04140a88d430116008419e811b034e00dc0589600806309e40a84025800e008c082815100a6009401880430a1e011c18b873904f1011e00380430a1e00c4488810f0921010e018801f8046007a018c007004a008c082815100a64744a79809f00621d0c33a809100d604044f24031821604c43474025800e008c00e8047020a0544029801104f209d403d80310b3e4db4021808d105e1ec40128145026a19d478e80bb01e10096011810502a209e403d8047003a00c400882750b3e4db4021808d105a1dc435594f3004a07fc04d80e9067e0b0402a828b23d102368ca80d503fe53cc33a4043800e137c36580530a1e4dd455f87cd065e43740218095244901ee00386cb004604140a88053087e143c26c9375226a1f34248810329e61b52018c007004604140a882790022014c61e803103fe0d44a79814501ae372c10e8b18806329cc003401b80360034018404791760194011810502a201ec023808d065e022c0568007004604140a88053017a458409140bd905a20c488590f71fc607fca27843e815b004413a815111760234045813d017a00740b482d6811b00447fe801304a1011e0038023020a0544029809f027604fc046871d0e4204043e98fe3008d01ee003801100f6008c082815100a6474413c94f306a209d4056801d028a3e64994810d056e087c725408d800e014c63e81408047001c0a380d1004603cc00380df028e034401184d30a2211ec02981052bba023408885e7012201ac8cb904909222f6c09b88b1068205bc961872c8223001c0a380d10046577404680df0222139c0a788b102b201040e7820882b3001c0a380d10046577400880df022202340a7805302b2075c039415981360262088c111000d037e003814701a2008c06f80f3a93e13f206fc007028e034401185112bba0394046820d070e037c0fe40d1800e00440a384e100260344032806b00da03cc294800d2506218c071835d040103ce00380d100ca1384036806b02b257742f380130022014c289810501e5056600380d100da01ac03281470026138400880530a26041430a80f38926010403981f705f50346003805301a2412401c939281a300440069392811b001c00884fd0daa03cc068808182320202011c0070c761d4425c40078046051c011800702b21774380808d0f9a43740ad870b232a09e20adc00702b21774380802329e6474439e809f0261008e00381590bba1cac07280110e26008c35581190342008409c870b065e0a2c97b4159800e05340a1845e82ab070c1764123a9e6465424841138002003419240718246044c1568e511cb201c472b410d9f320ab46e54099841a0d12024c04900de133c1c38fe701320434159879f0eaa06c20a7c4e7041a22c4103414b916205120a4c73104f102ce0038fe90fb21e1c04480fd06bd001e00380b30292000c39a833901c228e20a4c27906620bd40708143136902ce0598007178202240a48bc514690526044814310d226c207ec32f0662047a059c0b3000e02240a68147128221a451c40b3800e0224b204007800e02cc0a4814b136203f40a38940829704dc0a681430ea628d20a4cb21029a25da059c007016625dc0a486b9164905260a189fa8167001c0598149026d02ce0a5813680a3004409980b300a1052e00194c11369052628c80052a7a0522002c01322960014351801d051900060f78000828b07a40004135839a000202ec05d000104c6226800082470a1c000409381260002090c3af0001044e4ec800081cf039c000410f963e0002086c3c70001042e97580008207110c0004101aade000207dd0bd000103ce3d6800081e3487400040ef88920002070cacd000103765cb800081b72ec400040d98316000206ac4a10001034e52a800081a304d400040c3a372000205fd08d000102f60a58000816b107400040afa2620002054d13d000102668638000812f4b6c00040958c7a0002048c26f000102367f28000811309c400040878c36000203fc5f7000101e62fc800080e318d4000405388ba0002024c5af000100b62d58000804f1934000401d812e000200cc64f0001001e0038019005a2c9200cc007028e009c00082710031001e0038105009200740a84049800207a402484df00a601c406182ba80e300041388a351fe204da029c00129e607a2024c00317820124a798a388093099c09b40438202000200ec00104e2230c59080e11649001e0008271000e0074013802d828e28e444b8136804f00041389485026d))) (q (ReplayFast.packedGroup 6 0x6c2cf8013001a50fc0a18a4100aa292435d881f0f0e0052009c1c305da08248a5804114b60a82000c1430001001601280f5002e002c0098005030600060a68001001200940058023147602ac52082170065001601280170016009c00181c302ee00ac0aa82092296001402090a1054100ae0128027029a051409b801102ee070c00d800b01ea0494374802f002214540bb81c300360a0c01e81c108523612012c011004e004c011814d02860994015809b014e09442c084830182041c50080370002070c0128124806f00240358a3a804b00440098145004a145400d803d26260ff41c181b505f100ae0a680230026050c01380550056000401b402b802209944448885006a000c00490491dee36ec51d80b9005635a41288219044e011405180cd1d6e012c383875d27e900de00881c3029a009c011814300aa00d400680250226006c52080110052004c05382d700ba04940e98cef18d6519a013c143004e008c0a68039287e290400180750002013401b40278022009c0a68013000600ec08e8043028a3d4402a81190341010e01380f7029a008c00980350a2a0024012800102f65234a6d827b003a292403b815c804f008c0a68065140200d400180cb0e421e0c0134037807204747b240338086133c026807900be01fc1588488804f021c0074023804604dc01f8055004e01ba011c14300220224502803f012e1f643c3803500f602040074005829a001200cc019006e1f643c3803500fa003a00cc091025e20ac00880850066013c00e923724fa05743be88010bea06bc0318003006a006478e8aa70b3e008a042c04f166204dc01a8084812300d40484093841a0022048c0850a32013c0a6813702720a2c4508980811b000c01a808b80aa520200fc149003d0226059801e810f03f400f4085861e007a02dc05b003d001e17e800680ff03b4003407d8676007a03dc093003d01e6090800680ef521400f4073891a001a038c0e1003d01be06e801e80d7034c00f406391fe007a030c751000d013e027800680bf4ab40034059a2d2007a029d03d003d01361c380068093104400340438a22001a01fc50f000d00d6044801e80670cdc00f4027866a007a00ac361003d003e1af801e8013001c00f803f001e00540a88011013622c40298089029e167c00482e305ba00d430b850907fa009c40582750e46032c032804d0132010c0194009801e005401f8151029e007c003800f00a6005401f81510112167c04f80c70e4a20340138617002222c4024800900990126003801f00a6022485a81d703aa3b9a01fc0b7007e004404d403f801e0b741ff8dd5028e007400f800700a6022478e8dcb04462c6200ac00f1162070c00a8209041648fc003805300ed005600781c3116200546df8206802b004400781b9229611f40e188b10a2a081c00980a72626031418f8e68801f001c0078143029a014c00a803f287e007402f403f800e004402980f9007e0cbc00f800700a6022402c838701ce3c3413a804913b50166003801f00a602245978a40807f00441bc801f064e0cd47bf400f802a01840a38007003e0054030801100a60224a79803f001e0162030c007003e018c008805301120184007813680c7001c00f801100a6022417d8ee700c6346407d806f04ea24d2031c007003e014c17d80891dce004413a8bda80c3001c0298bdb209226cc036893480b3001c0298bdb209226cc036831712b6011e8f38006806b04b49c880d9247500ce32b80cf0dc9005601a8033002a00441114015803e001c02980891dee3c5c6ce80790082026c1588ee71e361ba446b8014806b4bfc019c0350022089c003801f00a600d40088033001207c403180470a12008419983271efd011e16e8435021203e42588084806b001c00f8053011200d2021c01f000e15d4029808928d21b7478e4033800e007c0298089006600d67008ef7055a3672019c0110086089c003801f00a6004404480331f0e38a46b4804b06f6054c01a80a5014201fc10c8dbb1d6e07ac3ad87030566033407582a11f2e428483381368067001c02980331c76001c02982ad1b8900ce003805300aa016405280a1006639141568dc680670044196800700220dec0298073054200cc0a98035055e0ab46e48d930d161e240ce875b0c0e0a6a019c00700a60a84039837b008e37bc6c1875b02ae00cc15887031c9203340bf40599aa60ab46a64055864e007a021c01f000e014c04f808900860ccc0959266808f001c02988c104321e246f740438476047a011c0250002008a01fc1a3016e1424099808b03660cf201dc48304a100de7f48006804b00040a5402383860e0400d401f800e007c0a18023004a066c02c814d0006004401b8fb5001a50fc01d851103ea1a7c0fc4037803e053400e4025800e007c07b8013004a070c0a680030286008c36581f5003a07e435586b909ae4e742878037263219fc3e6832f0a2a22c486e86eb0c2e523401f86b50322536c24181ec807f09ec07186e7250e15ec0384025803e05340a1802303ea07e435580ae803f007c01f8147004900fe0038023003e000c2db850f006e4a9439c86a9093e53cc2cb403b829a008c32080db028612e201bc0070a1e0fdc05a40258a321e82011c01f04f2008c28c814d0f41008e0038137023e0cbc13c81f9000600742878fe90046) (q (ReplayFast.packedGroup 4 0x51c0058001000e002419780350006003c3be811700da024c006800b0002000c01a800500120cbc007811700da024c3be800729fe0cbc061808f13f900360618a3e800f002c000800500120cbc01a800301ca01840078059001a1df43bf811709e213ec09381290bea37d43d185bb00da019c034815f01261a4c4918073000d003600080e5006a000c00780590efe13c427d87a300910016005800d0006001400a400d811a002a004c0110016003401a800300260464161822104320574294800918c2015c2854013801600d400180130115001600280111179004e0028011117a004c0058003002b0154a3a40138022002c01a80030586088410c815d0a523b9a006c5130017001400582fb003a3d6c02a80050061002e09b801d00aa00a2002c105000300440058119034200640008005001a250c0358938801b0044005811900420cbc0008019000a252c01a8071128e024c01684db00a5002e00c80050002252c01a8076800b051c0088005006a000c0008279001600fc00680c9065e007c9498980801b0004023883a80170014000801f12f900160a394f3003a001407f814506a2000c7cc80351e3a05041189328800b000c04e80510266020c0a2809f0376016a000c0190022008c0a68003006a009c012800b002e001400081c302ee) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37504 : (runProg 6 (evenMask 217) (s37504,get4 s37504 0) p37504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s37504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1097,Z5253,Z1097,Z1097⟩,⟨(R u109 Z1936 109),(R Z6186 u74 74),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2758 u62 62),Z7428,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z189 u72 72),Z4230,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1238,Z5377,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6552 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2891,Z7540,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z558 107),Z4572,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5658,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6820 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7659 u64 64) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z960,(R Z4999 u124 124),Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5768,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R Z7194 u74 74),Z2575,Z2575⟩,⟨Z3616,(R Z7771 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1131 70),Z5273,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2020 u47 47),Z6330,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2810 u23 23),(R Z7451 u28 28),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),Z4276,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u26 Z1312 26),Z5404,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2216 43),Z6610,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2978 126),(R Z7577 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 Z610 80),Z4656,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z5682 u102 102),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6846 u28 28),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3395,Z7679,Z3395,Z3395⟩⟩,⟨⟨Z995,(R Z5021 u102 102),Z995,Z995⟩,⟨(R u43 Z1789 43),Z5797,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2633,(R (R Z7237 u64 64) u74 74),Z2633,Z2633⟩,⟨Z3671,(R Z7791 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1185 87),Z5298,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2051,(R Z6410 u28 28),Z2051,Z2051⟩,⟨Z2852,(R Z7473 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z372 8),Z4476,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1383 u28 28),Z5457,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2237 107),(R Z6738 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7604 u64 64) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4929 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u63 Z1588 63),(R Z5714 u124 124),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2511 113),Z6872,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z7701 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1024,Z5043,Z1024,Z1024⟩,⟨Z1859,(R (R Z5829 u102 102) u124 124),Z1859,Z1859⟩,⟨Z2661,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2661,Z2661⟩,⟨Z3719,(R Z7822 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,Z5352,Z1212,Z1212⟩,⟨(R u8 Z2067 8),Z6470,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2875,(R Z7502 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z512,Z4538,Z512,Z512⟩,⟨Z1403,(R Z5483 u102 102),Z1403,Z1403⟩,⟨(R u107 Z2269 107),Z6790,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7642 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4955,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5739,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7109 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R Z7746 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z1040,Z5210,Z1040,Z1040⟩,⟨Z1880,(R Z5992 u28 28),Z1880,Z1880⟩,⟨Z2705,Z7408,Z2705,Z2705⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5259,Z1104,Z1104⟩,⟨Z1960,Z6296,Z1960,Z1960⟩,⟨Z2764,(R Z7433 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z194,Z4235,Z194,Z194⟩,⟨(R Z1253 u72 72),Z5383,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2176,(R Z6572 u94 94),Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R Z7556 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z580,(R Z4580 u124 124),Z580,Z580⟩,⟨Z1469,(R Z5664 u102 102),Z1469,Z1469⟩,⟨(R u109 Z2325 109),Z6825,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,Z7664,Z3327,Z3327⟩⟩,⟨⟨(R u87 Z969 87),Z5005,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1754,Z5774,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R Z7205 u28 28) u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3620,(R Z7777 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u70 Z1140 70),Z5279,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2026,(R Z6346 u64 64),Z2026,Z2026⟩,⟨(R u87 Z2820 87),(R Z7455 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z309 8),Z4286,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1316 26),(R Z5412 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2224 43),(R Z6626 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3002 43),(R Z7587 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4680,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1521,Z5693,Z1521,Z1521⟩,⟨(R u80 Z2481 80),(R Z6851 u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3433,Z7683,Z3433,Z3433⟩⟩,⟨⟨Z1002,Z5025,Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R Z5804 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2643,(R Z7242 u74 74),Z2643,Z2643⟩,⟨Z3677,(R (R Z7796 u64 64) u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1189 87),(R Z5304 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2055,Z6422,Z2055,Z2055⟩,⟨(R Z2862 u64 64),Z7477,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4496,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1388,(R Z5461 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2241 107),(R (R Z6755 u74 74) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7612,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u80 Z813 80),Z4933,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u87 Z1603 87),Z5720,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2515 113),(R Z6877 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R Z7711 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1028,(R Z5051 u124 124),Z1028,Z1028⟩,⟨Z1864,(R Z5844 u124 124),Z1864,Z1864⟩,⟨Z2670,(R Z7281 u74 74),Z2670,Z2670⟩,⟨Z3739,(R Z7836 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4196,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u8 Z1217 8),Z5358,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2081,Z6478,Z2081,Z2081⟩,⟨Z2879,(R Z7511 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z522 43),(R Z4544 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,Z5489,Z1410,Z1410⟩,⟨(R u107 Z2275 107),(R Z6797 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u63 Z3229 63),(R Z7647 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z921,Z4960,Z921,Z921⟩,⟨(R u80 Z1659 80),(R Z5747 u124 124),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2532 49),(R Z7139 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3553,(R Z7754 u28 28),Z3553,Z3553⟩⟩,⟨⟨(R Z1064 u23 23),(R Z5214 u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,Z6010,Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7413 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z5263,Z1113,Z1113⟩,⟨(R Z1967 u6 6),Z6304,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2775 126),Z7438,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4242 u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1292,(R Z5390 u102 102),Z1292,Z1292⟩,⟨(R Z2202 u110 110),(R Z6584 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2942,(R Z7563 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z589 u28 28),Z4608,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1483,Z5668,Z1483,Z1483⟩,⟨(R u45 Z2334 45),Z6833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7669,Z3352,Z3352⟩⟩,⟨⟨(R u87 Z980 87),(R Z5009 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1772,(R Z5780 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R (R Z7218 u74 74) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3639,(R Z7782 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1177 87),(R Z5285 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2038,(R Z6364 u28 28),Z2038,Z2038⟩,⟨(R Z2834 u127 127),(R Z7459 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u87 Z343 87),Z4332,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1326 26),(R Z5446 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2228 107),Z6658,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7596 u28 28) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4700 u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1573,(R Z5699 u124 124),Z1573,Z1573⟩,⟨(R u49 Z2495 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3439,(R Z7691 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z1015 u28 28),(R Z5031 u102 102),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1833,(R Z5817 u102 102),Z1833,Z1833⟩,⟨Z2648,(R (R Z7251 u28 28) u74 74),Z2648,Z2648⟩,⟨Z3684,Z7804,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1194 87),Z5317,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2059 8),Z6434,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2867,(R Z7482 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5467,Z1392,Z1392⟩,⟨(R u43 Z2245 43),Z6780,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7622 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4942,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u87 Z1615 87),(R Z5726 u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2519 113),(R Z7073 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R (R Z7735 u28 28) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1032,Z5198,Z1032,Z1032⟩,⟨Z1870,(R Z5857 u124 124),Z1870,Z1870⟩,⟨Z2677,(R (R Z7291 u64 64) u74 74),Z2677,Z2677⟩,⟨Z3760,(R Z7842 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,Z4212,Z161,Z161⟩,⟨(R u8 Z1221 8),(R Z5365 u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6490 u64 64),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2883,(R Z7526 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z542 107),(R Z4560 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1445,(R Z5496 u124 124),Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R Z6805 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7651 u28 28) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4991,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1669,Z5756,Z1669,Z1669⟩,⟨(R u113 Z2552 113),Z7146,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,(R (R Z7758 u28 28) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u87 Z1071 87),Z5218,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1888,(R Z6102 u74 74),Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7418,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1124 70),(R Z5269 u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2006,(R Z6316 u94 94),Z2006,Z2006⟩,⟨(R u63 Z2789 63),(R Z7445 u28 28),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4256,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1302 u90 90),(R (R Z5394 u102 102) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2210 43),(R (R Z6597 u64 64) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2956 26),Z7570,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4636 u102 102),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1507,Z5676,Z1507,Z1507⟩,⟨Z2435,(R Z6842 u28 28),Z2435,Z2435⟩,⟨Z3385,Z7675,Z3385,Z3385⟩⟩,⟨⟨Z989,Z5015,Z989,Z989⟩,⟨(R Z1780 u102 102),(R Z5791 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z7228 u28 28) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3653,(R (R Z7786 u64 64) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1181 87),(R (R Z5289 u102 102) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2047,(R Z6400 u64 64),Z2047,Z2047⟩,⟨Z2844,(R Z7467 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z348 u72 72),(R Z4358 u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1360,(R Z5451 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z6694,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3073 u64 64),(R Z7600 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z750 u47 47),Z4925,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1579 63),Z5710,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2507 113),(R Z6862 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R Z7696 u28 28) u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1019,Z5037,Z1019,Z1019⟩,⟨Z1850,(R Z5823 u102 102),Z1850,Z1850⟩,⟨Z2652,(R (R Z7257 u74 74) u94 94),Z2652,Z2652⟩,⟨Z3710,Z7809,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1198 87),Z5321,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2063,(R Z6448 u64 64),Z2063,Z2063⟩,⟨Z2871,(R Z7487 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u26 Z469 26),Z4532,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1397,Z5474,Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z6786,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3186 126),Z7628,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4946,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5733,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7098 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3519,(R (R Z7739 u28 28) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1036,Z5202,Z1036,Z1036⟩,⟨Z1876,Z5976,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7402 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3764,(R Z7850 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z182,Z4220,Z182,Z182⟩,⟨(R u87 Z1231 87),Z5373,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z6536 u28 28) u94 94),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2887,(R Z7534 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5653,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2309 45),Z6812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3306 126),(R Z7655 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z936,Z4995,Z936,Z936⟩,⟨Z1678,(R Z5762 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2556 113),(R Z7190 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,(R Z7764 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u87 Z1083 87),Z5249,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1898 45),Z6162,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2750,(R Z7424 u28 28),Z2750,Z2750⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,Z5254,Z1099,Z1099⟩,⟨(R Z1939 u102 102),(R Z6190 u74 74),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2759 u62 62),Z7429,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z190 u72 72),Z4232,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1240,Z5378,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6558 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2892,(R Z7545 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z559,Z4574,Z559,Z559⟩,⟨Z1466,Z5659,Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z6822,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,Z7661,Z3321,Z3321⟩⟩,⟨⟨(R Z962 u23 23),Z5002,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5769,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7196 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3617,(R Z7772 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1133 70),(R Z5274 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2021 u47 47),Z6332,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2816,(R (R Z7452 u28 28) u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z304 8),Z4278,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u26 Z1313 26),(R Z5405 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2218 43),Z6614,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z2989 126),(R Z7578 u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z611,(R Z4661 u124 124),Z611,Z611⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5683 u102 102),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6847 u28 28) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3397,Z7680,Z3397,Z3397⟩⟩,⟨⟨Z996,Z5022,Z996,Z996⟩,⟨Z1807,Z5798,Z1807,Z1807⟩,⟨Z2636,(R (R Z7238 u28 28) u74 74),Z2636,Z2636⟩,⟨Z3672,(R Z7792 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,⟨(R u87 Z1186 87),Z5299,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2052,(R Z6414 u94 94),Z2052,Z2052⟩,⟨Z2853,Z7474,Z2853,Z2853⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R Z4482 u102 102),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1384 u28 28),Z5458,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6739 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7606,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4930,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u63 Z1591 63),(R Z5717 u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2512 113),(R Z6873 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R Z7703 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1025,(R Z5044 u124 124),Z1025,Z1025⟩,⟨Z1861,(R (R Z5832 u102 102) u124 124),Z1861,Z1861⟩,⟨Z2664,(R (R Z7271 u64 64) u74 74),Z2664,Z2664⟩,⟨Z3722,(R Z7829 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,Z4191,Z139,Z139⟩,⟨(R u8 Z1213 8),Z5353,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2068 8),Z6472,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2876,(R Z7503 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z516 43),Z4539,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1404,(R Z5484 u102 102),Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R Z6792 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7643 u28 28) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z883,Z4956,Z883,Z883⟩,⟨Z1656,(R Z5740 u124 124),Z1656,Z1656⟩,⟨(R u49 Z2529 49),(R Z7117 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,(R (R Z7747 u28 28) u64 64),Z3533,Z3533⟩⟩,⟨⟨Z1041,Z5211,Z1041,Z1041⟩,⟨Z1881,(R Z5994 u94 94),Z1881,Z1881⟩,⟨(R u113 Z2708 113),(R Z7410 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,(R Z5260 u102 102),Z1106,Z1106⟩,⟨Z1964,Z6298,Z1964,Z1964⟩,⟨(R u126 Z2769 126),(R Z7434 u28 28),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,Z5385,Z1254,Z1254⟩,⟨Z2177,(R Z6574 u94 94),Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7557,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4592 u102 102),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1471,Z5665,Z1471,Z1471⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6828 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3328,(R Z7666 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z970,Z5006,Z970,Z970⟩,⟨Z1755,Z5775,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7207 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,(R Z7778 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u94 94),Z5280,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2029,(R Z6348 u64 64),Z2029,Z2029⟩,⟨(R u87 Z2823 87),(R Z7456 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z326 u23 23),Z4296,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u26 Z1317 26),Z5443,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6628 u64 64),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7588 u28 28) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4684 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1524 26),Z5694,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2482 u110 110),(R Z6852 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3434,(R Z7684 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z1005,(R Z5026 u124 124),Z1005,Z1005⟩,⟨(R u107 Z1827 107),Z5807,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R Z7246 u74 74),Z2645,Z2645⟩,⟨Z3680,Z7797,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4090 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1190 87),(R Z5307 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2056 8),Z6426,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2864 u64 64),(R Z7478 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z4502 u124 124),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1389,Z5464,Z1389,Z1389⟩,⟨Z2242,(R Z6758 u74 74),Z2242,Z2242⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7618,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4934 u124 124),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u87 Z1609 87),Z5721,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2516 113),(R Z6880 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R Z7732 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1029,Z5193,Z1029,Z1029⟩,⟨Z1866,(R Z5847 u124 124),Z1866,Z1866⟩,⟨Z2673,(R (R Z7282 u64 64) u74 74),Z2673,Z2673⟩,⟨Z3756,Z7837,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4206,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1218 8),(R Z5360 u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨Z2880,(R (R Z7522 u28 28) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z525 43),Z4554,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1411,(R Z5491 u124 124),Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z6800,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7648 u28 28),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z922,Z4961,Z922,Z922⟩,⟨Z1660,(R Z5753 u102 102),Z1660,Z1660⟩,⟨(R u113 Z2549 113),(R Z7140 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3564,(R Z7755 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z1065 u23 23),Z5215,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,Z6012,Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7414 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u6 6),Z5264,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1968 u6 6),Z6306,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u126 Z2778 126),Z7442,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4243 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R Z5391 u102 102),Z1293,Z1293⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z6586 u94 94),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2946,Z7567,Z2946,Z2946⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4612 u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1489,(R Z5669 u124 124),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6839 u28 28) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3357,(R Z7672 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u87 Z981 87),Z5012,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1773,(R Z5783 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2612 113),(R Z7221 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,(R Z7783 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1178 87),(R Z5286 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2043,(R Z6368 u94 94),Z2043,Z2043⟩,⟨Z2840,(R (R Z7460 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z344,Z4345,Z344,Z344⟩,⟨(R u26 Z1327 26),Z5448,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2229 107),(R Z6670 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7597 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4712 u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1575,(R Z5702 u124 124),Z1575,Z1575⟩,⟨(R u49 Z2498 49),Z6856,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3460,(R Z7693 u28 28),Z3460,Z3460⟩⟩,⟨⟨Z1016,(R Z5032 u102 102),Z1016,Z1016⟩,⟨Z1837,(R Z5818 u102 102),Z1837,Z1837⟩,⟨Z2649,(R (R Z7253 u28 28) u74 74),Z2649,Z2649⟩,⟨Z3688,Z7805,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1195 87),Z5318,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2060,Z6438,Z2060,Z2060⟩,⟨Z2868,Z7483,Z2868,Z2868⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4520,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1393,Z5468,Z1393,Z1393⟩,⟨(R u43 Z2246 43),Z6781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3150 109),Z7623,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4943,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u127 127),(R Z5727 u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2520 113),Z7076,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3512,(R (R Z7736 u28 28) u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1033,Z5199,Z1033,Z1033⟩,⟨Z1873,(R Z5863 u124 124),Z1873,Z1873⟩,⟨(R Z2678 u124 124),Z7398,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3761,Z7843,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z165,Z4214,Z165,Z165⟩,⟨(R Z1223 u23 23),Z5367,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6492 u64 64),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2884,(R Z7527 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z545 107),Z4562,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨(R u45 Z2306 45),Z6806,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7652 u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z932,Z4992,Z932,Z932⟩,⟨(R u80 Z1670 80),Z5757,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2553 113),(R Z7151 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,(R Z7759 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u87 Z1072 87),(R Z5219 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1889,Z6118,Z1889,Z1889⟩,⟨Z2731,Z7419,Z2731,Z2731⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,Z5270,Z1125,Z1125⟩,⟨Z2008,Z6320,Z2008,Z2008⟩,⟨(R u63 Z2795 63),(R Z7447 u28 28),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4270,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1304 u90 90),Z5398,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2961 26),Z7572,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z599,(R (R Z4638 u102 102) u124 124),Z599,Z599⟩,⟨Z1510,(R Z5677 u124 124),Z1510,Z1510⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6843 u28 28),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3388,Z7676,Z3388,Z3388⟩⟩,⟨⟨Z990,Z5016,Z990,Z990⟩,⟨Z1781,(R Z5792 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R (R Z7229 u74 74) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3654,(R Z7787 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1182 87),Z5293,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2048,Z6402,Z2048,Z2048⟩,⟨Z2846,Z7468,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z359 8),(R Z4360 u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1371,Z5454,Z1371,Z1371⟩,⟨(R u107 Z2234 107),(R Z6706 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7601 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4926,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u63 Z1582 63),Z5711,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2508 113),(R Z6868 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7697 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1020,Z5038,Z1020,Z1020⟩,⟨Z1853,(R Z5824 u102 102),Z1853,Z1853⟩,⟨Z2653,(R (R Z7259 u74 74) u94 94),Z2653,Z2653⟩,⟨Z3712,Z7812,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4110 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1199 87),Z5322,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2064 8),(R Z6456 u28 28),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2872,(R Z7488 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u26 Z473 26),Z4534,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1398,Z5476,Z1398,Z1398⟩,⟨(R u43 Z2250 43),Z6787,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3189 126),(R Z7629 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4947,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5734,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z7103,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1037,Z5203,Z1037,Z1037⟩,⟨Z1877,Z5978,Z1877,Z1877⟩,⟨(R u49 Z2688 49),Z7405,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3765⟩⟩,⟨⟨⟨Z183,(R Z4222 u102 102),Z183,Z183⟩,⟨(R u87 Z1232 87),(R Z5374 u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6538 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2888,(R Z7535 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z554 107),Z4569,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5654,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),Z6814,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7656 u94 94),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z957 u23 23),Z4996,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5763 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7191 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,(R (R Z7765 u28 28) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z1093,(R Z5250 u102 102),Z1093,Z1093⟩,⟨(R u45 Z1899 45),(R Z6168 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2755 u62 62),(R Z7425 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,(R Z5255 u124 124),Z1100,Z1100⟩,⟨Z1949,(R (R Z6198 u74 74) u94 94),Z1949,Z1949⟩,⟨(R Z2760 u62 62),Z7430,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z192 u72 72),Z4233,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1242,(R Z5379 u124 124),Z1242,Z1242⟩,⟨Z2155,(R (R Z6566 u28 28) u64 64),Z2155,Z2155⟩,⟨Z2916,(R Z7551 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨Z1467,(R Z5660 u124 124),Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z6823,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3322,Z7662,Z3322,Z3322⟩⟩,⟨⟨(R u87 Z967 87),Z5003,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1731,Z5770,Z1731,Z1731⟩,⟨(R u49 Z2578 49),(R Z7200 u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3618,(R (R Z7775 u64 64) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R Z5277 u102 102),Z1134,Z1134⟩,⟨(R Z2022 u47 47),Z6334,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u87 Z2817 87),(R Z7453 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z305 8),Z4280,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u26 Z1314 26),Z5408,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2222 43),Z6618,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7579 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4664 u124 124),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R Z1518 u77 77),(R (R Z5684 u102 102) u124 124),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u80 Z2479 80),(R Z6849 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3399,(R Z7681 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z999,Z5023,Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z5799 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2639,(R (R Z7239 u74 74) u94 94),Z2639,Z2639⟩,⟨Z3674,(R (R Z7793 u64 64) u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4082,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1187 87),(R Z5300 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2053 8),(R Z6416 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2856,Z7475,Z2856,Z2856⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4493,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1385 u28 28),Z5459,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2239 107),(R Z6747 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z7608,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4931,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1599,Z5718,Z1599,Z1599⟩,⟨(R u113 Z2513 113),Z6874,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R (R Z7704 u64 64) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1026,Z5047,Z1026,Z1026⟩,⟨Z1862,Z5838,Z1862,Z1862⟩,⟨Z2666,(R Z7272 u74 74),Z2666,Z2666⟩,⟨Z3733,Z7833,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨(R u8 Z1215 8),(R Z5355 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2069 8),Z6474,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2877,Z7507,Z2877,Z2877⟩⟩,⟨⟨(R u43 Z519 43),Z4540,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1407,(R (R Z5485 u102 102) u124 124),Z1407,Z1407⟩,⟨(R u107 Z2272 107),Z6794,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7644 u28 28),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4958 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u80 Z1657 80),Z5743,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2530 49),(R (R Z7128 u28 28) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,(R Z7748 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z1042,Z5212,Z1042,Z1042⟩,⟨Z1882,(R Z5996 u94 94),Z1882,Z1882⟩,⟨(R u113 Z2712 113),Z7411,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z5261,Z1108,Z1108⟩,⟨(R Z1965 u6 6),Z6300,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2771 126),(R Z7435 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4240,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1255 26),Z5386,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2178,(R Z6578 u94 94),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7558,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4601,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,Z5666,Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R Z6829 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,Z7667,Z3339,Z3339⟩⟩,⟨⟨Z971,Z5007,Z971,Z971⟩,⟨Z1756,(R Z5776 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7215 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,(R Z7779 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1175 87),Z5281,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2032,Z6350,Z2032,Z2032⟩,⟨(R u87 Z2829 87),(R Z7457 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4304 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1324 26),Z5444,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2226 107),(R Z6650 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),(R Z7589 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z638 45),Z4696,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u26 Z1530 26),(R Z5695 u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2490 49),(R Z6853 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3436,(R Z7686 u64 64),Z3436,Z3436⟩⟩,⟨⟨Z1008,(R Z5029 u102 102),Z1008,Z1008⟩,⟨(R u107 Z1828 107),(R Z5808 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,(R (R Z7247 u64 64) u74 74),Z2646,Z2646⟩,⟨Z3682,(R Z7802 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4092 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1191 87),Z5315,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2057,Z6428,Z2057,Z2057⟩,⟨(R Z2865 u64 64),Z7479,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z406,(R Z4504 u124 124),Z406,Z406⟩,⟨Z1390,(R Z5465 u102 102),Z1390,Z1390⟩,⟨(R u43 Z2243 43),(R (R Z6763 u64 64) u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7619,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4937,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1610,(R Z5722 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2517 113),(R Z7047 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,(R (R Z7733 u28 28) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1030,Z5196,Z1030,Z1030⟩,⟨Z1867,Z5853,Z1867,Z1867⟩,⟨(R Z2675 u124 124),(R (R Z7286 u64 64) u74 74),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3758,(R Z7839 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4208,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1219,Z5363,Z1219,Z1219⟩,⟨Z2092,Z6486,Z2092,Z2092⟩,⟨Z2881,(R Z7523 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u43 Z530 43),Z4556,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6801,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7649 u28 28),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z928,Z4962,Z928,Z928⟩,⟨(R u80 Z1661 80),Z5754,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2550 113),(R Z7141 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R Z7756 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z1068 u23 23),Z5216,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1886,(R Z6026 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2719 113),Z7415,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u6 6),(R Z5265 u124 124),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1969 u6 6),(R Z6312 u28 28),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2783 u102 102),(R Z7443 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4244 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,(R Z5392 u102 102),Z1296,Z1296⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z6588 u94 94),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2949,(R Z7568 u28 28),Z2949,Z2949⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4630 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1492,Z5673,Z1492,Z1492⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6840 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3359,Z7673,Z3359,Z3359⟩⟩,⟨⟨Z982,(R Z5013 u102 102),Z982,Z982⟩,⟨(R Z1778 u102 102),(R Z5789 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2613 113),(R Z7223 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z7784 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1179 87),(R Z5287 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2044,Z6378,Z2044,Z2044⟩,⟨Z2841,Z7462,Z2841,Z2841⟩⟩,⟨⟨(R u87 Z345 87),Z4347,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5449,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u107 Z2230 107),(R Z6672 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R Z7598 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4921,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1576 63),Z5708,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2505 49),Z6857,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R Z7694 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z1017,(R (R Z5033 u102 102) u124 124),Z1017,Z1017⟩,⟨Z1841,(R Z5819 u102 102),Z1841,Z1841⟩,⟨Z2650,(R (R Z7255 u28 28) u74 74),Z2650,Z2650⟩,⟨Z3707,(R Z7807 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1196 87),(R Z5319 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,⟨Z2869,Z7484,Z2869,Z2869⟩⟩,⟨⟨(R u26 Z462 26),(R Z4524 u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨(R u43 Z2247 43),(R Z6783 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3151 109),(R Z7626 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4944 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z5728 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z7078,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3515,(R (R Z7737 u28 28) u94 94),Z3515,Z3515⟩⟩,⟨⟨Z1034,(R Z5200 u102 102),Z1034,Z1034⟩,⟨Z1874,Z5970,Z1874,Z1874⟩,⟨(R Z2679 u124 124),Z7399,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3762,(R Z7845 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R u87 Z1228 87),Z5368,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6498 u94 94),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2885,(R Z7532 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z547 107),Z4564,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1456,(R Z5500 u124 124),Z1456,Z1456⟩,⟨(R u45 Z2307 45),(R Z6808 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3304 126),(R Z7653 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4993,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u80 Z1671 80),(R Z5758 u124 124),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2554 113),(R Z7162 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3579,(R (R Z7762 u28 28) u64 64),Z3579,Z3579⟩⟩,⟨⟨Z1077,Z5247,Z1077,Z1077⟩,⟨Z1890,(R Z6134 u94 94),Z1890,Z1890⟩,⟨Z2734,Z7421,Z2734,Z2734⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1127 70),Z5271,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2017 u47 47),Z6326,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 Z2801 63),(R Z7448 u28 28),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z4273,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R Z1305 u90 90),(R Z5400 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2213 43),(R (R Z6600 u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2962 26),Z7574,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4640 u102 102) u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5680 u102 102),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6844 u28 28),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3392,(R Z7677 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z992,Z5017,Z992,Z992⟩,⟨(R Z1782 u102 102),(R (R Z5793 u102 102) u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2626,(R Z7232 u74 74),Z2626,Z2626⟩,⟨Z3656,(R Z7788 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4077,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1183 87),Z5294,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2049,Z6404,Z2049,Z2049⟩,⟨Z2847,Z7469,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z360 8),Z4470,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1381 u28 28),Z5455,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2235 107),(R Z6708 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7602 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4927,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1584,Z5712,Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z6869,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z7699 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z1021,(R Z5039 u124 124),Z1021,Z1021⟩,⟨Z1856,(R (R Z5825 u102 102) u124 124),Z1856,Z1856⟩,⟨Z2654,(R (R Z7261 u74 74) u94 94),Z2654,Z2654⟩,⟨Z3715,(R Z7814 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4112 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1200 87),Z5323,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2065 8),(R Z6458 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2873,(R Z7492 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z474,Z4536,Z474,Z474⟩,⟨Z1399,(R Z5478 u124 124),Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3195 126),(R Z7633 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4949 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5735 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7106 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,(R Z7742 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z1038,Z5204,Z1038,Z1038⟩,⟨Z1878,Z5982,Z1878,Z1878⟩,⟨(R u49 Z2694 49),Z7406,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3767⟩⟩,⟨⟨⟨Z187,(R Z4224 u102 102),Z187,Z187⟩,⟨(R u87 Z1234 87),Z5375,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6540 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R Z7536 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z556 107),Z4570,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5655 u102 102),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),(R Z6817 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,(R Z7657 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z958 u23 23),Z4997,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5764 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7192 u28 28) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,(R (R Z7767 u28 28) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1095,Z5251,Z1095,Z1095⟩,⟨(R u109 Z1930 109),(R Z6174 u74 74),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2756 u62 62),Z7426,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1102,Z5258,Z1102,Z1102⟩,⟨Z1955,(R Z6218 u74 74),Z1955,Z1955⟩,⟨(R u126 Z2762 126),Z7432,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z193 u72 72),Z4234,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1245,(R Z5382 u102 102),Z1245,Z1245⟩,⟨Z2175,(R (R Z6568 u28 28) u64 64),Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z7552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,(R Z4578 u124 124),Z567,Z567⟩,⟨Z1468,Z5663,Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z6824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z7663,Z3325,Z3325⟩⟩,⟨⟨(R u87 Z968 87),(R Z5004 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1742,(R Z5771 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R (R Z7201 u64 64) u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3619,(R Z7776 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1137 70),Z5278,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2025,Z6336,Z2025,Z2025⟩,⟨Z2819,(R Z7454 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z307 8),(R Z4284 u102 102),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u26 Z1315 26),(R Z5409 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2223 43),Z6624,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,Z7584,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z631 45),Z4676,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1520 26),Z5688,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u80 Z2480 80),(R Z6850 u94 94),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3432,Z7682,Z3432,Z3432⟩⟩,⟨⟨Z1001,Z5024,Z1001,Z1001⟩,⟨(R u107 Z1818 107),Z5802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2642,(R Z7240 u74 74),Z2642,Z2642⟩,⟨Z3675,(R (R Z7795 u64 64) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u87 Z1188 87),Z5303,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2054,Z6418,Z2054,Z2054⟩,⟨Z2859,Z7476,Z2859,Z2859⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4494,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1387,Z5460,Z1387,Z1387⟩,⟨(R u107 Z2240 107),(R (R Z6754 u28 28) u74 74),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7611 u64 64),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4932,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u87 Z1600 87),Z5719,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2514 113),Z6875,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z7708,Z3496,Z3496⟩⟩,⟨⟨Z1027,(R Z5048 u124 124),Z1027,Z1027⟩,⟨Z1863,Z5843,Z1863,Z1863⟩,⟨Z2667,(R Z7279 u74 74),Z2667,Z2667⟩,⟨Z3735,Z7834,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4194,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1216,Z5356,Z1216,Z1216⟩,⟨Z2080,Z6476,Z2080,Z2080⟩,⟨Z2878,Z7508,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z521 43),(R Z4542 u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1408,Z5488,Z1408,Z1408⟩,⟨(R u107 Z2273 107),(R Z6796 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7646 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z906,Z4959,Z906,Z906⟩,⟨Z1658,(R Z5744 u124 124),Z1658,Z1658⟩,⟨(R u49 Z2531 49),(R Z7131 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3551,(R (R Z7753 u28 28) u64 64),Z3551,Z3551⟩⟩,⟨⟨(R Z1063 u23 23),Z5213,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1883,Z5997,Z1883,Z1883⟩,⟨(R u113 Z2713 113),Z7412,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z5262,Z1110,Z1110⟩,⟨(R Z1966 u6 6),Z6302,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2773,Z7436,Z2773,Z2773⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4241 u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1280,(R Z5387 u124 124),Z1280,Z1280⟩,⟨Z2195,(R Z6580 u94 94),Z2195,Z2195⟩,⟨(R u113 Z2937 113),(R Z7560 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4604,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1478,Z5667,Z1478,Z1478⟩,⟨(R u45 Z2331 45),(R Z6830 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,Z7668,Z3351,Z3351⟩⟩,⟨⟨(R u87 Z979 87),Z5008,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1771,Z5779,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R (R Z7217 u28 28) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,(R (R Z7781 u64 64) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1176 87),(R Z5282 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2035,Z6356,Z2035,Z2035⟩,⟨(R u87 Z2832 87),(R Z7458 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4330,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1325 26),Z5445,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2227 107),(R Z6652 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7593 u28 28),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z724,(R Z4698 u124 124),Z724,Z724⟩,⟨Z1572,Z5698,Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R Z6854 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3437,(R (R Z7688 u28 28) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R Z1014 u28 28),(R Z5030 u102 102),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1830 107),(R Z5811 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2647,(R (R (R Z7248 u28 28) u74 74) u94 94),Z2647,Z2647⟩,⟨Z3683,Z7803,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1193 87),Z5316,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2058 8),Z6430,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2866 u64 64),Z7480,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4514,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,Z5466,Z1391,Z1391⟩,⟨(R u43 Z2244 43),Z6779,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7620,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4941,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u87 Z1612 87),(R Z5725 u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2518 113),Z7069,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R (R Z7734 u28 28) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1031,Z5197,Z1031,Z1031⟩,⟨Z1869,(R Z5854 u124 124),Z1869,Z1869⟩,⟨(R Z2676 u124 124),(R (R Z7289 u64 64) u74 74),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3759,(R Z7841 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4210,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1220 8),Z5364,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2096 u102 102),Z6488,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2882,(R Z7525 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z531 43),(R Z4558 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1444,Z5495,Z1444,Z1444⟩,⟨(R u45 Z2300 45),Z6803,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7650 u28 28),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4963 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u80 Z1668 80),Z5755,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2551 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R Z7757 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u87 Z1070 87),Z5217,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1887,(R Z6028 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7417,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u6 6),Z5268,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1996,(R Z6314 u94 94),Z1996,Z1996⟩,⟨Z2787,(R (R Z7444 u28 28) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z4254,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R Z5393 u102 102),Z1299,Z1299⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z6594 u94 94),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u26 Z2950 26),(R Z7569 u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4632 u102 102),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1503,Z5675,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6841 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3384,Z7674,Z3384,Z3384⟩⟩,⟨⟨Z986,Z5014,Z986,Z986⟩,⟨(R Z1779 u102 102),(R Z5790 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z7226 u64 64) u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3652,(R Z7785 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4056,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1180 87),(R Z5288 u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2046,Z6384,Z2046,Z2046⟩,⟨Z2843,Z7464,Z2843,Z2843⟩⟩,⟨⟨(R u87 Z346 87),(R Z4357 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5450,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2232 107),(R Z6688 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7599 u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4922,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1578,(R Z5709 u102 102),Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z6859,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7695 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1849,(R (R Z5820 u102 102) u124 124),Z1849,Z1849⟩,⟨Z2651,(R (R (R Z7256 u28 28) u64 64) u74 74),Z2651,Z2651⟩,⟨Z3708,Z7808,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1197 87),Z5320,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2062 8),(R Z6446 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2870,(R Z7485 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z463,Z4528,Z463,Z463⟩,⟨Z1395,(R Z5470 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2248 43),(R Z6784 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3185 126),Z7627,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4945,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,(R (R Z5729 u102 102) u124 124),Z1627,Z1627⟩,⟨Z2522,(R Z7081 u64 64),Z2522,Z2522⟩,⟨Z3517,(R (R Z7738 u28 28) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1035,Z5201,Z1035,Z1035⟩,⟨Z1875,Z5972,Z1875,Z1875⟩,⟨(R Z2680 u124 124),(R Z7401 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3763,(R Z7847 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z177,Z4218,Z177,Z177⟩,⟨(R u87 Z1229 87),(R Z5370 u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2100 u72 72),(R (R Z6534 u28 28) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2886,(R Z7533 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z548 107),Z4566,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1460 u90 90),(R Z5503 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2308 45),(R Z6809 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 Z3305 126),(R Z7654 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4994 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1673 u94 94),(R Z5761 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2555 113),(R Z7169 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,(R Z7763 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u87 Z1082 87),Z5248,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1892 45),(R Z6136 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2737,(R Z7422 u64 64),Z2737,Z2737⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z5272,Z1128,Z1128⟩,⟨(R Z2018 u47 47),Z6328,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u63 Z2804 63),(R Z7449 u28 28),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z300,Z4275,Z300,Z300⟩,⟨Z1306,Z5403,Z1306,Z1306⟩,⟨(R u43 Z2214 43),Z6606,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2966 26),Z7576,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u80 Z609 80),Z4652,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5681 u102 102),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6845 u28 28),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3393,Z7678,Z3393,Z3393⟩⟩,⟨⟨Z993,(R Z5018 u124 124),Z993,Z993⟩,⟨Z1784,Z5796,Z1784,Z1784⟩,⟨Z2628,(R Z7234 u74 74),Z2628,Z2628⟩,⟨Z3660,(R (R Z7790 u64 64) u94 94),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4078,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1184 87),(R Z5295 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2050,Z6406,Z2050,Z2050⟩,⟨Z2850,Z7470,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z363 8),Z4474,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1382 u28 28),(R Z5456 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2236 107),Z6736,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3076 u28 28),(R Z7603 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u80 Z758 80),Z4928,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u63 Z1585 63),Z5713,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2510 113),Z6870,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7700 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1023,Z5042,Z1023,Z1023⟩,⟨Z1858,(R Z5828 u102 102),Z1858,Z1858⟩,⟨Z2660,(R (R Z7263 u74 74) u94 94),Z2660,Z2660⟩,⟨Z3718,Z7819,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4189,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R Z5324 u124 124),Z1201,Z1201⟩,⟨Z2066,(R Z6460 u94 94),Z2066,Z2066⟩,⟨Z2874,(R Z7500 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u26 Z475 26),Z4537,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1401,(R Z5482 u102 102),Z1401,Z1401⟩,⟨(R u43 Z2252 43),Z6789,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7634 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5738,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7108 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3525,(R Z7744 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z1039,(R Z5205 u124 124),Z1039,Z1039⟩,⟨Z1879,Z5984,Z1879,Z1879⟩,⟨(R u49 Z2700 49),Z7407,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3773⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4228,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1236 87),Z5376,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6548 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2890,(R (R Z7538 u64 64) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z557 107),Z4571,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1464 u124 124),Z5657,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6819 u28 28),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3318,(R Z7658 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z959 u23 23),Z4998,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5765 u102 102) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,(R (R Z7193 u74 74) u94 94),Z2574,Z2574⟩,⟨Z3615,(R Z7770 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z1096,Z5252,Z1096,Z1096⟩,⟨(R u109 Z1931 109),(R Z6182 u74 74),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2757,Z7427,Z2757,Z2757⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37504 ok37504)
