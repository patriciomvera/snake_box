import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227961) (lf 57349) (lf 57349)) (node (lf 88521357615247) (lf 9371783738148436525072) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 7822230229749414133804) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 738665108900970504) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 9297969744653746339864) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 7822284277342989189172) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167116) (lf 8560226076996030562318) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43432789811215) (lf 864783498371137576) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381414440) (lf 927847081589604380) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 680003) (lf 1080977173957427276) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 104464611000356) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1144024269602144328) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610995) (lf 9298113863140357341214) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101305045) (lf 122609506451536) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 1071971067906097208) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 810731499300290584) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729796874249) (lf 16107601972) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 107761266884616) (lf 16175145191) (lf 16175145191))) (node (node (lf 110512261243017) (lf 878288798419763216) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 9371846792941266337816) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 9371954894725486215220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058063) (lf 114359142055956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394321764486) (lf 12885426211) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482805) (lf 138554572242972) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 1144052859924365436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 104464745218086) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1135030264486920288) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 139649252048936) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 1044951123167608870) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044945627757707400) (lf 138551351017536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 1135014318682636312) (lf 11476787339) (lf 11476787339)) (node (lf 129204227498123) (lf 918821190502694940) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523156041) (lf 1144046259230720058) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856721) (lf 11409817642) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457605734408) (lf 17046986878) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517749035156) (lf 1080958479172468766) (lf 99517749035156) (lf 99517749035156)) (node (lf 1827015) (lf 116009215295500) (lf 1827015) (lf 1827015)) (node (lf 208915598884980) (lf 129753781469226) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10330573028832560988180) (lf 1008885487810871312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028280) (lf 7379562412976084877352) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 129756532932664) (lf 1892547) (lf 1892547)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 16107864148) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429613) (lf 87970460073998) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81000834017453136196747268) (lf 16107462684) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573265) (lf 1080980471687053376) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329300533) (lf 15839002732) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1204243) (lf 954870336271843392) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 9371756724247253647390) (lf 4362543157) (lf 4362543157)) (node (lf 12765696389844098957338) (lf 1062972117538930708) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9408965512754617893054) (lf 16375513136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 9371873823335123632168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1062972120760156228) (lf 7852564517) (lf 7852564517)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 8265060158517142978576) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 7822338316140471222316) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 747672308692598792) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 7822257240352062128152) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 7822320306140008218676) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 10738630676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593097067841052678) (lf 1008898686447255592) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1466419) (lf 1135012667535654940) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1144046260438679628) (lf 1990867) (lf 1990867)) (node (lf 2023667) (lf 129753378816036) (lf 2023667) (lf 2023667))) (node (node (lf 99516071190675) (lf 1135019267223158860) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260109995) (lf 1135039058096914462) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353229) (lf 950357388916310052) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079192) (lf 1008889885857382424) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 109963645616186) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257833) (lf 130851011411976) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793297612932) (lf 1134996725959720976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127554691580068) (lf 9371873814539030609944) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912858300559) (lf 7527136375461634375738) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788374758) (lf 765702107344224292) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 13423370312) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 6862945487022662680606) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 1004392885984198664) (lf 729159) (lf 729159)) (node (lf 17114833147) (lf 8560226090190170095654) (lf 17114833147) (lf 17114833147))) (node (node (lf 253975) (lf 139654084452478) (lf 253975) (lf 253975)) (node (lf 69823216705567) (lf 7822230227550390878248) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714698912) (lf 1004410480452206634) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 7379454317788934766616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 16107765832) (lf 5302231115) (lf 5302231115)) (node (lf 7181262891) (lf 936825693676109836) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 1335324) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 1134993975837704220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 7822320312737077985344) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 129753110380592) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992841) (lf 878307492533633076) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098977826827436180) (lf 105563719991326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 116009215311886) (lf 1630359) (lf 1630359)) (node (lf 16980549869) (lf 458800) (lf 16980549869) (lf 16980549869))) (node (node (lf 84122774184073) (lf 8264852992934283558928) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575585) (lf 1080969474959999016) (lf 12953575585) (lf 12953575585)) (node (lf 1925283) (lf 14161576004) (lf 1925283) (lf 1925283)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 127004935774343) (lf 112160387203096) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162573) (lf 138553498501216) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 936836692953399310) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 878294296917508126) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 12885426204) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 9298167925027583557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724936101521842143284) (lf 747687701318516772) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12013707411) (lf 131954483134528) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 7822284265248361283614) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 122606956314666) (lf 2056413) (lf 2056413)) (node (lf 2089201) (lf 11945836594) (lf 2089201) (lf 2089201))) (node (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 1080987067146305576) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 5239505895649074839560) (lf 15638241477) (lf 15638241477)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104910) (lf 9371873810140984098832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503777927) (lf 1080980470344876076) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 93467615510536) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 9371783742546483036184) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 765693304271880212) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113809185431687) (lf 1135014319756378152) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816485367955) (lf 927853678659469340) (lf 102816485367955) (lf 102816485367955)) (node (lf 12544308436063486623812) (lf 1144046260572897358) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783975) (lf 11140464678) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 1008922875703066708) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 102265856147496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1040479) (lf 1044957720103157796) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 129756331606096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 138550948364346) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388457) (lf 7674485122781442850828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 127554691563656) (lf 9371900836136794882072) (lf 127554691563656) (lf 127554691563656)) (node (lf 131405532717199) (lf 9298077849736501100602) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 11007164452) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398543) (lf 15033720928) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864357) (lf 7822176178857304195102) (lf 64325255864357) (lf 64325255864357)) (node (lf 679959) (lf 116007603994632) (lf 679959) (lf 679959)) (node (lf 17114816755) (lf 882798990016839722) (lf 17114816755) (lf 17114816755))) (node (node (lf 10268893319) (lf 83572547584016) (lf 10268893319) (lf 10268893319)) (node (lf 140200551866527) (lf 9371756729744811786280) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 1728560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 1080956279746527256) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 123158993305676) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 114358605185036) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 107215269134364) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131661) (lf 900812289282998300) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 7600977398250670227520) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846348531) (lf 104464342564920) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697043081) (lf 1144021519816441908) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228325399) (lf 138549069316126) (lf 4228325399) (lf 4228325399)) (node (lf 5973385289) (lf 14966439950) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529118) (lf 129749620293680) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87971199107220) (lf 6641584550441164013584) (lf 87971199107220) (lf 87971199107220)) (node (lf 614467) (lf 7822338313941447966760) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 15570985064) (lf 7315726437) (lf 7315726437)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 138548666662936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 139654889193596) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 9529917454) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835717) (lf 954870333990141982) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983303820) (lf 14227767324) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085524113) (lf 9371864833728054919240) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549845) (lf 93469494558756) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 9371810767442782191646) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 14161281080) (lf 1826971) (lf 1826971)) (node (lf 2072801) (lf 12751192120) (lf 2072801) (lf 2072801))) (node (node (lf 156132597514252) (lf 139647641436176) (lf 156132597514252) (lf 156132597514252)) (node (lf 125908377247941) (lf 105564659515436) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 720654014831771656) (lf 15906676901) (lf 15906676901)) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 1135039057157390352) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 102266661453876) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760168) (lf 936823494652854280) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728186064937) (lf 9371810764144247308312) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854107422429315212) (lf 8265096207105371308084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648386740300070990) (lf 97866467393556) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 711647915559436422) (lf 1008913530458210348) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1089973376486105250) (lf 1008922871206674460) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 134705007206549) (lf 9371954912317672259668) (lf 134705007206549) (lf 134705007206549)) (node (lf 16510779624) (lf 11140530214) (lf 16510779624) (lf 16510779624))) (node (node (lf 954846693886673028) (lf 1135023665269669972) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592315) (lf 116559507521576) (lf 4362592315) (lf 4362592315)) (node (lf 2089183) (lf 116009617260582) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 134156257230956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 7822131139562495524888) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 113262583201856) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 87970325856268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1135039057694261272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 9371900854828492554298) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194345) (lf 91270202982438) (lf 16175194345) (lf 16175194345))) (node (node (lf 44533509398537) (lf 1966147) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 9371702681051725103134) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 14966390792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 104465013653546) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 9297843639466133225488) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650863194270) (lf 8264979106917989695528) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 679992) (lf 1876163) (lf 1876163)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 6641602569237720039448) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 116562057658446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 134149814779916) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 116553870237724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 131952669949980) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858316945) (lf 8265069192104676802624) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 12751994942) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 1144016570873266234) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4228177943) (lf 7822230222052832739358) (lf 4228177943) (lf 4228177943)) (node (lf 5973286937) (lf 1004396185324437524) (lf 5973286937) (lf 5973286937)) (node (lf 17114816759) (lf 13959299120) (lf 17114816759) (lf 17114816759))) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 15973638254) (lf 7852630117) (lf 7852630117)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3228021) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 7379508360984463310872) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 9297996781644673400884) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 127552879132686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401546) (lf 1144021518340046878) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055115281) (lf 17046683676) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906966672) (lf 9371900862525073948744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443416757) (lf 97867541135396) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 131954818703432) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 9298077834343338311710) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056395) (lf 1826976) (lf 2056395) (lf 2056395)) (node (lf 1843393) (lf 15838576696) (lf 1843393) (lf 1843393))) (node (node (lf 10551960982613777399830) (lf 1080962876279521296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 138550008840236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 87970057420808) (lf 1892455) (lf 1892455)) (lf 3195187))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 1080969473349386256) (lf 105014166282395) (lf 105014166282395)) (node (lf 4899528711) (lf 8264952087519248678956) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 9371756720948718764056) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960662733) (lf 8265006135112823734324) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368016167084) (lf 738678309751390228) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789794823) (lf 900827139132686376) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369121227708629008) (lf 954868679756480540) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 942163) (lf 1080987069562224716) (lf 942163) (lf 942163)) (node (lf 8523800691) (lf 107763145932836) (lf 8523800691) (lf 8523800691))) (node (node (lf 83417800140907063963435012) (lf 927853686511222860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911211163) (lf 9371900839435329765406) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 129756533358700) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 114361960628286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 864774695634042904) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 138550545711156) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 114358336749576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 13087408144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 9298077831044803428376) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 1135039059573309492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 129752305074196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 12886237248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 950340894362599432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523833459) (lf 107763280150566) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080579607) (lf 1144037463741677664) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 7084360464600666636328) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818520) (lf 1062972118746890278) (lf 193520556818520) (lf 193520556818520)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 6641584554839210524696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1044949476249747592) (lf 139650862661696) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742795) (lf 91268860657676) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 1144021517937393688) (lf 13624270987) (lf 13624270987)) (node (lf 837764100167843978) (lf 954849988058529820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412365) (lf 9372080998813587701818) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177937) (lf 1062942981286101034) (lf 16175177937) (lf 16175177937))) (node (node (lf 79724190736521) (lf 17047249022) (lf 79724190736521) (lf 79724190736521)) (node (lf 134152566751396) (lf 9371720695450234617886) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023647) (lf 14161117196) (lf 2023647) (lf 2023647)) (node (lf 208915598884972) (lf 130853293113386) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10330573028832560988168) (lf 1134986279256293392) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028272) (lf 7527136365566029725736) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 130856044576824) (lf 1892515) (lf 1892515)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 102264782405656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551710733) (lf 138552693194836) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 87970460139534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017453136398098436) (lf 16107724828) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 131952938418204) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595473) (lf 9298113881832055013440) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329169461) (lf 15973220462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 3825639465) (lf 1080966175753977886) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 122606553661476) (lf 1827037) (lf 1827037)) (node (lf 2089213) (lf 936856480001851440) (lf 2089213) (lf 2089213))) (node (node (lf 10671579275) (lf 105562780467216) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 1080980470076440616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1062977070374420584) (lf 6778560549) (lf 6778560549)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 1080976070419251216) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512007) (lf 1080976072298299436) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 91268592222216) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001325703) (lf 3441021) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 8264979098121896673304) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 8265042163909842763828) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 1098966279941685268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87420906365067) (lf 1008913530189774888) (lf 87420906365067) (lf 87420906365067)) (node (lf 3959857203) (lf 1144019866924613660) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 9372081008709192351820) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 134151425392676) (lf 2089207) (lf 2089207))) (node (node (lf 117108257235091) (lf 1144026466477916236) (lf 117108257235091) (lf 117108257235091)) (node (lf 855786745484361882) (lf 1144046257351671838) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1135030266232471756) (lf 122606552809508) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079184) (lf 1134990677302804504) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 116560715481146) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 720654015100207116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399558) (lf 1135014318145765392) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 8265096191712208519192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858267791) (lf 7600923351756606799930) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913796814) (lf 90170691289124) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898509) (lf 13691805772) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 7084306415907579953182) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 950350789967396872) (lf 974937) (lf 974937)) (node (lf 16980599027) (lf 11408900138) (lf 16980599027) (lf 16980599027))) (node (node (lf 188423) (lf 1144052856904466556) (lf 188423) (lf 188423)) (node (lf 8523341855) (lf 8264952085320225423400) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1099000916034355242) (lf 843877) (lf 843877)) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 7600815246673852039192) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181295691) (lf 138551887888456) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 9395699724) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 1597468) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 1144001175226662940) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 8265042170506912530496) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 97867272749106) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114908697059465) (lf 1008913530995081268) (lf 114908697059465) (lf 114908697059465)) (node (lf 134152566636692) (lf 116558836432926) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023575) (lf 122606285078542) (lf 2023575) (lf 2023575)) (node (lf 16980484317) (lf 107756703383600) (lf 16980484317) (lf 16980484317))) (node (node (lf 88520954929289) (lf 9297870661063897497616) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953567392) (lf 9371810772940340330536) (lf 12953567392) (lf 12953567392)) (node (lf 1990851) (lf 14966882372) (lf 1990851) (lf 1990851)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 92370185240710) (lf 116558433779736) (lf 92370185240710) (lf 92370185240710)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 93468018163726) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95117487743109) (lf 13087522846) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 13422362652) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353741) (lf 9371954901322555981888) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549875) (lf 747687701855387684) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 8265006123018195828766) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 14161281072) (lf 1810587) (lf 1810587)) (node (lf 2089185) (lf 104465550524466) (lf 2089185) (lf 2089185))) (node (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 9298167911833444024360) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 720652915320127496) (lf 15638241445) (lf 15638241445)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843072142) (lf 1080987065535692816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 1080987067414741036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 74770549178376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 7822284261949826400280) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 9298077846437966217268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740300103782) (lf 93468420816916) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 113810124972175) (lf 1144021519011135528) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213615283) (lf 1144026463994478620) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544182333624451366932) (lf 9372081009808703979598) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023669) (lf 936839987327270950) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 1008922871206674499) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 105564391079976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 1062965521542905892) (lf 778271) (lf 778271)) (node (lf 3178765) (lf 134154378182736) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 6641539518842936737816) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 139650460008506) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 81373255860236) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885787659) (lf 878288798956634136) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 1080987066072563736) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 9371864826031473524794) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 1044925284241702948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 15033983072) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 8264898036627138740254) (lf 64325255864341) (lf 64325255864341)) (node (lf 778263) (lf 122604673761288) (lf 778263) (lf 778263)) (node (lf 17114816747) (lf 936842186350592042) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546515) (lf 6641512492847125954576) (lf 10671546515) (lf 10671546515)) (node (lf 139650863194298) (lf 7084387486198430908456) (lf 139650863194298) (lf 139650863194298)) (node (lf 1892581) (lf 1826864) (lf 1892581) (lf 1892581)) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 9297915701458217795608) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 16107798604) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 127552744914956) (lf 16846282987) (lf 16846282987))) (node (node (lf 24740957921293) (lf 109964249595932) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416811) (lf 927833887449874460) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858317001) (lf 9298077853035035983936) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 114359947362360) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817677) (lf 918841538850160698) (lf 114909770817677) (lf 114909770817677)) (node (lf 7986470969) (lf 139648580960286) (lf 7986470969) (lf 7986470969)) (node (lf 5973385241) (lf 1004417075643023374) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902398014) (lf 134148203675696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84122707067016) (lf 6862945479326081286160) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 8265060171711282511912) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 15571083368) (lf 7852597349) (lf 7852597349)) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 126455045701766) (lf 139648178307096) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323595) (lf 7379535397975390371892) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823917) (lf 936826793187803150) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774698310208405636) (lf 1008913529518686238) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 15033171996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 9298086864632337252424) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980549813) (lf 90163711967268) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496403) (lf 918844288233209928) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511056563710483300376) (lf 9298059819944828796958) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1728715) (lf 14966587448) (lf 1728715) (lf 1728715)) (node (lf 2072769) (lf 13153894456) (lf 2072769) (lf 2072769))) (node (node (lf 156132597465100) (lf 6862999522521609830416) (lf 156132597465100) (lf 156132597465100)) (node (lf 117111747289221) (lf 116559775957036) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 639585917098639368) (lf 16443547845) (lf 16443547845)) (lf 3244337)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1144046256412147728) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1044909887320358920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001391241) (lf 107215269134371) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 7822320290746845429784) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 1080980470881746996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 9932570644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600770206283894702214) (lf 1144008874291871788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089970077883973778) (lf 1144030862041055260) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 1144046260975550548) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 936839987327336486) (lf 2056315) (lf 2056315))) (node (node (lf 954862087250813074) (lf 1135023667417153620) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244511) (lf 123156577386536) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 11140751398) (lf 1826975) (lf 1826975)) (lf 3326221))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 116561118134336) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 10738565132) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 1144046256949018648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 9298167921729048674362) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 11141382182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035244958226898321416) (lf 1966275) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 94568603549726) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 1044957718224109576) (lf 1728711) (lf 1728711)) (node (lf 9372081034555501134010) (lf 107763548586026) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 48932092846089) (lf 9371630615761105649680) (lf 48932092846089) (lf 48932092846089)) (node (lf 139650796044446) (lf 1080966176425066536) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876131) (lf 1728568) (lf 1876131) (lf 1876131)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 7822194189957278826520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 16107814990) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 666610813934665742) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 116561319460892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1134999473395925020) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 9298086860234290741312) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727329415253) (lf 13154648132) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 936836693155233932) (lf 900827140743299136) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11437512784544570687510) (lf 8264952079822667284510) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007699) (lf 116008409235476) (lf 1007699) (lf 1007699)) (node (lf 17114816751) (lf 15570108464) (lf 17114816751) (lf 17114816751))) (node (node (lf 2080612379) (lf 9297915697060171284496) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 8265069178910537269288) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 16376291444) (lf 7315693637) (lf 7315693637)) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 3277173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 7822230218754297856024) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 9371783757939645825076) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 129751902421006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 13087604776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 864790088797028380) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 9371954905720602493000) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 139104664461525) (lf 11006312484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 1135017068199903304) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104749883086422042) (lf 9371864810638310735902) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 122608298491966) (lf 1663131) (lf 1663131)) (node (lf 1144052859925168320) (lf 15972810808) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 10551960982613777399822) (lf 9297969740255699828752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 139649520484396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 10738532360) (lf 7449944167) (lf 7449944167)) (lf 3309875))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 88521357582479) (lf 9371810759746200797200) (lf 88521357582479) (lf 88521357582479)) (node (lf 6912794631) (lf 9371783753541599313964) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174537) (lf 7379535382582227583000) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301325) (lf 9298023803242437673012) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 801728704534691860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961376916589078724614) (lf 954855490918711336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369129474381381648) (lf 1008911876090232860) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1745107) (lf 9371954907919625748556) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 114360215797796) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 1008918479804039244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001528610987) (lf 9298167906335885885470) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 130856850292846) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 129755123646526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 864779649745617040) (lf 900803493189877784) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754491495030974873608) (lf 139650057355316) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404841) (lf 127552476479496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379382255801213173892) (lf 878307490117713936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 9371864807339775852568) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 1144046258828066868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 134150351650836) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 92369580261406) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 116009215262728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833451) (lf 127554489745446) (lf 8523833451) (lf 8523833451))) (node (node (lf 204823) (lf 138554572824700) (lf 204823) (lf 204823)) (node (lf 4228341791) (lf 7379508369780556333096) (lf 4228341791) (lf 4228341791)) (node (lf 193520556818512) (lf 14161362986) (lf 193520556818512) (lf 193520556818512)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 6862945483724127797272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249731208) (lf 112163608428616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742763) (lf 93467883945996) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 107212987154460) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204834) (lf 1008893184392282140) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523155985) (lf 7527172407557188288576) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175145169) (lf 1310768) (lf 16175145169) (lf 16175145169))) (node (node (lf 88520417992845) (lf 837768497676632116) (lf 88520417992845) (lf 88520417992845)) (node (lf 134152566751380) (lf 98966650126366) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826967) (lf 14966423564) (lf 1826967) (lf 1826967)) (node (lf 208915598835820) (lf 134151828045866) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10330573028832560971784) (lf 6198817656675055681552) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 7600923341861002149928) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 14161526846) (lf 1990891) (lf 1990891)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 139652204838996) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 10738581518) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743115) (lf 138551552344092) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 12080021532) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 9371900858127027437632) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 16375873652) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 9371783745845017919518) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 116009618112550) (lf 1810643) (lf 1810643)) (node (lf 17114833137) (lf 1044942872669356080) (lf 17114833137) (lf 17114833137))) (node (node (lf 12550660251) (lf 112159850332176) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 9298113868637915480104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1071986468652433516) (lf 15906709733) (lf 15906709733)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 8191075032088930599054) (lf 9298077826646756917264) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 9371864818334892130348) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 1080966175351324696) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 9371846808334429126708) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431691) (lf 131952670957608) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187603) (lf 918844280247222300) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 9371900865823608832078) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 93469628776486) (lf 2023655) (lf 2023655))) (node (node (lf 117110136283283) (lf 1144026468625399884) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078634) (lf 9372080983420424912926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 14161313828) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453030032) (lf 1143997876691763224) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595147973) (lf 123157785346106) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 639588116121894924) (lf 16175145189) (lf 16175145189))) (node (node (lf 7379454317793767399556) (lf 1144003925214478352) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 1080980469002698776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967695) (lf 8265006138411358617658) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374734) (lf 801730904363253796) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26939175854089) (lf 13826023502) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 7527028273677414498334) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 116007603929096) (lf 729111) (lf 729111)) (node (lf 16980599019) (lf 97867943788586) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 5829855753602429288464) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405471) (lf 1080962877890134056) (lf 106115691405471) (lf 106115691405471)) (node (lf 876645) (lf 14160429104) (lf 876645) (lf 876645)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 7822176175558769311768) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302214667) (lf 139651399532616) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 104463000387596) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559947) (lf 107214463729692) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 11274616860) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1080973874617188416) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 11946688562) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817679) (lf 1135006073083625524) (lf 114909770817679) (lf 114909770817679)) (node (lf 3825623079) (lf 123155906297886) (lf 3825623079) (lf 3825623079)) (node (lf 1108007568218308758) (lf 122605076348942) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1139548161054703836) (lf 114354578456624) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88520954912905) (lf 9371657637358869921808) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 7527172394363048755240) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 14161674320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 126455112851618) (lf 123155503644696) (lf 126455112851618) (lf 126455112851618)) (node (lf 12248998395249496195084) (lf 16913399932) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127639725) (lf 9529851918) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787525) (lf 878307491057238046) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983303844) (lf 13690830876) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556881) (lf 1135039060378615872) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 91270471270436) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 1080969474288910366) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 14966587440) (lf 1827019) (lf 1827019)) (node (lf 2089153) (lf 129754318340146) (lf 2089153) (lf 2089153))) (node (node (lf 1279038238836817932) (lf 16107307024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 9371954888128416448552) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 630578717843881992) (lf 16443613413) (lf 16443613413)) (lf 3326251)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 9298167898639304491024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9127198728) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 8265006119719660945432) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 9371864822732938641460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648378493627318350) (lf 81367618945044) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 113810124955787) (lf 11544059948) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213598867) (lf 1008919572671741980) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308436063486623764) (lf 1080987070099095636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023657) (lf 1044926379994775590) (lf 2023657) (lf 2023657))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 112161460944936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 116009617195046) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 129757942218856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 7379409281792660979736) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 109964048269376) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 738678309214519308) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (node (lf 10994520700901422022666) (lf 9298167903037351002136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125297862) (lf 8265096210403906191418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194349) (lf 1062939682751217700) (lf 16175194349) (lf 16175194349))) (node (node (lf 44531361882121) (lf 1966115) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 1080956280149180446) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 9127485448) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 1062942977796014122) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 6862873421732043227152) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287689374) (lf 7527109343968265453608) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925349) (lf 14161428530) (lf 1925349) (lf 1925349)) (lf 3424537))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 9371702677753190219800) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 138552156323916) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 116553869975580) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 954855485616750620) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 9371864829330008408128) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315699) (lf 127554087092280) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817673) (lf 954865386523361338) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228276263) (lf 7379508364282998194206) (lf 4228276263) (lf 4228276263)) (node (lf 6510288969) (lf 116009215361044) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544365527102) (lf 12751192112) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87971199107208) (lf 7527028265980833103888) (lf 87971199107208) (lf 87971199107208)) (node (lf 1630403) (lf 1080976072029863976) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 15839420524) (lf 7047258181) (lf 7047258181)) (lf 3260709))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 6862999526919656341528) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 7527109350565335220276) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 107761669537806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918813498284261508) (lf 131954482855966) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129753983254668) (lf 1966108) (lf 129753983254668) (lf 129753983254668)) (node (lf 8265082710607389065360) (lf 9371873840927309676616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443547861) (lf 11006246948) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509587) (lf 927851487487967304) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 9371846796239801221150) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 1310803) (lf 2056403) (lf 2056403)) (node (lf 1974497) (lf 13959299128) (lf 1974497) (lf 1974497))) (node (node (lf 1302559) (lf 7379508356586416799760) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 123156845821996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 78074452492296) (lf 16443547813) (lf 16443547813)) (lf 3309873)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 106113677910161) (lf 9372080975723843518480) (lf 106113677910161) (lf 106113677910161)) (node (lf 57730333745221) (lf 116560312827956) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059530792) (lf 9127264264) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 110511187435657) (lf 878285499884830736) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 1080973871932833816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 9298113875234985246772) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 1044916484390191124) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927820697673220230) (lf 1144021519279570988) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061900174174208146) (lf 1135030259721961500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098999269653364932) (lf 1144046261780856928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523849851) (lf 1044926379994841126) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087049461892) (lf 1144030866671910996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 16107503656) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 14161330214) (lf 1843297) (lf 1843297)) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 1044949476249747652) (lf 123158187999296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8855486620552901755048) (lf 936836692819181580) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 9372080980121890029592) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 9371954898024021098554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194321) (lf 1044926383753330726) (lf 16175194321) (lf 16175194321))) (node (node (lf 10035389073414974177288) (lf 16912769148) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 7822194193255813709854) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 1062965519663857672) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 114360618450986) (lf 2072701) (lf 2072701))) (node (node (lf 10330428896601853558792) (lf 756683904920027152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1826872) (lf 1925351) (lf 1925351)) (lf 3440925))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 8264916047727113371672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921869) (lf 139651802185806) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 81373390077966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 123156241842204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 1144006672784883740) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595529) (lf 9371873836529263165504) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727329415221) (lf 13959954512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 936836693155233928) (lf 918839888039215168) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11437512784544570589206) (lf 1080962877219045406) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 614427) (lf 116008409301012) (lf 614427) (lf 614427)) (node (lf 17114816703) (lf 15838576688) (lf 17114816703) (lf 17114816703))) (node (node (lf 3959660571) (lf 9371702673355143708688) (lf 3959660571) (lf 3959660571)) (node (lf 55531042054213) (lf 1080977171541508136) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693605) (lf 1044951124778221630) (lf 7315693605) (lf 7315693605)) (lf 3211559))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 8264952076524132401176) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301381) (lf 7379562419573154644020) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 134149948997646) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401540) (lf 810740302842593320) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416572945) (lf 1144013269854748700) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609772716176) (lf 1144046260170244168) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104664330421) (lf 936838887815708708) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 1135017070347386952) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124557991190806554) (lf 8265096195010743402526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056347) (lf 116011631378500) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 16375513144) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777367054) (lf 9371756716550672252944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 7379508371979579588652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 936836692550746120) (lf 7047274535) (lf 7047274535)) (lf 3424565))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 105014166282391) (lf 9371846788543219826704) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893181639) (lf 1080973873275011116) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 747672308155727880) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999399) (lf 7527109335172172431384) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 9371810779537410097204) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 87970862792724) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593097067841052682) (lf 954870334661230632) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11215908654132547092496) (lf 131954280759324) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728707) (lf 1135039061183922252) (lf 1728707) (lf 1728707)) (node (lf 1040503) (lf 127554355527716) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840616371656237060) (lf 131955087138892) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 102816351084699) (lf 9371954882630858309662) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353237) (lf 134154579869812) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 954846689523630104) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485877768) (lf 105565599039546) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 129751499767816) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454313395251101828) (lf 1008913528579162128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919873962120) (lf 7822347312344609701912) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929432590) (lf 9372080995515052818484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 747687708834709540) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 6641584558137745408030) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 122606285029384) (lf 729171) (lf 729171)) (node (lf 8523833403) (lf 129753513033766) (lf 8523833403) (lf 8523833403))) (node (node (lf 188435) (lf 139654084190334) (lf 188435) (lf 188435)) (node (lf 8523341883) (lf 7527082322370501181480) (lf 8523341883) (lf 8523341883)) (node (lf 15101206689) (lf 14966669354) (lf 15101206689) (lf 15101206689)) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 7084306412609045069848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 9395634188) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 92369915805724) (lf 13624500363) (lf 13624500363)) (node (lf 1053936882281627786) (lf 131951998779420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 7600959383852160712768) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919587536) (lf 114359947362352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697059469) (lf 864790095440904244) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 102265185058846) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 950373879980359692) (lf 2023623) (lf 2023623)) (node (lf 16980599021) (lf 11945787440) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520954929301) (lf 6641539514444890226704) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926222979120) (lf 8265006128515753967656) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 14966833214) (lf 1925315) (lf 1925315)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 109961363914776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 16107962464) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 855771899660582926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787531) (lf 139651063988252) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 12482723868) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579145) (lf 1080987068756918336) (lf 132505178579145) (lf 132505178579145)) (node (lf 13724904574675183108148) (lf 936853186835775550) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10403094675) (lf 131954281570368) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 7527136360068471586846) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 122606687879206) (lf 1810635) (lf 1810635)) (node (lf 17114833089) (lf 1044949469739221040) (lf 17114833089) (lf 17114833089))) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 9371900844932887904296) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1099008066416705644) (lf 16443580645) (lf 16443580645)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 9371864802941729341456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 8265096202707324796972) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 765686707202113544) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128485) (lf 9297996766251510611992) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 7822338320538517733428) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438324303) (lf 747678905762365460) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365063) (lf 131954482937896) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031319405306755432466) (lf 927851479636181020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 1135039061318139982) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 91263223595046) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516071190661) (lf 1008922871206674467) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078618) (lf 94569274638376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 14966620196) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 127557308317776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 6198817661073102192664) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 16107651130) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 78074720927756) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 1144021517400522768) (lf 1138699) (lf 1138699)) (node (lf 127554691580040) (lf 9298113859841822457880) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 9298059835337991585850) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788341966) (lf 90170691354660) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898505) (lf 14228676692) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 7600815249972386922526) (lf 31339638464533) (lf 31339638464533)) (node (lf 974931) (lf 950357387037261832) (lf 974931) (lf 974931)) (node (lf 16980598971) (lf 11408965674) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671562903) (lf 6198790635077291409424) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117023) (lf 9297969753449839362088) (lf 140200686117023) (lf 140200686117023)) (node (lf 876647) (lf 679984) (lf 876647) (lf 876647)) (lf 3326229))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 8264898033328603856920) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 116561923440716) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932939) (lf 107214866432028) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 864783491727163420) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395921) (lf 9371846814931498893376) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 1310776) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 1135014320561684532) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228325415) (lf 16107421726) (lf 4228325415) (lf 4228325415)) (node (lf 6510288981) (lf 14161133582) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 127550328602672) (lf 2089087) (lf 2089087))) (node (node (lf 720660063086346376) (lf 92368640737296) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 8265042157312772997160) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 14966980688) (lf 1876069) (lf 1876069)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 16107372568) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 17047617662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900154029) (lf 936826793187737614) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552868493) (lf 900827138461597726) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 13825064988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579089) (lf 9372081002112122585152) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662517) (lf 8560036937906308562980) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 9298023791147809767454) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 122607493185586) (lf 2056415) (lf 2056415)) (node (lf 2072817) (lf 134152364916786) (lf 2072817) (lf 2072817))) (node (node (lf 156132597514260) (lf 138548129792016) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111478853765) (lf 1144046258022760488) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 9371954874934276915216) (lf 88521357598865) (lf 88521357598865)) (node (lf 40136939708425) (lf 1144046258291195948) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 882780298319101960) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061833) (lf 9298023787849274884120) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132620) (lf 9371873829932193398836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740300103758) (lf 9932505108) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 113810124955783) (lf 810742501865848876) (lf 113810124955783) (lf 113810124955783)) (node (lf 837768498751226002) (lf 1144027563506122780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206597) (lf 9298167936022699835476) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007273) (lf 97867675353126) (lf 2007273) (lf 2007273))) (node (node (lf 810731505810817156) (lf 131955624009812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 113260972589096) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 950357389050527782) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 130857722298476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 7526983234382605828120) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 112163071557696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145129) (lf 765699906978791436) (lf 16175145129) (lf 16175145129))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 9371954879332323426328) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 1080980471284400186) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 1098968479770247204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398541) (lf 1966243) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716797751741530132) (lf 9297915704756752678942) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974871) (lf 14161084424) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 1098971775351849002) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 7526956208386795044880) (lf 1253401) (lf 1253401)) (node (lf 1144019871287689374) (lf 7600896320263237877800) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990885) (lf 1071972721737187378) (lf 1990885) (lf 1990885)) (lf 3522841))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 130851279847436) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 116559171977244) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 1008898681950502940) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595533) (lf 7822347334334842257472) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224480056519836713138) (lf 134151156957240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 954870335869190202) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228276247) (lf 7527082316872943042590) (lf 4228276247) (lf 4228276247)) (node (lf 6510288921) (lf 950349691261059092) (lf 6510288921) (lf 6510288921)) (node (lf 14093884494345342271550) (lf 13153894448) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 87971199090824) (lf 7600815242275805528080) (lf 87971199090824) (lf 87971199090824)) (node (lf 1663171) (lf 9298077839840896450600) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 15839518828) (lf 7047258149) (lf 7047258149)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3178869) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 7084360455804573614104) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 8264979113515059462196) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 114358739402766) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046280383705464964) (lf 1135014319085289502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 16912449564) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855378520966094717072) (lf 9298113886230101524552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16443547829) (lf 1044925280483147812) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496389) (lf 954873085252239432) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532957909018) (lf 1080976071358775326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728667) (lf 1728672) (lf 1728667) (lf 1728667)) (node (lf 1974465) (lf 15570108472) (lf 1974465) (lf 1974465))) (node (node (lf 10551960965571011592206) (lf 8264952072126085890064) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 16107536428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 7674485120582419595272) (lf 15369543845) (lf 15369543845)) (lf 3326257)))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 123705863954577) (lf 10200776728) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259970569) (lf 123157382692916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353596925313064) (lf 1044909887320424456) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 110512261177481) (lf 107212047613968) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 9298059816646293913624) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 9298167918430513791028) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 107762072190996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927828394321764490) (lf 13087752250) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089973376418857106) (lf 1144037459110920220) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615723) (lf 1098969576328593446) (lf 8389615723) (lf 8389615723))) (node (node (lf 954862087250813060) (lf 131956429316192) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592287) (lf 138549740404776) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 14966636582) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 9371657641756916432920) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 16107700288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 1062937482385784844) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 131954482806808) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 10603446300) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1135039059975962682) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 93469226172458) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035389090457605750796) (lf 16913031292) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 8264916051025648255006) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1062972116733624328) (lf 1728663) (lf 1728663)) (node (lf 1711436586065756268) (lf 127554758180906) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10330573011789929414664) (lf 9663905808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 9371783751342576058408) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 127558314950712) (lf 1990887) (lf 1990887)) (lf 3473693))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1080958478769815576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710789) (lf 123159530176596) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 747685508603494414) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 123158389325852) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416781) (lf 11543085084) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858284177) (lf 8265096213702441074752) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329300565) (lf 15570567272) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 936836693155217544) (lf 918841539252813888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512784544167936022) (lf 9297969747952281223198) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007643) (lf 14161182740) (lf 1007643) (lf 1007643)) (node (lf 17114718399) (lf 15972810800) (lf 17114718399) (lf 17114718399))) (node (node (lf 3959676955) (lf 1080958478232944656) (lf 3959676955) (lf 3959676955)) (node (lf 46734143692805) (lf 9298086847040151207976) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564549) (lf 1071972722542493758) (lf 7852564549) (lf 7852564549)) (lf 3227943))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 1080962876816392216) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323589) (lf 7527136372163099492404) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 7674728318260832927758) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 837761900606865448) (lf 1171471) (lf 1171471)) (node (lf 11215908654132547092496) (lf 900825483422728220) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 9372081006510169096264) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 1044925280483213348) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509573) (lf 1144024267454660680) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276715) (lf 1080980469405351966) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 116012436684880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 1044949469739221048) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615255) (lf 9297996761853464100880) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p29450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641e0512786160e32892c59b07623eba891c1930a414486284857ea23f138c25d511d82f207ba88dc075037d44662f5825ca11b07bc8468890a1db166c8764fb78e3a3edc7d251178aaa13442d050ed875a3eba425c5870a411f164058813112621343e2884b21da07e2836c50520d9445686581a3109e07e43e6c8170f99444e7678ee506623ac2888c58309da16a2887c55721960704886c847221721fc3da51098e1a1c242e64fb79f6e433284cd09903f1441e38e90c6a20b204c426884b0b45431e1d090c721a1425e84b889090f321f443c50f78b2243da871d0e30f89436639987310b99148e28285228f971f2c86c83c2a207166439a83b10ec1440628285850a4143fe2828520a1fb0f9c28e50fb8a0a147287cc84d109541fe32586b320fd0c5e0b48316a1ef155c86e85a2a1eb07740f750f3a13a1eca878c1db034642440fc4fbd9f7a0702877c1b5015b102c2a640ab8156002c05650ed8a5a168a875c6ef0dee1732874c17b214f13fc85350e78e421d02872c30b1ed542a62c890a8a1c7224c42150a98b46210c44987c5112242a2443c591110d43860f1810b041942b62a984ff2159437e7d390dd8782436e42590d9909a204a86bc71d1f4e433486ac84321a7224c44850d18b221c1c1d08752a19f07942cd8faf071e06cc18d50cd8b221c1c1d58752a1570e8c85550cb8aae168a864c753218f2244449880b078143161d18593110f425485788870a56222442285a2a1871c1c1d090aea183101c22150bf9f9a1d0285ec889110d42ee2c9839b03be07e285cc88b1066145285bc8451f4d42d641a884d111a1d02859c7411f9a3e9a419c87f106542c627f854f0a2a3f547d350af8b221c7484a8753110e222444a50ad8a2a0704418c83111121eca855c5910e3a425444388890f8e2254854c1f90a6e1d4a853c515106621fc3de81eea14b06bc0e84fcd9f9a221a851c5050dea3f5c2e650a1909a1f2a84fcfcf03dd427644487baa1370e7c33d909987821f1484bc8931015425638e8740a127076c33d909183de423e3e2908d91261ee2845c1af1f5d1a2e2ca868a848b00f412250898b0a0f9c28f508781763fda3edc07d0fb622043c4427184721844138504d8e1a4132842c5c50b9205b418e5083808e03ea840c0bb01e541fe2f28684a0fb0bfc80fd01f0fa1411e304904681fb03142bf40f981f2003407e507b835e074a24dc60f0cae126c13950798ca20b1283bc70b0e3141c611e9070a0eb191c837507380ca1532838c169067a3ffa837c0b5056d41b62c08520a0d718ec38c506981820b1a833c3cf08d60f92832c57f1f4211e407d50638fca1f3a410c8411041418680e87cea0bf11ec247857ea0bb1024221505b808e065a82cc48b0afd415e2058026a0ab0f3c28783e2a0a708f42de85c504e6005c18f5051847a005400e82730b7e0c7a827c04f0a360672138c06d04e14136308854c9fb3013c7ec485d90fa2172825c64b0d0541260f481e7004d411e0338272a08b0154013504382d2065a3cac8830f2941063f487811fe540fe03382c70b7a09ca81ec12905fd40ee0f3838ea0731f6c44087ef05fd40de2f886828417082c08c50358cb215fa819c87910fa219a818d01506090ff61e9848d07f940be1e785df0a1e0f923dbc48908ee15fa3c3c1c30f0e1eda816c579092d40ae1e983fca05301b42a650278c0618f243dc81f10de21ea812d01f10c9408e033826ea0431e5480fc8830fe13fe611b8ff890d712cc2a647858f0a21aa80ec8810fb5218e11b80510bee09823efc8630cc91df63be87da8f031e043ef48578b621e1442b501b87aa01a4259860d0825406634090178c9a193c2bf50158fb622043f750138fde0c0a3bec77d2023216430c500f877e0c02806c7dd0fcf220c3f3500b8ca20b1a3c9c7e50f2540261e980510bee0fe2803c3d300a217dc1fd47e591021f923fcc8830ff1401602a82708937005416344958936159c24a500388a6125a3ccc8410f3140063cb881d90fa20727ffc6cf06393ff611b80510bee097a7fdc8670fa721f43e94ff98bea1b3c18e800f04c5214e3c088530b613fde32b82c69feb17ec30c468b8b0216a2343c6870b6a1a2a7f9c23300b6099a090c8930f89047e08f801502413fc602c85fd04cd3fbe063857e9fdb030c2bf4feb8c1e192c3584fe98b2a3f9e282854c9f87165c7e14fe58cae1aaa7f1c659058d3f8639c87370b993f7e7d982151fbb078c0134fdb8812102c1394fd987a6146c2f983fc9faf1954329857e9fab211430fc8891061187630f85ab0c393f4e0f180c89fa320cc43f87bc9f9f1eec7e6c88910893f2e224846c9f93115c25e4c4d8b3215343ac857e985330a41d88c4c9f8f064c0e945338a6e14cc3a94fc58b2e101c22784d3096d3f0e20384ba9f831cbc3a64fbf9c0e384c1438e1a8d5f195c16546ad8d5e16f43564fbd8f8a224c3d84fbb8b26077c39381fb1f731d4c7dbc7cb109a225a1c6c1dd06ed0e2e1c6857d07153ed62fd86470d293ece0d981e104293ec633586790b9919ee2c981db1f5119b6336867b0b993ebe0f2820e9f5b0d841cc830b06b53eae2a380a108810cde18583369f530e7c7d24fa78b1a153c2d14fa5835207e27d1c4cf08d9167e2ab859e9f4302e405e857e9f3f05a418d4f9d845e09127cdc04701e9) (ReplayFast.packedGroup 6 0x100425151b98bda1a0a8dbc4510afd46d605b80faa367197c36351b1912e42840fe41f78b46076c421812103ed46b604f91aca35f43542d151ad8c7644328d5c61f235321142d151a7a2ba187c42285a0a34b06cc01351a38e3a1d4a8d0c213233f08340f283b2a33b45443a050a38c76428c220488b91161d028cdc071037d466630a8718a32f113c25a507da0fa3e728cac4490945464e2ae84a2a323175c7ce4fd58b423f5428a518f836605ba8c6c60f04e545e61cb8214a23f40241a551178f0620ea887c5e907f1441605d80faa1e301442fb8262a1df048442185a08943112425050a38a8e1c6283cd0fb21fe06541fc506f889e12da239c4730afd419e31d8444a07f101c21e500580ba018c25b459f86d6167a7f8c041008a147a7efc0630a993eee1f890fa91271cf48bc48898dda428a441c58d221d22062c691048b27164c87847c58b1a1f1243fc239200921f62cd8fde90eb0ea47dd48738b2e447a438c58d222d21be17b8bf6848b178c122486d8b3643ba432c23b207d218611d907890ab08c483748518bb6419a24dc23b093521361448ff083f7164c0fd430f846a0c3a133c23104cd0ade11982b6856b08cc15a42b984660ae215dc23305750f861e783e087c70f3c1f143e5879e0f92121c22f0485092611782488947163c251451589fe1452288c4ff0a2116962c685a48ea716443a941f78b2607da0fec59303f91d562c887548ea316443a844a78b1e129a250c58f094112962c784a4848f08bc1234241845e09022b0c84d0ac11f0642687c0801321f400447ab90fa1eaa3c6c87d0f19200643e88009037220c40d47a991061ea23e8c8830fa121064418864905321cc41447a590e61e92365c87f0d9514e643f85388ffb21fc3fe477f91121dfa413c889104d20e644988389007224c4014809901221c241fc80910c1208e40488228f4321043d0478f90821e3a3d6c86f0f5916c644085b0907b2204436479d91021e72365c8750d9516c642885b0907721542d84561907e158241cc83b0ac11dfe41e85608a7320e429c40098efe00228c5c1a903f3164c0fc51898aae16862c685a0a1fb161487e5187835e083a3abc5910ead3ea62c98fa88a3b161c28e51118b2a444218bc23d062d422e2cd908aa05f00ec81750478472411a83ac23320e941a611d9068a04708e481150878476421a7ffc23d1ffd3fe619d8ff89fb708e47ed4fe384763f8a7e4c5971f911abe11d86ae84c708dc1314261846e09821fac3d307e90fee1e983fa8daf142436b416f8a1605ba12ec23704b9097e11b825e84b708dc12d4273847209ca161c23b058516a62ca85a884df08e4137426d847209b2135c23904d5149628285248a3f141428f445987ae11621fbc3d307ed0fe61e983f8896f165c25b441387aa104a165c23b05950b1611d82c4859308ec16442c784760b1a25cc597097112d62cb84b48977165c25d44bd8b2e12f23b0c5990ec10c7611e831c863f08f418f431b847a0c6a18cc23d06313e7e11e8f9e8427166c109420d8b3608327d7c59b1f5d083e2cd820e8423166c1084fb38b363eca8c2c1ad039d460e31a8718842b166c10a518188121532886c40709be110a2cfc1a50aae16340e1910d0b3d45fe2ab87871f4d45f622784968f0f1e1c42746fb89d210fa28ec5050df614728bdc597080e15328bcc74f0e3a1dec3a086350db21c628bbc333066a3bea8bac1d103aa062c89a50e18b364382219c4330a9942e637190b8a2e716542c184e50b51452e2c6836b2295429e37190a6a2e3076c7db50b989fe42e241ac835111945be2f5863ca1731d040c090b8a1971634865516d8216043c0135125835e44922d1c58d0b4545ae2ca821b211545a62c981a303f144660bd90f49823297c0bd8c109fa308dc88c482582e243fa40bc72d0e561732407c87f1049144e27f817b21ea3f4428947bb911205c43dd90f48f6b1ed443f880f07811f0e40b87c2a2cf06bc10b809d039d2246449859111221d4a8b2c7270b220e9c3838752a2c71c9c0ee83a9215342a4296852b1f71458639383a7224d457e0768026a2bb13fc289515b81aa07c2856c17b2159456684e880c884f10042135157846e0d0a853c181214d454e0c081eea2470d0c8a983448f0700244208782a22b076c2c991148dfb1bf48914ff784763fda7d2c59307563e928aac4ff02e214528a9c04d04bd20d642688348f4f205c3d3500b86e20db452c482b912620aa0e2c23b201506f60e2852d037945462af81eea29f0704885880e90971414425514d8a5a14ac1ae50fd8a0a43f2844c5052111452e0d2910e8a3b0fb428e45218a0a161c37e8520a29305c40ec81ee90971bc4425512d8aa644b2891c5050b0e448a8a3c1af0b36085c10681d503a2042c8a34fbf9e2a0a747df5147831244d28a2c4dd1f8542662c99098a28714148915141a17a20327dcc5911f7143262c890c8831b06540c68026a23b077488e513f889e15fa89ec57b093144ae2c6871d225544ee3e0884d11193ee67dc81f8a27315a42b5838ea12f425c1e15137813a075289ac091010a009a402c889100944ce01f80f68fff224c3ff5131880220de44988370a711c3e38787110b9944be2af90cc902b205c40a482f90e620ba03ac075038544b60bd81c09f6f164c1d58fb6a2571d4c86a85a2a253)) (q (ReplayFast.packedGroup 6 0x130c4ea5323a6460bfa99bc60f20454cd601a8240a667165c2cd80c12663019c091532f865e3c2a06dc03707c2400406d532d805e3e72994c06d00ce12da7fdc5dd26523fec332532b81664c92994c0351f394c9e21b9008a64b191c1819323a4d60ada990c05b26414086181902101b94c862fe901586064054133531f8b5616bc332531d805a106c817807d2637208c3c8531981660ada98bc223222143be08084cb21de07ea98ac401098e128a989c6cf06354b3601f814325994c463258680a5df017c0e492eea61f161c37890faa61b1a8420684b487e3161422784d70ce20fc4248530b887217a402283faa613155426385a0a60f059c05f8026a60b15542d0530389c61b1a980c0670e2102460488191039d4bfe7238ef505c23d7297ec2c5059602ec17a46338c661c6297dc71903a64be602285e908720fe297bc6510be20b9434252d785c6012407d4e07829e05542494e059c0e3bfc77782851c09381e703827905223832703ce1f04f63c726ffce07051e0a0c14d8dfe9c0f4b5c14a827d1c0d4b5e96b8e00a5eb3cfc78382cf1eb54bce7838e5305b63d6a978c9ed01aa314a977c04101514bb61a58169063d0b5e97692df1c8a0b5c72052df85b24b7a976ce551e120b547a052eb84fa090a974c00d003a0662973c00b002e0662780cf551e020b747c252e58be2097a7eac54f1fa94b8e3d3884ea5c33c1472882db1eb14b7e1708ef0a5bb012412d5261a4c21f1a96dcfcf03e14b6632b82c4a5af0a2477452d5a4a2447212ec5f104b94b4e023819ca5a3045c08a8026a59f012c966c0b701e94b2e02680510a3d4b262e085c70d551c4613987110c1e1d82963d24d0b454b168b88b5ca587434c3a852c1a1f643fc0278196a57f15a42b58390a57b13cc31c8442a57713cc80452b9a09a09ca95bcfb3256a085443e857b081e12da95ac549036a12dc959c457004d4ac625d84b90a9215ec10a52af808e012c28f516da54245b47eed2a1042608440da8fdc8127024c0438026a4f3012493c52ad816e0472955c61b255320fc3ec52a78af21242921c1e50421462e921918aa54b103c08884b6a513027c94452a38e0e44aa950c1e10366083a94fc6e32161463e0f0918ea53b186c03e929b8f1e217a94cc1a524c54a5e0f0857e895b12b427c5295834a220a949c03f01e91296261844909494a4636a831aa34b06d48d241a382f6154c0ed81a2a2c34584402889522c944c62c79130a15b0694856528f86160e947b550b5a16a1452946c7330ec14a2e3318742a51318e42798444a5074a0c94592891e554a2e16782db1c894a2616a8e46a5073bd49418ef0a50f0b3c16e8f40a50b0b5c7ae528385a23902940c04d22d317d41314fbd874e0eac5a341a383463ef48b4527f809e40aa303c6070c0a153293ec70724f7497c2d052798be20ba413141c1834a07021edc3db22b920d641a9094a4ef1b4c7cf5275871e3f8c1c55273801a0b1a938c0b5056949be17381c4a4db0afc2e6526b8fce1fc2934c1dd03e1499e7158df102663982932c39f17e722041e04a5d94ba2fca931c1791105493e0bc924ea4c342740f84a5d97e21de452e525f9122210a3e0c7c1100d42de84e90b6833f162433a84908337067c007819aa4bb05ec44151e3905e129a60bc6350879304e3048272980f427487a4a5f89de056252eca5d15be2fc4603877714bd301e60b859102f613fc3bb8c131f4e452c0d28707108621144238b8f110620dc30f910b0a2a45740df86d9082e478c6034c178eee1db460b525b90721ee292cc17906ca220a92bc04901e54956060802690cb030443252538e3a42e281bc651206d49467e790caa49f0d940e0524d9f4a210a925c4d7097149261eb857ea48f43e47d352458d4612d2921d0e31f4d490637190e68bcf180c2f385cca47f196c06382c6a47b077c1d48727215148ee2f892398092098a91bc5ed246b192c2e652338e6a0e3a918d00107c1478e03881b923c6428a917c81d07c1297652e8a5b0aae303a52ec5530a9e2972916c0730b3d48ae2f783f8a453076c0fc522788261532912c6e303023a92911c453093148869078fcf0b45487e87c85a2a43b02dc079521b8e6a1d8290cc5470885485e20384b4a42b43848ba5213811606c40e75211908a467684e90bd2339483e0ed81eea41b43e42d2520b811606c40e95209889220e2903c7090dad48162a581d0a40715ec24b5201809617cc1fd44a1880212828ffc54f099a0f6c8d351fd8222009a8d5d1ab0a2947ee1fd85ef092d47668ec874c8fbf16c43ef51f98c8620e28fbc09b03ad47d604d81d4a3e715240e951f18e0e468a8f7c6330b9947b62fb902aa3d7152c0ea482f905e21228f4c1af03a9479e1d281df231547963848318a3c70f648ae503f87ce40fa8f0c3d908d9477e02583f8a3bb02dc07b51db901e108a8ecc5790931475e2d3822ca3ab011405251d38dea0fb487d51d181fe08523dfc8290f7d473e31d863307f1473602e80a4815b019405651cb8e3a43328aac6d922a94726022803f092920c602380f2837b20c40de51c788a21732897c55f0ea53e9609090d3225e3e928e2c5cd08aa1a7425a51c3871215fa8e0c1e5042946fe02080a4a36300740cb4ff781823fda866c3ab23624332412c6d9104912c67eb84b108b146f620384b6a377) (ReplayFast.packedGroup 6 0x1af40ad4103827a0ea439f88e90b9e0b3459789cf1672032c1108157159a361443a83970b2e16542cd8b2517362e5c08191150d2229046b69015010a09ac6b3422187521cfc4748b2f139e0e5c2ca859b04422c945cd8acd222a29022e7c8e9173a04f4065873f07520f244748b2f139e0ef416685970b3635b418387f30f022ecc09185cf00ce057c6938d670d7a35846c24bb39ada0b3405780c105e235a435a93251b092cbe2cb859b024a368c08f8b3891d31cfc1d4813d01960b34190824b05d623a45978b398792352a597cb2f266a1f443f883bd207a2eca474d3330182173c153473f9672092c6c783a916720b3409e83bd0496032c17583cb11d20c8499a87d10fe21cfc81e8db291d303044744b399b8e166c43a89dd87562c92474c5970b364ccc153814926751cfe1808d4c876f41845e743a98e7e04f406583a905d60edc47489119222371a1dbc5990b360dfc1db48e9827a032c1d482eb05ea2e4c39f82cd064216642cd892711d2277415e8da9076e35ea474c651047a16542cd88e90452026c15382b10bca18242e6831320a20b2a4eec5970b36358c6b693350fa21fc417f81250266354c99d8d588e7f27745c989dd0e7e165461e473f93ba16642cb873f19ba04f406583a91af223a4175823b05ea19444b88341068605c436c86f921d633943148fd50562131c04f8cce8e7f04f406583a91af223a417a865f13ba16642ca8b390e7a1c743bd86bf06860ac436c86f9013e1cfc44690f90b463e9c664c55519912ce609e80cb07520bd44ee85971672336c3a48342967304f406583a905ea27741a0834302e21b6437989070df2338c33b8fd50986334a4eec5710ade2efc1c789dc92230e842cc859b122127762cc859b1b8e27664ec8911873e2d4a483c5990b2a1d243bd48e98b2a166c11543a9875215c42b788e9177e0e4247dc555258d23a647d83a90496095411b856f0b2a166c2b182e5057a1d345958339062243fc6bc822904562ce40db8125004e277448588e91222435c4834b398b2a15142cd8229045602140e94b2b8ae215bc2cc859b16530ee41c748fb8752092c11b85710ade0cec19f8393057a15c42a2816f0b2a166c6bc82290456074c47d91348753092c1d48bdb1b8d0ea62cc859b165216642cd8b3916560ea45e54b398b32166c1cd839d167136a62cc859b184e2d241d48c4293bb16642a289dd14aa244c89a81d29ac301645964d598b2a166c092822b1a4d354e2ca859b024a04a41158d4a9aa310541fc85b5059534fe0308be78c1e09ba5f2c7d10fe20c0a5f0c0b5056d2f6e2cc859b076d173e2cb859b00ba048a09ec2cd027a36cc6a283210b9e2f6c166813d1b66351419085cf06020ef42ca859b045635e25efc3bd06012f7632382b697b704941814bd38bae17ec9558242977317ec30d45e1824a03d22e7c22f059a1fcc3f787d30fca09141208243000600bc01c85cf0b5a175c2f085dd17720b9c15b8da91ab236ac246851b24fd2ee65dc8de2979f016c5964bbf8b32166c1dc4bb3879235b2594cbb316520e8c5df4bb99a7e35846f38de10a364c2a5c8c05b04cd2cbe1e48d62965b17fc13349d98b363ef24ebc14f0561271633785cc827b04f46c749bd80b617f413343738cae0dca43ac59917411f2606086ae827b04f41718d44827b04f46a244f583a608a209ec13d1b65089e4218bb6827b35e4113813d10ea092c4ec89c50ae215bc2ca859b13ae13d4077822b137a1dcc0ed89db0e3a48f485489d3072e0e4227ac5970ae215bc2a185950f924ce459684f509f218d438c833b247a0e4c4e94b2d8b2e166c08f8d5293af165c4eb81451aa11f262a0814f02a605146a984c709862f343e48bd493b3165c2cc8be113ba054c077814513b22f624e2c5970b362cbc4e2815301de051459689d98986354a43ac13d044e35e412585970a8216545ed89d9029e054c077814517a6354c2608bcf17d21f2631a8442827b089c6bc824b0b2a166c0928dcf172204f443a87c917d121d60ef83a903f6048442181250b2e16542cd887517be2f743e4c777045504f62cc859517da165c5f084cb03be15141d291e70f9204843d28843027a01c45db8be71772155c7e38a54977316642ca8bed0b2e43bc5f04bb78a9e16825c8c24b0b2e15c42b785990b2a158c5c88bed17c22efc265839307220ce419d839721fe06a47f98be697230ba412585710ade16542b18b9117720e4c19d874d0352472c5f54b9185d2092c2b8856f176e0e5c1c88b90976f1c1c5db4bdf8a56132c2d04bb78b2e2f7c5db84cb17ca2ef438e925f0b492f962b785630de61d325efc5970ae215bc2b1839306720cec3a690ff1bca2f7c5f284cb03523fce2a785a121c607f26f2c71d225614b48664dcf8b36092c59242279af2092c113814f139e368e2cb859b164a04045cb48018e0e153c89542279b4e02d41748d79059a165c2cc8dcf077a089c092932305fe18fc2d786450c8e1fcc6f287811fe6368c1b9c60f0d61089e6bc8da71b9e0ef405a82e904960b3419085950b36273c0968d331a7e191415b87e91002089c0db83729b9f16542cd822b05d2092c12b85950b36054c0778dcf04514c76232931c9b9f15042a281d3032649fc21f8dd71a72373c6e5841b08ca2f3299ec78d0fe54cee02e811aa673165c2ca89d913ae))) (q (q (ReplayFast.packedGroup 6 0x8ec1c553c389d24f0a9f9c17121e94fc633b82f4a7df17bc2f690faa7db011c0cc53eb8a8e18e49d0506f89b241ba8f0c44923c14fa69289268a7cf16f434153e58b921a0a839c06920e54f8e02e8026a7c313bc0af53df878645640f8534783ce4d1a8fdd1fb09254f7604d81d505620a9c0d88c1290ef16c443b53db81ae07c29ecc30906ed4f5e2778494a7ab16e4013480789de056a2b0c561100d09262eb824889d7160c27585a8a7a70bec1e153d181a607c29e7c09f02bd4abe033811880a70fbc7f892af2596014a3e5c7cb03f1128626084a0a79b0bf41e353cb8a7615fa9e4c78116594f1e1f38444a78b11c42bf53c381de057a8a0c72122821d029e0c4d50b5113c6278868aa3b7476c4235195898646529d9c44927652fa617e8be8a77f0b8c07b53bd85fa2e6a9ddc0a103a54ee632d8458898b13147e553b79fc215fa9dac2b306f14ece26284a2a0af0f5482b53b185f62fea9d7c65f0e894eb631c86c6a75705f485a53a9909a01643ed47f98fba1fe418753a787720e429d2c7830fc14e8e20886129f87137c7e1406f881e01ba9d0c09f08854e7e0249364a73b3bec7b483291d354e6e30782aea6ef16cc9bb51cb8b96171c1eb91caa7330a9c82382b0a1df17041ea85c707ae43ba25ec4bd0d7a12da9cbc0b727254e561718392a727017408c5391a1a61d5a9c7c437086a0ac48f6c05123d94e361fb83f5201201142f482b0a7170134130437d846608d41be538984960d2a976d2ed06854e1e05b8118a70b05a418e426d84d609b49c1c06b20994e0606382caa6ff08dc11d82eaa6fb092c17a510f886a443a9bdc5f104c14de63288680a6ef16f434053758ca20b2a9b9c6cd0e754dc622f8838a6ab0aa49aa82b0a6df1c8438e8cc0a6db102c221536b898616828fec5f104c503de05d80f6821b04348fe5369857a0e429b3c65f05e14d962fa8260a6c7138c25c5361881e12f29afc311004d4d767e690e6a6b7095417a53598cd2173293fc5ef24fd4c4603080a6a51b4c449468680a6af166439a8fef07214d560308272a6a708dc1a053519fe2073a5b2c3a107322d928a0d14107854d3e76785a71ee94d3612582a6a6970f54283854ca69303940758026a30b062c8c25347862205be0d6816ea68b3d5c7b0850f1d2d4d0e02e803f014d235e27f877e8107235c46d8026810302040008082a6830d2c1a086cf063d136e26d85a88cc7198c5a0533f89c216a299dc57b04192f4e1478bd29ff70b847fd532185064c82927c1a5249d4cbe37190b2a6330b4498c52eb8bae4baa942c333265d1b2e16792848a07140c36550ab83b642aa96dc59925b5354e2f98d52a6731c7486852d781764b5a122c0c1058508be117824490a300dc42851a78a9e469a876c1af21d94a0619f9280a5670c241bd82b305e148860c09220a1531c741d190a8897712ec25c840f256543b610c90ec896315fc06184b0a66b152431c86bd0885429e853855f21714cce0f2859b0e5e16242bf532b83ca0832992c217035e07548709134a443153c91052e588924c5296dc50707aa1c2c2a652ab8a961c62937c09b0c79497e2778492a16b1b8c85a52458b0243ea88ec3d70b8e0f542e084e1223947be27490e2a3971cec2bf511d8d5212d2877c6a90979381627990e29bff37fc70250e98a6e07e24c1c4ef033d0e0e1c1857e92eb135c0cf4973897e305c0cf88499092130c26689749093260c2638972833f0f4c1eb819e905320a442450e387a60f5404e843ea1af0f5c1ea9244982f0f4c1ea8c16976f4b6c5db50d583ba2f6a866d1891f9e447281ec24b0561373e0c090929b1f092c1a14457821a115c25b4d798b02147a6a9c51b07f534ce31491ee97b7154c87449118c06194c2e648e9a196158e86a916489eb36cc6e78da687fb35b447443a9809617bc1fe41039b660ea46c7810312222fc41d48d59059e36fc7de8da6875340f46bc83a91aa613d21d4c3390ac60ea2595c47f20110ea62b8856f07262f6c1d44563867e40f40818b2b10c2158a595c3391655158e2b785630e9a3534699503d8206433481e825ea19b17d42f58d32a07b013402184f51af1405649e893f0b993fce19c838e9b570b0c162800d1b553f5611e823b07253ef605d926e9bcf19742e64de580b64052426c2311099378e03080a29bc34aa430c4dcf859e363a6e3c01101f536fe6eb8db305ba363a6dec04925c936ae2da825e9b53153c9634da381760b0a6cfd0eb0e3136462f58d8b8092097a6c2c14f045535ee83193349adb18241364d599a8a35646c74d69851e0b6c5c74d678d8605621d4c3a91b8d356616d8db29aa716542cd8d29045535362cc85951a9718dc3bd4d3b8bd634ea5dfc33f0e3124465df891089eb16542a2859b09e934ee1528d269a67150c38c4d278086097a5dfc3bd177d23a64748d271b1534a604d82289a4f34cc14a8dbe99b701f43c787d6976716f43424b3985a24caa597c43b014d2c9632282b693b3183c13645cf80ce09aa1d4c3a90b32166c62183ab07422d221d4c5990b362762081c103075236cc2e78dbc91d323a414e82911b2123a669d82931a5121d6030826e8e7f018413545cf84fe367a1d4c2751b6636f414b82991a72374c110c061027b18241374103827a0ea439f88e9165e273c2e781030792165c2cc86ad0196) (ReplayFast.packedGroup 6 0x51b29c5c5f52715519e2ea94669d03079439a83b1072139fe2ff8647293d1df63be82669bef3a046fb841f1cfd53de2c283e70921352e6a58718a9eb02840ea54f3835a06240e84371a5b625c20dec37102f601e40de54f1a1ba432aa77c019003e0472a76c45302390e5611e823b07290c76284831ca9d706bc10654e981860472a73ce39024e37e2a72c39f07322d1aa71d00101c10b5616a8eaaa7cf16cc9f342d59d7e0b5471c44318862018c20952878746076c38e90c90a6e42625facbf51de31dd45fb46cb9de24a1c3658f2a9de33bd478482d31de153860f1820ca9bf003c18f4eed85220a147765177a2ee3a6a195c32b064e0cc477c432b9df60cac7b45177a2ee3df29b4c02720924da2a6ec3612135481e10b91248ddf17347f086ef0626481aa6dc1af04364caaa6cc55722554f062c193c0a9af1bfc38c548ba916084aa6ac19d03a50e36390838ca9a70d841e054d191020f0a90fc52b243d21de1b788770dcd533e873817106121b641a354cd8e3a5302a62d1b70b9951b610d94c528d9532e38383a12819532639394c0a98f01b413754c5a916083aa61c55711025272897c80b11021f14869852b225d53061b490c6a97f1e0c3f554bd8a7e074a338c6710b99476e2aa840123b552ee07480f1004d52e626185a12412210a9fcced920834fe47674855a0822152a5bc75f0d5952d630490229bcf141c28485730aea379aa59ce891dca0ccc767487b8bbe21eaa58c5e907f52f863228be0a95f119420d83e0a95b10d41fa4007800e060a342c2cd0d0921ee287905510f61ba2a55c67709290ede1db824693cf04c424f89e6a33f467c1dc54a99996132466c4f6f85ca34ea785ceb11d8a09dc75d432d9ede3a34785832d1df13dbe7b78e9906563a927b7c33506523dbaa53c12b1c7152960b18184a947175c12354a18fc61fb4a4fc267000a0adaa4ec369225107061b481c080eb156403a549ba0ae009c046843ea67f017495643db83c208320dec1bd07b51386270933ea93306c410b810f0419525e0b18182a92b17cc8ef4f9f867a3e7aa49c9ed05fa30faa48c16703d50ff61fe826ca5c751dc09fd2e3027d2e6e5cd82f717e9523e2ea841f01024c6c1f0548d9f9e43d2a45c1d503a201740209306a7ab08dc9ea8260a913010ca43c5eb04c15216285850503394d460c89350a7170cfc9c5484d8baa21341f0881b0fb951ae2f187d1103651ac123530181820b2a720c4cb0b490b861708e408e231c4498081b50429520e32c82c89b033dbc78583231ef935fe6bf8d810afd52067bc947f869a3db2448c71d0746076c3e583c30a6e22429ffd09d217a4ffaa3ec7b9110a4ffe87a90e702e24ffa97fc4b50972103c08c4eff80c20a7c0544ef39de63bfc1418eea85c30b8497f82db1ca90b8617082dd1c8d39067848e4125fd489e826922686bb1c1c1ae547b8cb20b12a3cc1790b2551de26785a4a413163c904547582ce065aa39c21b035e467ca365471a196213c40a8845213a210c86988030aae1c9c1ce81dd0eaa0de45f983c303e20dc459c533f82264cfc10f85670ad612dca37c549041951b60d7821b042551ae0be83e2a8d3171418e5467883e0f82a32c37f0d5d425e1d090972671518e1cf81a903b61f2a8a3d14703c24c92857c52b215d4fae32890689f771bd47dd4b65873e2d9299fc21f267d4e0627993ea87b715441ed534382864d0a829c65b270141461bf905120a60b2a95ac1b32569433e9fa90ce9113222487e535da6ba168aa30c6f121f9517e038863b0881517619d86cf0dfd1a9e2cc86a6a8b70304957544f9f4a513a0fec4cb0b4a07f442154598d8a1afc24a5457881210f2448c891101551562fa86fea8a71c74a28c361218d390616f8e40a89f210c2d2544d8bda1bfaa25c7370e7234cc7f0870d0e3151261eb83d3093139be38e87429c6338c40998e6ea88f1b6484a54458a16142418d544386ce0f12372c8770dc949962ab836924c9510603890a2a6c3113c9b051939a660ac2039c073232550ee2ab92c6a79718d42225197a41a225a2cfc0790b3d464e1b581c290771b6c36f883a8a6b1ce434e919683fb20ac090810103fa07ec29a9192a32f165c22784d72796465a317c62f28754efe02493bea87f1fdc181543d97f6092c5d0543b8c461732a1cc453019150de33b849708a24e0417852498a0e4922a1ac1cd055d4e469c88842999b132c6634a0394063332a19cf991e8a0b4c7b04a0389a2280a9a9c23d26a550c622784b8a85f19fc3a6542d8e42168c7e6cfcd0e85207e3d6881ea857113c26b8496a8530bec17e8b8ea84f01c40e9524b889e492a1f8c5050b2e113c26b930d07e144fe2cb913ea84b0fcc28f5423881a184aa10c81b10b5507e22784d3242d1a9e22786a722414ede2cb930d2241343667a90891a190fc61f893b6a24317347f09120a83b103443951db898e476c984541b881a1532a0cc17b0a29505e0088023032d50560b881eca82705ec8ff53c3813e4f0aa08c44f254940ae2f7902aa81f00bc2ee8246a81b4324a00d4010781502e0b49409809a0672a03c3a318dd354e0278d52a80b0b84764540390121f8a9a3c189268d014e0c88052a803203484e9150a7ff1b6483653fd84aa0baa9fdc2811ac14fe61df8ec49dcf1d7c77353f795fa05f458d53f5847a)) (q (ReplayFast.packedGroup 6 0x158c0d4839b077a0dd449680210036067c115811b114e040473387690769067e277819f1342479c3e6889926721da44d1433783520cdc1ba85cb004a0e643e5892f063e1eec4cf89a30e4e22fc10b88df114e45844a5876f13424ce486190c7112a226436c8367213a205448590f527a605c4a8e8918917f24bc3dd89a3133e06bc46f81d102e21dbc4d09339180e225245ec6e321851eee3dd877511c51eee497821b035e22f43b88775134a4ce40e887bb112922f63ba89a88f9722f43ba88be8ecb1dac8e546e7842e47d22b1c1a911e61dd447a41a9925a233446d81a90ac623dc3b788f48ac724b446688db03520f4c91e856325b6068485d812110863e9c50c930f0eca265a2b1c1df073616741e989ab261e498a0d4c56303521b9a2b1c91d0f96158c47c491da5b60684373876911e91f2e98485a51c8223bc25f90e311411b9e390839b03be426485d87cb0f8e048440290bd10860ddc1bc874321ce3e9c2d286c9064e191416985d909861b9c819866491774c2445d85a491b70cdc45b48cd866e233449788b6917722ec25f8c17117d233619b892d12e622dc39083750b96009418f88cd1086211442790d3213a42f440a87430e82459436c88db133a49044a888e7073249a487a912907860b7c0b88367123a0d1c125891291b70f4c29193f311cd233639083d31f4e236c3dc87c31006434c44787410732459436c899d2aaa2334893895091b7233498483d321ea16947208171097e236c45790e31301236e0d790c30db2148c0e8821713d123361e988e711b6430c36c955528a623324b9c33712e626ac4609165112e43e450cc92d261225f42d284bf099614cc8718a1892e70f4c98790f31f4e210c86991650ede26a2497c1af25b514ce49684c7097e25cc60b897c866f0cdc4974531873a14cc298877eaadf13cc60b556d834a0da40e152639346462c4ce50f38ede265a497c8cb125e43cca64915987a6267498789aa9af30dbc372492f925e1c846bc94cd2986268a6bcc1b72ada53044ce492fa1e6232a445d10b03811ff61e98013004a008400d8083261e239219bc76b066e154c4659119213a21142d18932866f24bc385859907a64c3c9a581a10ed61ff42918d790db21be4445872121ce0cdc446817921f2432c4a5488b929e0d9493189a08ffb1dac0b894c306d2237c87a915922510cdea61836912960cdc3fe888a9af30f4c6bc94c311bd55b61e98013004a35e4922956b8df2065a924c72f24914eae2a993aaaad31be429152c98e16440c3b492c8aacf0e8495154898df25552924c59b03ca49228e8c2a52911325e2ba856f0a991a662638c968d2f07648e845af8d2e16bc34c535982a603e2339c67326b151762fa945ca72708249c955658c8a4c621e4c48101e90ebe1e487790eee319c3bb83af18de0eb43bb8c2f15ea4594474889514de42740d793f303a137ae0948deaaac7064c0e85561908a4274934555f8b4614ac8d1515785e2295a891c5572545215e8ab9122846308c42ff8856aabb1de43bb8c6698270a9c60982b0aab7162489f5259834a49628fac1af23e9491e9238896a83309e47a746e5a83245742ef86e4aab315ec2484f9f9f3e51daaabc0d528ee3f3c0f955558326148aaa9c1932a2d446e2ac911aaaa34b2c8b45297847208dc154526181aa076c9308fa8823f082408f51c58a8e1c248e25227a052489a856c3692159423e0ed920f211e07e2896c50b252d3e7e7e7915a9d7b1b3c7cf4ea79d7a0a4c7534fad8ffe3eb27cdc0b71f3543ce1b481a5223243cc89654678062519aaa7cf1d051e3c3aaa6ceed1c15552e2748496aa93013c1fb55478aae493aaa2c5572a87069403943f18b0a0fc2aa0c021004a07ac924521789ba485a916c4cf245943961cc90e4aa7f17943598682aa7b015c20f807d25361872a9dc481221d41960259064aa73217430e55378bd2477a374c73d0dd151ae76082d31d89415601d9054903f40bc01d850f103d3afe00a80f28efb17f402d877c90bf3afc71d407f90b6217ca35878f00fd54d62fe877caa6754bc754d5331d8938de7548e37059e38d2754c2db05a23aa2a99ce3b05a23b02a98d4210c3954be16680f8903f207c0c3552d882a0292764c85d0fd13b0e1668ebf01f254b275fcec305be0b6475f4ec39d860b44764552d9c7238fc1698e36a8870bf4a21552b86de498a7dccffd0a4514c6298852f1f7114ce44a87c70e4e14cc85d5529845a08ac0d791c083470e7c1b481a2aa4f05ec1cd8592aa4b46942a647cb83be1f2a253c4010992129a09fc0d305f604fa8aec17b22b9548e1d19114a7234e44865552180121e7c082551f843a0f2aa8ec24b068d546e9ed855f251554660b89516a3870e1c8e155178df24402a8ac01501e9544e0bd81ecaa2318ec221550f8e1641aaa86c4c92375131606a84c4a4b7164427f81dd22321c9c92d550b831a43fa89dc5870afd42a60ed90a8a12344ec84a41fb8746076c4489287215648a40948333212207eaa84c7b9213a434c42287530a56168aa83c1e5035e085c1075505835e085c995522983b60e8c0f887b90242434c91485372345540e04b81d2aa031be48a154ff8c0e18f209fc13f0b4953f62878740a9f7026c0e950b58aa242d2a7cc3b31db1527e0d681d0a3b3162433f91d8a59f1204967546d835e) (ReplayFast.packedGroup 6 0xf7645b893b1c0a24a21d5c39707ba0e841d543dd8986490c84588b701fe155c2d0884310564b941e6c53312510eae10e8926833f24ec0cf88ea83fb1c74945419f8ed2250c009801b2ade2124a27411b85320a4c700407580e21854213401b925a228c00d893b00ea020e3b4894280eb23ac0fe83a300e71ddc49340258b3a1dea00dc93b0ede004c46b893b0eee249c39e892d033e228c01284cb0ed2169442188472216434c1e983d500e6006c4858557010606941b4922d00ea070c489898100e218dc2204083899623cc2d2401b8ed207942cd81af26961c0400d4073a672263200dc1af0042006c08e8215072e468c4a1402592a63904422909d104e42f446783d301aa13148ad81f30abe05c43a086d90a1e148c4ab40138756228c00983ab00e616740128765045501ce496802500e6006c1d580210236170413980831cbd0d5e3fe8980810723ac731834f03f901ce08088ea804b158c1d5892d0042006c0d78025023a4caa012c3d70a0e4ccc49f892f128624bc87684cb0b3a169442290bd1086434c2cd81af26961c041e9871d0ea60e5ca9488a101fe1ff401290d112c21614a2390fa804b132c2a784ff0e3a169442190d30ea21a4434787531056211c2c783cd21a2226c4ad8401262a20dc2268357034e06ac01291a723b605c4a13402587ba0f7c3c191171076140a009c8b700e624b4461855709961684423910b1086163c00980250042006c0d2889f0106234c47184ff08021da441b870711cd227e0d28557113e05ec4bb899700ea0da43bb8960913f069488d81c112f21ddc4ad40738aae24b426583d307aa1ff446185a1108e442c471889f034a01cc0df945f121d22864d490d112d1227e3fe817b132d1ff62738c1687570eac2b1c19f123d14ceab7893a8757228449685330ac6227c47383ab0e0e1ff438e927b0aaa22c23fecda90ff9158e29988a1125a22cc2b181db135645648c5839f0ee625c22b1c1db07564b1c7d2943b2316155442188bb23de158a459c53303b622847db89428a67228429988f9116623b43bb88f491671c1c1d088b323de23bc2aa912b11ee260c47a48b3918a22cc46181a506d2497447848c387a6004c012858521f655ac460c5850a3d22863b4893a8a6724b429992c911421d9449348b191a6155c8f788b091430f5c283933311ae2284a66894291430f5c283933311ae242c37391ef21160e5c4a192a30e3a431c2aa8367120514ce2e385c10a66228438586ab220522e60bd81c0914314cc10e859d07ae141c999877a8a671da427783d3043a085c1eb8507266624b4299897111a222e44b6871d1232211484e90bd0e86197c9eb8491019616140f9817b12c114ce3b484ef07a6085c1eb8507266624b446f93d71142197c4728919108a427485e85331cde1d0c46188cd22a114ce009802503322304299899b02f63a8248cd0cb11752396472889f11ce169438e8fcc91bf1da410b83d70a0e4ccc065890b11be2394a6688e69217230445d88c311e7210c869933891bf432c422909d03e605c40bd8179119a237ca8b94cd1335237ea66894e919b05e4466895091b705c436c822691af171c2e585c10b724052450c3d307ae161492f47bb842e06bc89b43a587324f7a1b8d2512231089e87a87c3111e439a0d4c4ef01de52aa0cfc19f124e1db449683a506e2132c0d48227117e1eea1b8c227035224b41d287bb06e206a411383a5033e259449687bb06ea172c01283a7063e0ebc2e0801b1ed63dc41a682731e410dc60d4819f12ca0dc447947bb9186268c26588d711cd0e9611381a9125a0e943dd88c3115e268c47388a111af4624866884512a2427487a88cd87a605c40bd95691339228626389812ade26a244fc4c711a655bc47147bb8eda0e940cf8971044e067c45c81a912ca23448658845213a42f43dd876312d91eee1e990f521ce05c40bd86d90a4625821d2c2270352067c1e9876512ca22e42ab83a711a24a8c4b4896d0a664c3c4b081dd02f6427c8c443718eee48f44cf4227844e0dc41d283af0f750e960d48227125a235c45088d7074a06a4113892d119a229c44f9163115d23368f387cd113245940fe89a2914323cc45088cd11f1235e3b683708f9704cc59c432b865636021d2c3a5074e23e21b8c19f125a06a411388a50f9623b40d7837112ca233626588bfa32e45923e5c965074a07f23ddc021003608640d7811d0425089e496819f0352089c3b2c777127516561978eca8ac70f4c4bb930f12f9089e3dd83d30ac625b498782270242434c2ca91e711d916560d7916506e1089e4b284c7044e25822b1c9650b2a257c8f7895b0aaa131c2b187210ec9158e2b185a08b2b25943e585948ac7158c47647cb92ca15543ddc95b1c0a25a22cac4c30e4216544768765835e0dc41d3927c8b2b4dac2b1c8430242479a298c94922c225c20efc21f222106a60cf8779124d067e0d481df033d0cde11191f683bf1dc43ba89a48353067c19b8563125a06a41ba8025004207ac3ba81de87371c8493490f50e8600cc05980dd0f262c920efc73d0b2a0dd428389870b061d920d4c72103be163c22481a911ae1f1c7d441a98e7a16541ba85c70b961dac3ba873b132e1604aa0419f866e158c0d4892d033e0e6c4d18769133d0e6e393844903be163c298419f835226140d4899f066e)))) (q (q (q (ReplayFast.packedGroup 6 0xc844ba897705a202cc6ec8dbb1b1a2f7483185de92ef0cec6ed497584720acc28485070a0a25d44bb8dd10c120a842f582311bce17346e491ed0cde3ff24bbc6d9069525d636c853d233125b62e98dd91b762f74764896c92e717ec2e9853292db17ec299496984ae48d4178493384ee3662349c693047e0c241a047cb8a12141c91b46938d2636322f2c65f0c961792349cdbb06120b4415980cb0a12141c29f82370d261f2c1a28dd90bea183c2e6887f0c96074c475915690ff0a7c43a4879841208a23e5c7931b751a4e6dd86930f270d346ce469381660b445ee87eb0d1a0c243c987cb04ae095443c860901660b445ee87e50fde0acc06583451ba20bc414c82b70d2635dc59c83bd0e9e04dc6e687490b4e1b0c3bd4879846e02cc15982330a12141c28285cd1bce19bc8158d5f1b9200cc0b183cf10fe1e0a3e5c79305a22e3c14c82971ba234ec69b479384ea0a7c3e58d368dd304dc6e646938c8e2f742fd87ed10121a4a31fc92d0e31179628485070472183c13785cd04a60d1c2f68d928bbf00d41458240856f0a6418042318dd20f6406585eb1b4a15cc282856505a20adc24c82310bbe34f4235896904be3024026850f1a45177e0658da505a20bc4065856507b215cc24c850504be2e3c02682971aba24cc6e04231856e369416886e9006e02cc69b81330462370423595650f260372118cda50dd2092c69b82d10a0a14fc11881710a1e06e40e98a5a846336942f582a11a6e09d42ef8037079e08dc28485070462180c2e6863f1b3a04cc16880b300b24c6499187e90f1a0da403d42b79b4a0b4437485df079e02cc11b85050a7e24b415b82750542092c2f2823102e2143c0e98a5b06d22972118c2a104ea369416880b31bb2191c5ee87ed10f2348c695833904621b24697487985a202cc1c18d9c8bcb34c46e183831b310ade6dd86e9046e24b46d2887905a225b469b8133171e00dc0598dd9056e2f741c184670fd236746e6878d0c1221fc2f2841500f925b614b8d3690f3143c0b8853f03a614146dd8d3711d60a5c52646e98bbe36940598321046e34ec15282cd12da24b44b9850f12ea116c2338dd91b9a2f7421d86c10bca1fa49bb88790dd125d6059902f10321f945ee8dd892e725b42ef83cf12e6119c69d82cd054a3694059823312ea191c5ee87e91abe373419c843b1b6a179436485f910a525d611b892d1bb125ce4b68d3b054a00dc6d280b3056d25c60948d48856f08dc49682cd0bbe0f3c2f582330a12141c6af8dd90672191c6da82b70d921fa440e885307c217e420a86730c7925b669d896981960bc24b2c46b1225258622d91ec92bf40749fd495ba7f60a0481c49538a0a142c29f94d492a3141429d8441088612048f6494f8a0a142ca04494b882a401a4a4c5f50e31250e2eb827d0bfa186a055c415015517962f286c10c7924fe210861c925b180c49649338a1e11ac604484d883e2132496c5090a0e179491a492b80ae04b403e49298a7a1c62479c5050a16010447943f78ae614142b291fb07ed249e2fe8618923f00fc283850b016e4f8a479c1cd033123ae6af81b91a6d23466ad81b91a59233e2ff8bcf1197500c34a42d99eba391c16c8f2a914740249c590fa8ecb16cc2da86a88b9702dc95744af8b2e14ec257857e8b8f45dc9428e8d06623a921c1c647070516e638583b88707358480682b685ab0e141c141f79f9a1682041ce3705a901ce0f29232803724ec3b7893b010624fc49d8073003624cc49d801303ee13744948555097e23cc2d041f7803624cc49d85c70b9617042dc8765182e24a426884cd114624ac0fb88cf20291d9649d85cb0b72171c2e087650ede40523b2c93b11a2250c00d89330eca249c60b892911e64c120fbc01307ae0f5425b811311d624ec4688943096a1a3407f801b12661c7460b89290aaa232c2d181f7108614dc961491d839a54548df4919874644ba43dc03b10f52136018884c922700c4a4743cd8a9e0f32487c0c12725242e2a9915c9207176ca5743e58bc60f9247cc2d317c123de172903691eb192ca9f48f1828e4b3a477c143272d23b62ef905491cf010c77f48e5a1de004a471d11d0025237e1748dbc91af031c9dc48d38b0a3eea468d0d70025233e4ba80129127408c2de90688d4f1ddc44946a58d4a1a9a466d38f271923160f49356917703bc9f848b7813e4af21f2c03d07c922ce26792e29163076c9e848a1835e02448b6489f807e487244dc03f0176054407943bb87660ebc1dd484985ba0b7c71a47fd87de0fac2c545958b0a50922b1c5630b2a3efc14c82971c1916562b18e091e1e0a6c78e45638ac6165414082831c3d16562b18e1305123d3a2b1c27f050e0a1470d455b8ac6156c779827f050e3bda2b1c5632a9e0a2c1498f148ac73bac77482991ddd156e13b827d2831083e2cd857f0a7e083a010c23b001a00840608fdc86530ca42ca453385321862292c4150825140e077867709de06a4363930b02b1109e2a790b883db03440bf81ec87bf43ec19f851e87bb0ce419d8524879b05ec8d543ab8b0e49220cfd5292485004e009801b8eea24ea009c933033e004c2b192c91285004e2b180130036067c495892d0e0e0eac261858f07ba155c0d285a124f6210c2ad883708020f321eec3dd0aaa130c2d0884310564b9407f9505116d) (ReplayFast.packedGroup 6 0x104a186c7350e620c64186839721c90c362ef839f072e1ba41aa85690afa08540d78fb325820d8439a873106320c3474d8ae702f2298a186c3611ed208d40b8851b061a0f3c7b9435586c21cd439883190d2609941aa46f580ce4ae2349c3610bbe1ba476782050e621ccc2be85790aea15a42cc8759189a4d2c78c8239209a09c434985cc86ab3da41aa8f188dd31cd4a7246938dea18ca2efc5df0e6a1c6c3b58693265e30b2349c7351855186638d8569213a42f40f788250e81177e394876918d917763ae8f70861b0d847388f691d360c340cb8029008e01047258e1d0162049c02b95208a0f200c405431d8a160c7215ac36d1e9109261d190e923450906393839d04630f04864921f10250376104814d0455036606e823101b2369411d85090a0e14ec29e85dd0ca21a4c120834120a2184c3e542418d260c842ef80dd04920ad430c82410fb220fc11886e91bbe37742eb8ff48dd308c429e85750ec21f842ee83210bbe037412482b50c3209043e887f10dd21f3c42882310a7a15d43b0869301b236942ee86510642177c06e8249056a186412087d10fe208ec06585730a0e142c2b2826912521d24158934123724ddc15e802701260114249886917be1dea434c4d50b4e04749fc897105fd21462bb853f0b9e0854420c9dd17411f8634982310a7614f430987cf81ba177406c8da50ca208ec28385090f9717342f6834a8dd31b0c37483028d27037438b834a8c7f0e8463745dd8bbe186411885dd1baa1a4c31f879988d63722349c5050c7e116c23486931b9918fe7fd86411bb117766ea85df056a037406582f50642092430c82410fa21fc43ec8785046203646d2862f064217742828dd91ba2353c320863f17a63fec6e4841508b60fd42da90688d2717a4a56462f82520c0a30cc0dd1b190ad606e82b480b7016c9d240dd846203646d280cb0a7614f406e862f0496186411f85e50c264fac14f8dbb1a9e52f447581291362359c53746198c5e092c06e85df046203646d2853b0a7a18642f28613053e36eca5e88eb14ad18be06e85df046203646d2862f171e0b9430cc5051baa37646e886410bf6174430c885b108218fc33289611b9118be29d853d059a08fc7fe8d5f1ba217c42f28dc90066097c3098043112634dc6a781332a7908fe16f8dd481bb032c2b2823f0ae617e424c85df0a0a03741528dd51abe37242358bd10a1e1c5c6ed40dd819608fc2fc85df0462375469b8d5f1bb2372416f81330056176c235863f10ce21a440e878d0f32214406e80e3000a05ec03d423f8bbe03646d2823b019615cc28485070aca19442f282e51ede08fc312862f0d823ff42498d371b92373420d8467179908fe06c8da525ee116c47b85e50c123dbc2ef82310a0a1d246ce8d371abe37646ed813300564fec02c87dd0fc2206c3c7902f047d177e2ef827f1b75177e2ef8d9c8c7f190423586648bbf177c31f86091b1a0a3c6e8463f8bbe09d443a8d8d051a34da2efc5df10fe34dc14b8dba8bf315cc282856523da401c21a84968bcb08ec28485070ca217c42e645df8c12374414c8dba89370a0c4de423f80fa252c6e442319b7603646d28657046208fc24d82cd05be177c96c82c706fe00546ea8db50bca1e4a2efc0d91b4a08c424d82cd0aee15d42ef833b071e4b622efc0d91b4a08ec32b82311252142428386030bd6173224dc23101b2369432b823b0a12141c24d860f0b9a094c4ec449b846203646d286570476142428385df0b9a094c12b85eb09362e3a2efcd9d0bf2180c11880d91b4a18fc7fb85de8c7f126c06c8da50476141c28582e50496095415e80270bbe017429f81d3019615cc28285651ba2375469b88eb1aee04cc4b289af1b92053424b91ec8bf3180c06c8da50f9236742efcd4f0bce374224dc27f05323682118c0d91b4a08ec065849b06960bd43e5860f04620d0406c8da506fe36741a78dc4846303646d2823b0cae0d2c118849b01960bd43e5860f0ab617e416683210f9236342ef87cf203a353c5c88d9c8bcf04a4990449b81b2369432b823b0696126c1188797056b0b6c6c642318a12141c2f340d9856a08f4118863f0c1e36ec06c834b0f960b441908d8d0d26375206cc2310c7e183c06c82b5047a0acc06585090a0e0cec4b4896c8c7f032c06c82b5047a08c4159853d12660cec4b6863f05e125b66af853d05a21c64282853f0d7634ec57181d3182124ce06582d105660d2c17587170f2f0aa42ad8b8e8d27177c83195648a67192c2f687490d05092601a80331aad03666af823105a202cc15980cb0ae6159401980d905e2125c6e68dd5026e191423480dd18161e6c35c87851ba2174433240d99b9a0ad411e8231125a032c16882b30a0a04dc06c8dd104920bac6c68d690d6a30444ef809b2979092611e892d1ba2192c28485070be225dc2e68dbb0ba617e414c8619107e50fa06cc137047a24b4325803305a202cc19085090a0e03643cb87d310ba37441248d8d0be225dc2e68dbb0ba617e429942b58d2636d2118c6931b6a0ad44ba833b05a202cc15985051b3a37646ed8dbb04fe25b41c18dd11a6e08c49858dc8856b36344ba83210d2624cc19082b492670b440598db71b2e36245ee82771af50ad61688035056a1f3c2ef893304810ad616880b30a12142c3f282b506ea0c7a4bac6931b6a)) (q (ReplayFast.packedGroup 6 0x300a2fac019002202a435c8fc2865b18dc0beca57043a044c5e684e302fa1b1c35186a1065a1abc2fa879705611abe19684e302fa1b1c3518a57043a35140898bcd0d5e1ca43cbc14f01260b8417a89168e53138c0898bcd1a8a295c10e817d0d8e1a8c15886af84ea044c09282370d5e024c1ba81590092065c0138055254a348c8d6844f059a0b8c8048c170e523e2c7ab8e750e623882394c7970e523d6c74b8e15007654f23cbce7b1cba37d473b931d1cf90cb6271817d0d8e1a843518a571a8a044c5e6832d0f961e5c11b809302b201240cb802714ee43fa3cbc4e302262f346a28a5702fa1b1c35186a10f961e5c82d85c68f97087408985f513ae1e5e0ac82e105ea2454049432d89c605f436386a10d46295c10e8113179a0cb42fa87cb029e024c17082f504721e5a3e5c4e302262f3452b821d02fa1b1c35186a1065a0ac42fac113046e1abc2fa809303ca3f840ac9313272a267a196cd45033605f40898bcd09c60cb404981590b8e0124013941102fa35140cd85c723da4a243e5432d847a08dc1964a778ace4a923e5ca571a8a066c271817d0d8e1a843518275043a044c5e681250f960dd49c685c7046e024c157815904e64b5c02a8c11059a29dc5b68c170e523d841998e96982f3cec7a08f451d263cf498e8e108e531ca49384b6d9cba0ccc73e4a77a71a09d453b8b6d1ef239c43988e1c96db09d47a58e951ea23d347a9931d1c2529de7988f351c1e3ccc79b931d1d211f2e2e386af822608dc049815900920ecc95b417d94ae044c5e684e30f964c0c698823702fa1abc178814f182d0d8e57d8a7718fe320c63e9413190105f66a28a570f964c0c69882370d460b3410e8113179a138c27081251a5601bc0a789a300860bc495b93d526ca0e5ca328385254a159c87f874d1a7a05f46428a771906448c643417d96da05f46ab8363191d355e7478e9d2642396a69ecd3d06ce34b66478d2c9a7b3d247bb8f19264239c2698c113179a138c17a82ed029e08ec60bcd2b00dd1f2e27187cb029e267436382e10d422e3c43a855a8f97138c3e58d230d8e1a84843826f25ba37fc3658b8e8f97044c271815882fb1f2c0be8a22974f13349824a578226138c69884e3022634f42a48a570af22f345d3857b1faa305c35182110eee0eca69ec1131a7935160898217035e34f660b8213075e1a8c8cf4d3182ba00fc0ad4d2f979a024c0ae4d2d9762290c5d18bab06d243da647c36106ca291a037c11302b203ac9a492b500dd32261e0881321f2437c2d28c89099a323a1b1c36306d629da695c9d904e221ca5d7cbaf1762290ca668ba29a474a942278c10982f044c27184b910e615eca374ba78226009c95a933b25492e965d58ba5099a2e9a4dec283206226f2608c00b002a03ea605c0590bfa4a72604c72f07252f361eb8bcc8f470b4479f45ad8f3e1e8c3e98809048e16ae2d585ad0d29301e7588ec1059e3b1225ac3d507ae12d40094be1862240ea5efc6570d612b8e05d8ae297a749cc12f4bd19df63cbc1678f48979b0f5452b8012803f007c6e34bb39ec239641688f4496db3d2474b83251e8d2c966d98da705a2351216cc2d9164a2db41688e5496db3d04592c2df05a63912571c03f01f529761998eb694b7141489d4a5789c612da50cc01700160672424ca1910923ad416d8e3e94333aaca028e389407044c9b1497d875e25f24efc44f26192776aa890fa935705b40f549a9a09a181c2ad49a5803a003c07949a3839a01040cb49a1a8ea15fa4cfc5f524712676021825a932f04e40968e3084fb09f47538eb884fb09f476a82791d6509f613e82871d5d263682688748daf263436b911320e2224236bc6d7131b3b3c7668323064e0c947728eb127163a224c3c1151f9126161c59291072122467678eb1065e3a223efc589285d1b5e36b94b31ffe003c49946d7809a4e142db82608c870c4c36b452f8b0a43ea231c5d90fbd09261d191a30e061c14297871d0b22076c8558891049248a43e390bd0efe39bc32185d905be118c3ef424983b609224c1d50921e925f610c81af2916461a283c399224e141ca694979900a0e321cdc46307351ebe33287850f5d25de2c29222827f4f449e9813f03b225da38fc71f23f21d0a4bbc0ff22f125d60e981d7035e08aa4b8c3c31016204c4b6d0d321f2557a4b4c2c7247e0b140f4857e92cb3e8484148c5858a231416349618a7a3f5c884494b84364292039c3b100e524ce19d93649127176c01b83e090d3030408e485190a204c409c8df090a337e40978e60904b175c14a8f9c8fc316cc5d9475985121d62375c6eb0dad1f3e2c484968eb300ac9d447338b0a45f2105c06504151cc6169812d11f21ca693583028dd30bbc3cb4427a43a002c95643198cee0c36077849686171db439987290eb20c3439887350fc21f3c3b58319187a1d74185928f03ba1c6c213875d1ed61da47668c3b0c3221147b485a5069e3c5c5b682390ad21ba42ba8599035e085c8268a0323a643623f0c76b0eb21f3c399830d187a4b5453245618892158489347cf861a306a3e5c18102f22a4a3e0c00d23611d66186876d0e6a309a399c76d061a2ba20bec17d16051ca6394830d0eda3102374c3d325b6071c28f45dd86d253c2186c76918420c341b085dc8d2743d43e0838c8bbf44d40e743558c1a) (ReplayFast.packedGroup 6 0x1ba454681dd073a49a41bc883907365342374c12528e230ba1b8c347034631ac5398371186504163d081048cc72ddc45e933916ba225467c90bd0cc639ba340c6e3215e494a2e4c6e7228e1eec8f485bb0b8608dc11d85c926861a0431e82d70dd1145641a8514975b060470441a3834631b245cc5531171068e7078347034645c4486c71d077a514c99c90c717de22541b39317044642f4737890d166a2d745bb8cf90cc5243611188e328e61b9c8f4810b175a24349a3913497df533453741a3868e369c0d18337a126426c0b88367066e2fba0d1c347034629ca6d3cddf11c62d4c8b583971c2630940c086e31b4e534a709c941228d377e55d863f1bbd28cea668a329c1f0d1c706c3bd0ef51b9639286e49c130d84a654e0598d636846384e0183b638041d1918b1f6e327a700cd7b194137e651d8a3f2ace28f26f8c3a11001377e0bd85530f6937767d38845217a209c5db9557098a157ca7e4dc786ce426a1c6d09d100a0e324e2c67d13892ede26780d5176d37062d9863126a936de0c7950289ab160c26a917c868f1da41a34d9988ea12142bf4d9585da1abc1784d9386c229f2600d0bf0b4529161b4836714892e961b38a4e868f1dac1a34b638b7e36621a3cc011b26319c1a38ba4968319ec5c48b4116c62cd41258d96868f0d1c2a7876318da429c610435386c236da1a3c54f13da0d4c3b185a3108621144278803213a42f440a83470786295e1cc8c2e868f31b417e82fb185e439c3908b9d17ee077487a92690db21d0c12581710196197c1a3435393da06bc2a7858d0e16166427f81e5224a1cd41d887110b46210c427881514ae0f0c1e3834f06a60d4441b83ff1b2a153252bc2fd05f62e745fb824b05524d3438b8a56871b42f41c64d6985223bd25d5c36706c22eaa113c1810dc6089a600cd9318ce30043b18dc10a9e35a49108c209b87076c6bd4dc18dce481c6dec2170dae3b3c6dbc367175930066c98ba50dce085c497914723d216ec2e18239046e3004486439b85a20e6a5d2c54f0b46210c090867b169d23fe10b86e7035e451c0e891e90b76170c11c823702e22e9413e90f511fd24c6498914692131b9c10b892f228e1eec2dd85c3047208dc484863d04f9369e8ce880c9b43060494f4d938ed6364a6ccc5c50d55364e6c98a6e9b2f0e641c6421183ca3ebc108853f0961364e0bd85531116319a6c4c11320dd12c62c584b09b03537453e4d7b873e462a445d0cb1116211a6b4cb89214e2d723dac3690f6a07021c6c38d299e43d26b3c6770d8d0e960ee83a49abb0ec40cf4d5ba99a34626abc7551875351631b824b26a934f60d881d499032df46408d169a63225c87c94769a57006c8b6497992f2225267cc24b27b90e3e2bc857b071d33de85e909d2a35323e0ee93da991333e48b88cf6990345c468c4c479ef20b7477d4c178226004a608c1370b4930065d2827c97ff1c9c2074bfd81a60bec9ef47af8bb20de41bb86450f5e5292207c1dd21a222fca84889903e220542074bf3814225d25d7c5690af2124a4cdc5c9004d26664cc899b228d2e9604e926e868f4acc1a34ba383ba4f425ccd3d906892e3e4748c6496db1a442314a57839a0d2a394c729189e1d5452b46718cce19c25acc0f126b51a9e35380a12431295e63087690ede30ec52b863718ca318c1d08707218644ac36c85550e32311c2a38ae189ce0284a884a5798ca2e641d0836714ad29dea298c6294b31ffc87c914d0b45295e1e0880b1026434c87c955f18c5291e5c18b5928a62e02521d20d102525262f5894893af537464d49a398ca42a4631499f8352218c45d4917a13a42f40f8874301964d9a46bc4e72759228e07893fc8ff31da463247298e5229ac3aa87f88ec31c2c3b0488181ce457a43bc54b0c6e1c623fccc632196210c86987f918ca1da463047f9a67230ea3e5c54923811e5e24082f48eab1ddc63044b987420da42ab84b88e531dbc63047038e460a043fc8d608beb0e84a7844b991020f12257c36107322fcc894852d0a563eb4405440f826e0f0a206c7210a0d0ede04e910c865b1c742ab88870b4644ac4218845109e1c0c38290d3217a20543aa8e6f078217643208876837b0cb40de4295852a38721b1c8d705a90cb680483de837b4b2c451936521fd05f62c1913e80df01a429d857f095e53a2014c4e302262f340be802900de08dc93c809302b101be014811306c605f45e6806f0472024c15886b310e6103c139406f8c6e0aa2014c11302fa295c10e8d45179a138c196840d00521a8c35989d9037a01bc25c876f175d00a62718113081a08745e684e124964514439827100de1afc0de84b911fa2e94521836909763bf47bf8e731e363e0401485d7076d12e62e38c8f26264e72206c1971346011c0ac406f846e01bc9bd43638d425072037c25d008601ba196cd4514ae05f410e811309c21afc35a8873081e103413781bd1746291c5678bc7191e4a620dec55b0ac6010c9bd417d94ae35140be832d0bea08740898bcd09c613840ac86af0d72492c25c914510e6159c20787172582066c2e38363037a08ec9a4923e837b1b2c1768c01171e29645708bfd037a2ffa357c049290d17d610e814f1346474417082f50d72044c2fa8b8f17e2402c8e88bcd09c6138492592b10972451425d83970ace1c5c7f885c71912))) (q (q (ReplayFast.packedGroup 6 0x461a3801101060ae46f8835285730cdc134d453183d02be26484012376129c9d9844b16d9020e635822318e10046008853903460d1c04182b9027e068c29c854f1f4e210c8698845109e205499c861f213a1ffc1d080af06be27ba057d0d10abe0e849a381e5035e166c6db826927a602bc5fc85c11a8909a60d78db7115222ac2a88269141a4f6c5fc42698c6e092c1548d450c2209a43078987004d0ae609f8fa7109e205415c8df113de0e841afd443173d0ae67d3884f102a211430f909d1086434c3ff854f00264d1c0f281af0b3636dc6f889ef015f18dc1ba8707074243449e9855f0e361c945fc81ed049619247ea82a91a8a0c2413282690e1a41341af80270e32069c0d580af057a1b646d2851104660ae41e794be827f04fc63489eb277a425a09fcc690c6e430c84b86d90e321c346a289eb05f62fd2041c13f18d61c149a381af1b6e31c404191c1022e04543d8c9410f43006c013413f827e31ac63889f118ae377462e40838a9e168c42290bd0c3e18dc1cb94d10106351412586490e1a0dfc38c82ed0db24eba09fc13f18d61e84382c54f0b46213c4f888150e091e869a38941003615460d786371b6e4b4422784d7261a492c25b869d0a8e367a09fc55118d6153c2d1884f102a04fc3a9c9f10e0b2e841b393cc827f153c2d1884f102a211484e81af027e27c2372c70d1a8904fe31b827518ba132c09f8bfb287a19dc6a282a905da09a44344551877a067c1cb8c6b0aa2437c1b38ba08aa3153c1cb85a329a2211430f80830cee092c176837f0c91020e9d889f0802314e41a380110cf2541c1cb85510dce020c3728bad0dca308c883880117551b967028ca117620d9c86f40838026085c0d7914703a2020c3dd81710a9e47fc4bf92a312f515462a886e5175a32444008c928dcb34146858da119291546009914701062624400898a8107004c4984011834613bc29c9507072e1b9c33c9505042e0d1c008899f1dba020c3dd85508d33187494d80808aa3154437286990a9e322a2a8ccff191a368467d40838aa21a6404146e583021c1c1b0940c8d331c1c1a9912b1736425a041c0830d32368463546999a3e131c68940838d323282008c0130dce085c28691470f7647a42dd8011046e08ec9a183fb010606a448a453983461dd429c445f8e3a117a29cc1a30ede1b92202c0cb27ad002600488530356101429c46eb86de4a62372c3470dca1bac5389339112e43e47d38a6c8dd70694a66836924ba31a22e4c36906ce29520d1c1a30ee2172207cc47501f119e608995048b930d1c6378c670b922eb461045c9868e31bc7d3884f102a211484e884321a6153c2e492c7169d17260d1893b126e0d1c2e48a6f228e27b4379893b126e31bc31f916521a2510c9e98c2f0abe2e745fb867927124bc4a0a45c9926a24e41a38c6f0e7a1722364c1dd0e4e0e7436490f48dd3541460b91468cf3158437985891f8219e47d8866b221218a438c46e594e605ec1b481a5110631aa364c17117311a4e5a18dc31829198e6508dcf170d17d65d68b5a8ac31cbc38483130dd5144e1b485f48347068c636439ba2c2328a0d1c513068e068c707856118de30bc1ce81dd17fa0e6c1de893b126e198c1d9946c8a27068c4f6439b985e31bc4f6839d03ba2ff42c884ff14de154c88c925b0a262f6c49c89350f721f0c36d90d3111e468c737871f0735198e99c90970d26225444b82fd213a201485e90a116810fa624a849707d2471a2b0c56118d919261258d8f22aa0d022b0c5611c1e068c1a389ed18de19243318b4f03f63082349c8bd2589198e8b583970d023082324c3470346383c2b08c6f13da14548b88b4e8a2b1c742ce916b129605c499c90c7212e22541b382fb173a14545fa46018a9a4134a6345618ac231b22e4c59109fe06942a9870711721ec441b83a106d21ffc1ae8601215a0d6c36487b30c3e434c5d686e521a1163e88487188ac30d1c5f78c6e8a2b092c85e909d233a45440f986d90e86032c6c7865f06fe0bca1dac39d18590df61cc8c3286a72eb46114337975a327a11ad1711391088e6d08c2483470d1c0d182351c1e0cdc1de8353076a2d94111437786ce2cda111c2231db10d4e98b84ff077a13841a98c710b2232fc6518d071a1e07741ce87270ac10d4e111931711c6451c11c85c928e50cde19b8347034608d47078377073a0d4c1119317077a0ed4768917106ce198c59a437786a645c45a34337868e068c11a8e0f06a60cdc5c5435391c61b9c1bb871d2672431c44a837d06a5118e38e86e71776117e1b390c686fb427447f43778446238c1bb8721134e451c2838ca486ef1b9c4ac91470dae31ea1b8d161193d08d61b881a3046a2ae40d18371046a117c0ee9119073a1c9c92d8bdb0f721ef484e83d11006434c419880d06f20ddc1be86490d92154c3a983c10e0a35e222fc1a306e232fc11aca6f0e3a164427f817b0aa6145436d8c2f03ba44641ce925b0a261ee484e87c30d260f4440190d3101a223c11a837923460f0c737871f05a60e6e382845f08c50dc61a38d2106e2068c1a384ff19822aec9b781dd2a4e44642a98b8b0f721f0c28984e1043e223c68891110e86163c9b88d0886e3068c1b8839b14e231a47d38845213a4464618439b8b22049427f871d18ce153c7d38843108a200c84e90bd1cde) (ReplayFast.packedGroup 6 0x192410b818b0d0206bc10b90e10b3607943978679293215fc4cd84588c93212c0b887048ac31cbc0f28fd50ac117762618a428ac3166c2c381e50a0a212c987804f0de215847e0922b202e4fbc88485cd0c4e1c622cfc4cd0b3d0f1e1f98023002217743d883c70c921ec420643c787e6004401183c70bb9200635590f515211f2e6828cb329862a923d8c1e5078e319463587cb2a0e19e4a4c839718ae06bc10b809121c23094a69881321f2168c2d28555098633d43d8818b22cd1ff641785a48f9731ac53990cb0aae211c885924f18491c460c5816e878f166c63285050df21ee46358c5714e631c4865884519ee2fec372826d2196213c40a88472216155c2e481a5078e070c5d082811e311b9631b86e50e31177670683f38ec61da41f981df0bba1c4463387c30dce36f23e1ca7f095e2a322eec7b90bba29ba3dcc1af042e558a2eecc6714ae17721f9c1df0046481c1f98a6f0e23319c331d0cb108e442caa38c208c6712dc00943f3a40e319c53783b10e161be439a81e50e22432c4278815108e442c2ab83950a0a0fcc1b481a50d560f1c0e1817112762e7403c90ff0a4621bc6248e8110da1ff415e935f00e50fce62990cb108a1c2c319928d07e631b467b8bf687e7092c9fc82a7029e0bd21f6c3ed0a45077e0088c608383004462f402383be00440e0876f08b61da41bb80230cc60fcc324c21706fb0ef41d9837d1db10fce22d837709de31ac1f990cb0a722a4455e8551a112236c87e43f3908a42f41f991010db21544324817914e50fce0b887c10b0a234c84e90bd0aa207cc8a890f50db2032c661852f286e1d0c1f9826305864b7c6024663804613bca8b86f9032a554c0b890fd11860ef41d98c6b12821aac3dc8113256d103620687c30d5605e433147c3952212bc541440d997a347c2068ca08f732a445548aa121ea3f3c984402383ca1ee40d782170cf2526404890e100261ec401191748f731b5c3dc47bd8c6a4f1a3dccc6b0ea71c14539817918491c163558a728daf230c0f2859b2a2e05c46358941062e18062e4929514e50c5e37c858511a6141431b944b0e3215fc22891088383116c00881c1035e085c18b873d0ec60ddc8ac884b0122062c3008681877a0ecc4a0916c8c0306bc10b90e103ca52644d38026862f0ef43bd82170dce06bc22d859b0e16481c34085052aa6180475d86d7183207440b8831721ea3b3484e880d069a44a2340d2070e521c1465a89090e42141e2838c988383116c00881c10f721ef4340884b28c21d8c0b88ab70ea62a423dec693109605c43b18c6b2196211484e90f518651ee62c4845b0b361d8c0f2872f06ee141437887b3a61e1edc7e04539a196168c2aa8aa0838314e40e04551a13a43d48ce8cc28383116c2a881c114da1ecc53184af14c11ecea8b86f902e243f45318753a1ea427442285a30aaa299a0e0c45b0aa21d4c63390cb108e442c2ab81c102f2530c60c4753aa2e05c463386ab8aae222a2a8c0110aa1198ea618c7a8c9331ec8738ca68a7338340f2845b0b36004438583b10e6a440c1ca86630026192434085050b0a14e47eb86c90d5616fc301860f0c1a15348d28ff107e6165496590fb088205c436c91930ac6293c5298a491496484498446818e522aaa324c0110d021922382c7291a2d1a0634086c981de042c22982bd1fa51a06340869388b61542340c70b0b36141488183b10cc607942c28fd70d5618342a681a10e6a004c1ca91a50b2a05c463383691105198e08987cb1b11192622d80110a7215463948c5e8a731cd40f2859b0a0a16142bf923f1d010dde3948d18868f1c749d541a387b600a2008c1a30eea15441a381a300220ddc3b785391b9e38022fac09d09e6110a29cc5390ede2eb45af45399be217d21bbc1a30eea15440d180110a720ddc8b88da90ede31a2225c6370895129e33b84ef117606a43638635200d0dde3248fa7108a427442190d30ede0e8486f83770db2221c5a843778ede0ef499c90d106ee454443b8171094d19263b783bd07422e148f890c3220e0d9c44a90970db22ccc84e90bd10ee129c73781710cbe07cc06582df26fa2cfa2e0ca0f28862f622a8c539068e068c008876f16a615443ba86490b82198a324cdcf194d17066d08e008aa31dd45a981db0aa235ec68f455196a615446e185c08c23210c090867a8b83371c5f6455183b60ef433d90930f8e05c484e90bd03e2032c25388770db21d14a31865f05be4df434944a7a9f608ac0e8444b813640f21dac70d0e1219ca113d4cd1709088e1b38a2e81070ef411490408023068c3b781a30eea0d1c0088083044e088c6388fa7076a21140ee909d22a6308a1dacbad18f1088e2a785a31086434c99c8222844f31a411383b50d02307a113cca1044e32f2200c1dd100a4ed448b4083802214e40d180830802153c7d38843108a200c84e844b1be230c40ee8727073a49a45d18bb706f253440658bf918aa0acc17e867705de092c5cf444b9be2006c49e914713dd1006041801106bf31a46169339112a0d4e84e91652186225436c8337900a1b2215cc5650ae61262041c011068e020c638854f0a720d1c1de85a3108a213c84e881507660cdc15c82170ea50ae60d782b9230d0cde2d18845217a4274421880304ea1b9c4f88c33174650f46cb42b9a2920742041c34718d5)) (q (ReplayFast.packedGroup 6 0xfbc2278fc50a6a25fc4c093b687df343467a81cd0f790e6ea698c24841f1da462b87690dae1d4a029c7690a0a07942cd8a1d141e22b4457820f11a616141f881af2aa60ec4508854d13fa0ffc1b0839b01fe0cdc25f84c7140e43f484483e700a61024376818b29363f843388fa112ed0cde2d28843066e21121cdc76903ca22bc45683f1142206bc1de819f26560e5c1e0881321f2169498484bf0736281a1d8c70d22123f848db433790560cdc251439b8c6a42241f381cd08890d6e3b48c6a837b004401180cf037a0d6c68e8a1b01aa51dcaab884502e2427441390bd22b615742af8fa307b2148c36c87411a410d6e28280230b360ef43858d5d220603fc3468c6706b606bc2a684b318b6130c3fe84a486b7116c1de8d5d0e16440c25680ff045a27b406a84cf11663b9c1df8ed2837b033c1de81bd0ef50cde282855d088e18642bf4211a27e1ce47f091092835083e50b8a0f13760694355952b02e2545c4fe41bd8a0a07942cd83bd0e1635741d88735220603fc1ca868d041e06f40d7892f0a9a0ffc259860d203608446818d011c82132c8f141bd877a357411681bd18a50bbe1f78522837b0ec47d781b503ca1cd41ca870b2206230c0de420f8e16440c1d881e50e6a0e541de8d5d0a0a166c10781af125e1534306901b141608462c28888841f0ec40f28735072a1c2c88183bd1aba08b47d781a1036a083c108889d037a26da108c6ab2a5627940b8951713c1083e1d88faf036a079439a83950e16440c50488a7037b234c2c2820f0d4a53b2067c0cf0ec63192067c7f913d21a4c62780d5019e07942cd83bd1a2a346c55684cf2aae1c2c6ae8735220605c425684b11a8e4b344ba40cf8ff20ef40db822d0d26346c2cd870b07621cd410891028047008c06781bd05de0cdc3b8877506b62ae465f87b907350d6e3ba9339112a4ffc2318a8c866f0044067877518c10bbe10f82ee837b1dc43ba81f518da1d3c48640cf8046004406781bd066e12e4425930f07a605c41ad874f077a0e8429585071c1229d44a2821707662282295c4b910960d6c1d0870702e214ac3738bab281914ae545916114f913c61ce850689730d6c25c884b02e20e8427885078e4e260a278c6fd14c512e637e876f15650cde067835b066e085c1de874f074253e219bc0cf066e0d6c25c84f1151e12bc54044f18742430ca2992a30a0e1b642aa8a790a561f0a19bc0cf06b61ee419084f1066e00cc5478a5304830d9c12040338742164438e9097220e430c99c92a32a12291444a852721ea49a40ee88bf100a42f43bf803306f239bc22e82d10f5d0cde27883a10df214dc547872722ca542419b88948a6f0ef43a7845709e20e8422c92a30aaa2a149c08a8c89e30e845458ab5220e11645d2435b86b613c4425930f009e079439783ab035e085ca4c818b21c23f5401344f186b60f1c42581711c1229821adc35b09e214dc37382170cf2422c0098397035e085c87085610bba0d844a691748bbb1c1c1e0940d102605c487c91670b461554625456188be514c47e91748a6f13c4538945314c114ae9c0906a8a0f0e843a783bd220e117c69644f186b61ee4278836714821d3c1de845714e20e84951855514ce4e0453744f1a20e29c21adc35b09721b9c10b908b17560e5c1e0880b21a64ce463444b9956a364c883435b8f7229b20b9d0cb108e442c42190d30ffe155c38383a106d2069425c86ab06ba43449c8835b038605cc381417787420da40bb44598df21d3c1de84570e02468c44a909d066d115e37c8d4a837b008c28981bc878f0eac1e3402988ae00a20bbd40102ed06f600881bd00450f1e37c81e50a0a166c39785610b0e1eca0dec0cf0e0e0e841b494cd281a05c44258c6882ef43241e085370a56453a067c0cf02ee06f41de874f07661ca41d08707061e06bc3738217042643849508113078e004c1b3890526490f1e120940d12aa255c0b885de861f2a2445f8241099a130c1b38458837b05dc067899513222aac65a91470e4e141a0bbc3a106d253c406794c91969033e0bb83a1019e1a4c6278c5f14d619e460e8c590bba534a0bbc0cf06d20e8487b83c6819f06f439781e51faa1ba453581bd0de61a4c6278369074243dc4c78993132a0694383872f03ca3f54190837529820f04a06855f0e46202c406817102ee05cc3ff909d06b64f6c0f88309061e303c0678349231e30243fd8255057a41143c141bd837a13842788a77193913c622f945317521b9c53d44e187420da4a6690f71a2d06f61f981bd13322aba0dec3a10d26313c3a7871d037a4ce422f95092546225444b8555217a43e43a185a508d2130c0f9817108b206bc10b81d088b32a9c52691ad15350fcea668c62878f32640bc8e08837b26444ca91471ab62aaa011c023078e1dd43b884e1043e1dac1f98c57037a35d46908c3303ba51f4390920918b90bbe1b48ece837b1dd410f84f108b218fc539859b0eea1dc42c081e50d02087c34584f10a0a138400981af0dce45aca6d949921c202440de8363028e052c42482ef230a246c01346818a0a4fbc80c463f99fa329431f855902f21ed222cc375043e160427884e100261be43dc907920da16ec0b8819522da29cc1cb87b50ab230a21f9c3c700221dac63243c7804600441f983c70e7a45646358c650a0a161c425930f009e) (ReplayFast.packedGroup 6 0x1be0379265156242a4557406f947205cc5c140538e520ddc8b88b7c80670da484d402380661dc4019802300220ef4029806f04361dac1d9837d07423b62037c033027e00cc037801100461dd43b58053019e035461740cf9982033c53740d5a7fe225499c40cfa7fe2034a4e406f80661dd40ef40538b36079406a85050b02033c0d7821b22d6536c9a8868b0eea06f40298115095212ac9e084db01ea0b547f4868110be1c4c778924520120bca029c5810eea4d44282801329de01bc8e994f500a6406413083631d860bb4778406fa9de004c34584bf0b021dd428284f711a60ec47f4922700de0e047668ebb069a4d3a0dec1931295033e067813f8eea31b2067c77517de033a06ac0cf01aa318c3ba89e90a2a514c64d40d58eea033c06a83f3155d0356a668aac819f1dd43b58c6e80a713941f390fd0dda1c5ca2b83568067008c0088053019e00cc09f80d5109605c427881bc81ab04fc4f4872901aa51dc422909d24d206f63b78c2e827f1dbc6334033819e014c0118011037a04fc019835f0066083c1a94033837a00cc37c8273035e064ca44955306e20c5a019c1bd0df200cc0d781932912554c1208371a776447a1afc3a106be2ffc1d08c7906c23824a69819702e2204c658908921f221c4657435f87421c7413492a328a6430c2078c750aaa1b6487e8c72841f083c4ff84af13f5083e1d083bd0e3a4a8c22f94532a1215544f989d121ea083c4fa43538a2626cc8b089b4862f0e841a9831722ca32c45de947721b6510a1a9c3a10e3a09a422f840f176909061d0835313fe09044ed43538b221c74951933908be5424293889513a6275493481dd117e11743bf42738742144c1398bff151d09ce28983a10e3a09a4951840f150e155487e8a8480670c841d08513136a26e422c8032827f008c02980cf06be04fc1d082730e3a4ce484b9453112a0bec63b8401180509ce1b88cba83831be4a8541bd93d2317c3948f9f03ba30aa068cd17196a4594a29889506a63262067c0530046004406780d1078e212c0b88e090ede3082068c9e918be1ca4a3b884321a643442af8f9e819f014c0118011019e03440e081bc84d351dc2319557108a0f640b890bd288e148a0e0c1e5038209a413983a10a0a308c704945106c2534c0b8871b032e204c87c88710b4a132c62a8585227e42246794273a912554c1ec8272862f225c44c90f9102a51dca218bd684e7118c62a426993de07061d08707035e1c7499c909708be430ca29912b2a12225444b86d90aaa42f487c8e6f0b4a197c25f81c128ee04dc0f981712202074c5ca80a11889070699c8895217a070461089d113ea18dc35341c1835e07943a783bd032652249a3955304fa558c8a181d307a6151c38685670ad21dec38a80450d8e070425b8117041204541ca802683831d3c1de86b10b6a0fe45f989ce837b008c02980d1037a144c53841bd8046014c00880d1019e07942cd94cd2672117ca29889721f229bc4d894771482006c45a8a61062e29a2068c0d104d231a209fca1528a627da068c74f077a04fc3bd40cf93d2317c39494771086434c99c8c6280a7008c0088053019e03443b181bd04e61bf498783d9109605c40e08463071a43d4257909d192a2114a30887119190e363b78cc08383280425789fc837b09cc3b1864881a327a43b181c0819f008c02980cf037a115420681af13e200440688c33095e3092068c1b70642064ca44955307b2118c6858cb30e4207741cc8bfd181a0e345ec85c105fa202c40683a52282200c84e90bd01a243d43d78742871b092c9dd838d19e22114438446381aa51dc7cf88450aba209c7d1440d8046014c06781bd08aa118c20686f902f21f2ca8b90fd02e214e47e7880088c72804a6189ba88ab014c06781bd18d5111ea8c8d04837b06f43858447035e1da413e8c2f095e3082223c769185e530c53743aba10a3f5a13ec6f9032609f4a4442ada5f21c6213ed55325f5033e0298023002227a406781c186ee346465c80d5099e55842d240cf8022008c4f481c10ed2033a0cbd0dd28ed033e39480d528ee211484e9269196d014e0118011019e014c139884b0b36141439781e50b0e15fc223930f07b205c413e819701aa3e8c3df81f2832f1dbc0cb81af109609cc13e83c70b0e0eac3978763055a14140f2859b134e3424469806f07621532156c1af02e21d8c1de819f26560e5c0e6839b101a204c84e90f903e6169409b812b026a37ca13ec76313e109ce3b18c6a832f4c3c425804f02e2166c282872f03ca161c2bf83c707561d8c1de822d282e1f040cb91a5002e4cac08e806f08aa15343868715221209cc28e85f704fa4734156860117d90fbe31b86c686b741341abc50511a6161419bcfe12989083e0b88bf2837b1da463340538022008c06781bd00a60d6c10784cf01aa1da4a3b9557108a05c484e8827217a456c2ae855f08da0f6429186d90e8231c20bcc0d528ee555c4228171213a209c85e915b0aba157c7d183d90a461b6437c8741194e05e455e420f8ed227c2029c76918ae033c1ad820f035e014c3b481e50b360fbc07f8337097e1344265835718ba0fc44bf8635207d0cde2c288d30a0a31c400d894107e20ec462e854d07fe0cda1f7c0cf2aa6161446981af0ed207941de819f26560e5c1cd881321f221c42d284bf0996))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12bea358ee0895b0b6c75844aba1e22772252cf0906463db2251c32f1ef111b684888b0819f0ccc067445f8ef2307a22ec0ef100d11660088c3888af004461343539fc20d4a22ac17102f644043aa43c9aaba0f22225d1c9021e02a21adc50506b5111e0088c3a881f0044620440d802230fa200c01118350f261e4801118790f263bc83c887e7004462143c980221dd461f43c1802229921d2cf4905b63bea1cfc24f1b810e6e15086c6872b004c0898bcd11c90e3670a81271cd90e0616682cf05a23ac491d8e3a86fb48ac17a437784960aa21b8d10120110db635e815886c703bc9f0435f8ce212421a9d26d07210c6601f891c862f012c1e4430f8bfe1a52156c4b50975020e073808284e700bc412424988d6224a120c7370c8508d60a1889e844f1ad429942238292243a107c031120507ee3aa8b0283e3012ca9d41df8d3e1a6c35180130b9901fe01c807e837b1c348e24197a4ce539c0968dea82f3415c2214177893e233a0b9c311231d04fe0ca8594819f139c01994f6810713bc801403388a642241f384e70316526a011c44906ed004600887750022077c2c08023006654045a780830ee2033a041c67b0f9a22642c0950126721daca6e8ca480df41241ab4033802200cc03787710ed6020c067d4dd1945020e33d87cd11320e7c99c8abb28f23292037c03303be004437c835f20d900ce00887710022008c019876b06c500ce011801103be1dac37c906d02e22d4c0bb8a30802300cc3b7803300460044630884b02e21d8c6338b4f280e083a029c24113d100ce0378023002200cc067813f01061da402994dd13fa42a44fd413f81060c3c3b48319062e07ec11a4083969a06f43b480830ed204fc5af8b8d06c20e8470494d3032e05c44098b79211243e44388b72827f1da409f945316a504fe5b083a104d2221c9518b570db2155487e8b54819f008c0378033169e319c02994dd13f1020e4e689cb28a6271a029c1db0cf61f1c84e81f10242210c60894628067008c1de806f04560044041803301a227a4067874f00a604fc64040538e9e2e045be805301eb34c499c40cf819e03d409fc1db048100ce019874f02e605e437c813f2152548ca2789b9072a133c87e8aa2827f1d3c09f417380661d3c11381730df2088c0b994cd0e9e089c1c689ad21fa09a451b417389c228e2019c17302f209243b48033143a424c93081712a2e342a019c6f903b60e0487e803313763e7c55242498ed22adc1cf8a1724c2111c2c9417983b627a40bc82419f3e1ca20bcc033155505ce5a581730ed2273451f817906fa1aaa0b9c769044d020e01183bd00de08ac008808301a227a45bf92610e523452068c6f90326554ca4481d7240a0ab2041c011010638340b9824101a105ce0198aac8107008c5a7406f82e6008c139806f01061da4124835306e2152ca7d817107490d4e1cd8352849309cc0b9806f04920db41b8c3c121520dc21e0cbab250e31a21b6c6370e321b64855837086a731ac612835321360db44204249804609cc3b4806f02e6020c18c909b0cf60d84849812102e2210c12485a30aaa32321d2c3a3041e1c041d181db061e42348d1439b8a9653ec1afc17121250d4e0ed87c507350c66a6e8ca082e7008c037827301061da41d2802302e508c6277831882e70d7c5a9817316a20d4c38e836104610d7e04d8637055e09945a983a107820d7c1b08b5e86bf18dc44386d90e321c049c0912b0aaa0d7c5aa43c18782202c52c8812874b2d6c5c29453170d020e3b4808286ef13048dd408381060ddc1d290a92a46537454043a5a4ca53745414377873e0c3c6c09479062d020e11380830446514c5194083947e1bac5b0406f80de1be413980830326554ca44911f0493027431a91f30be9020e037802304e61da41bb8083077a0e541d283f30492371c52943f3a152172484d43a5a702115a1cac38104922af447d8a9e870342a4308853881071da40418b8d0447144c51e408381061da41ca838106d2088a1cac76902e70e845a9408386421da41de845727020e34865884f010620545c6949d02e5020e3b483bd08ae4e041c6808306d20e021c6ca350aaa37e21c0d4f1220e28fa1bec1712a2e2dea1bbc02304e61da4113813f827e076c84d83691f6e2ada113ca3b044e2e1a139c02304e62d3ca6e8c2086e35374611436396ba2e2ca298b8886bf514c5ba435396c2117c59343338322165218bd17119410c3ea6e8c9e84e701bc01183bd18ce09cc3bd8b4f29121be4385955303b61c6497c867b21361f1c0908367213a210c0f885a5019612fc0ac9047173a41ac80482a684e70ef43bd806f0046319c1208b4e84930e7c88a42418df2499433d909b02420d9c4218a510b46543c2aa8a9c827f00cc55a40d1806629b2037c023002201bc068813f04822d2a107d20f211e427410742418ed2268a107c52d235106f63b48a46827f32644c789931a2e2df407a81db250e42ac124833321190346008806f0046034206ac407087d03464eb8b7e80df008c008806e819f1da45c1406f81aa318406887290ed2033c0378b8f061e2ac2068cc6101aa034407ac7691a310356630876918c20dd4640806f864201bc067c729019e424c33d81710242210c2d185a50aaa12fc644809d0c6a47cc22140cf97022e0c99c845f112a2cc467b844b1679) (ReplayFast.packedGroup 6 0x6d40088bf10782309c8658845213a210c869801103ba323c41b81ef2a32227a129c6f30e561cb49768d3304a6163a20bc01118760694383817b1216105c0df83d9288230d234bc1b500490f5e0da840c878306d41e042f98036063209dc84f0f4e211484e80d327a20be434b813a836b1ddc3b681b480670f5c01948ab87aa4ada44ac01111551bae16686ea8a6b0a6c29a477d8ba22ee22e7cd2300150c660a7831889e31d5444a40e3853e038a1f4c48d09e108462cb8210876314f41d84333a8920fa2019c333006511561448c0a8757150c4b0431d863a0eaa1d6c2830ef906d63b9845514de432c423910b0aae0ebc6378bf72a3e27b40d288e92a8630bc5ce824b036a466c0b8817b06961be43aa41b5875a092c6099399036909ae2e7826b036b06d48e0445598da243c10e8454921f0ebc1e5445594de432c4878845213a33dc4f680d303e61154629490f8db21be41e68754921b153c2ab8a26919f0e8c46748b19186085c0ee81af0b46211484e81ef02e2074241bcc8f1161105e27f817b121620dc20b81be921307744828f9f0a9e334caa98ce2920b46bc8b249038cee03bc27787b491ff14140f2859b0b0a234c1d882410e3218841ab444b8cee0d8c22e84ef089523f6565801116e123ee245906491d705ec8658845213a187c85e8cf722a233543a1865f080b05ec48581f307b21012472c4cb19a1238e35886c691bb22144b6888c91b715ac89e48cf92320f0a466ccef00222c8a207c40f15ed232ea4685a29187153c66448bf8e321b649ae48bd8476495443e48b9803634ca45ad0cb079a2114459cce319ee1ca2458d1190e5114063b685009073006c86c45018ed210321e8c3d10a0220e2262c1932aaa44041ec84c5195122be17d94d0915b23347d548398e42077441c48ab86d20d8451048a98022278a17fc01105fd229e6768011164122865b780111591227e8b28cd4913b1c1c3ab416f831205ba44cc01115cd16062c09500912b2da40088ac29127220424a488f8eea1de63bc840c91170044576488980222bd20bec17d0245221e09881371bd104d609a8e2c91070e8c55f487780222b32437c01115d521b62108cdb04e5216e1728ffc893b20f424e811c8e6f1cdc42d46338c66237242fc143267d216e7c78e23083e3e1a429c85b10a6217a434c2d11ca118ce008896287b706cc1ed43d587aa0f5c319485b90b638ba42fce6d02563d62419c6511066218242dce47026239421fbc439008a18f41fb92ef0c0d214e09b81291ced212605d9132906b36346d882db1a8520ce3978968904b0d9403d40d981b236c240dce331c9e143c72c481384fe0a0c7bb46938d26385472381351eb1202e0a2806704124e1a321c6431eb63d2414e8e148e470824a2d45dd8bba1c8c70a4807854210ec0219310900b2864905468184523b82005c00b1d7d0b1e16682c6871b1a041c648019cf60b4c73547fd829e4a4a3fdd03127f51fe605d82e324ad1f362ed84650cc91c8e3918f588c93192476247cb883e54c4a3347c788421a623e2c9e3002226fa206c40d15e91f0e02f8fde8f83053c77040f3859a03ca3dfc56b2ab11a5602c869489ef010c27b843b09f6029c28393608f7b15a481647b58ad6480a3d9c1af04291ec65e4801115b11ebe11584ae8ecb11e482c4753987a004457946a9869a36d2301c8eb1b7509ee30186ad0d521d9432a91bd204d09e613c954d1e3109e613c827b1dda3bea13cce0304f2387239cc44f26511cde39b8f890842388239bc41908363892399c7331df20c94746473386460cbc74c4295852a3c1c701829d1df50a5614a82910526389214ac2951eed0e361c68e468e4704bc736470583961532381c015001a02a2355d0090e66401a349c6ab0d251bc6a498b9c858b0b3416246eba8520be45c946e98b36549236bd1a504291aae09c81331ca11a9e3688c968bbb177471181311be91a96154860f26a919263248e64870b0e2436a831e82031b341c284b281c7010c6f140df82022afa001c0df0006038a34fc2d31f091a56015807c81b303646a1420b8182082a349cdef026e388a340c6811bde04a46fa4681825a04cc71741778c8205da33dcddb1b92143c6af46798fca39fa324c12d1bf5190e3218e25052e3dda321c29b0532387231fc2dd1f2918667c2822384463b82308d2a9045d180616a8da28beb091483492af03ca40d22efc41507f114d620f85348bbb04e40968e768233049408c45c98bfe232c6b045c184763f84a41459582a63b82133d01f0a4d00062fe861b10b2216c80e881b04ce00041f04593a8422ee2151c2a32969164617190868a0f017428344f7887613da2b0c20911dd14e60988de50606409498f449d893a1a5227bc6bb09ed14de03388688a6b00c42ea892b25362ee2299c03f02a22cba296c5fd0c3614ae41f94a0861f4feca01830e8a4f04b418140db8162036a28ec037026e119c91880e281b704ac06d4515806e538c1f04249806e0b7c23582492002038a283c14b014d13de30182a522dd036e20c84670baa036a278c5ef23bd1386304916e89b7284c5f48ce6899f407480944bb8baa2ee21cccae907322b9a1cecae915ce0e7457c4101937e040457744b9a0a640d225ac5d12a6912ce32c873a89630694aa181bf22362f2c03890a3199d0e9e8b283a712f1)) (q (ReplayFast.packedGroup 6 0x643b7801280331d3c0ca801112460022009c74f032a00444b38009032a1dbc2064009832a00446218019001200940ca80110066004c0148053188206540f2801100360fc41348c3680a706542234029832a00a2009c033003200240128195002200a46208011032a30ec009812501ae167438e80530996169460d8921124a210c42287071056434c84e90bd23e21d443a18741072e1a44347865f0bb21b740cf85b101fe20640488c35019e30dc231955700760f8a048d315015e15749e84053832a1162014c50d00a500660ca8011188600440ca82410012035c00c821713c5006600c80d7032a004422389e3035e485200cc195002231042a781950022494c60d40098052035c00c8025001206541f9400981ae06540d7859b00220244282819304fa1be4a4495012aa607cc0c681d307da4eec380870906960f4c7fe85670ad215ac3398437221206f40048353057e0e5c32e868d0eae225c87c947711ca1692004c009032a035c0088ca9195651dc41484c4812300cc0ca801118821c740f280d7268e06540d7859d0022006c61d854f1f4e491c38392a30ea20e5c346819f01fe024461c8117022a009c0c78db703a62e4c1358071008604ec1a0834b17e20c4c37b83530e1a1884a114091832a004461d8fa7108a42f4348868f288e132c0ca801118763e9c42290bd213a210c2a792a30e0e249449080d7019a42540088c35230618d461d892512421b7c36d85b110b2185c1cb8f8f0122139c456826a819b20ac1cb84ff002244c4a8681ab034e0d441ac855d089a07b49e8878317e220ec372826b1e3d0246792834f1eed014e0088c3b183636846204033802206540048c268053035c0ca87c500330e548a34009805207740ca80d70022024400480190066251c8b08f9f12de25743b1855112d500ce0c99352803307bc3b780190012024401481ef03ba065406b81af0b363e7c0298505031a1da400881a30066458466a403389ce16141f390fd00661bb41af4053802232142a88c7e80330024048802903de07740ca80d70dfa064c84486f90ed20d141848f9f002233541d38cd28013065400c800903ba0602004c1ef0ede07bc3b48091032a035c0088009121233ba004c1ef005218d400c81dd0b1a1c847cf81b500a605c40ba817f09fe153c7d3935d117e210c42288470db21b7c36d870110060f4484e90bd068a2e8c93487430e3e0c24066866506f6219c1198008805306540f7801905de00a44548769043215544388843108a434c84e90f502e2212c00881c303ba3e7c44f91010db24d748b08cee8433004410c8c7c85df00a406b81f383261be4a449553223d024600881950032278a014c0290ed207ba014c011032a310c0ca80111186241200cc0d70f76035c10b81ef032a07cc3dc8029002606bc048859b003245b43b48375032a0eca10cd161199d006600880190b86251c20991611fce1c2c4b741f3832a035c00888b083df065420641c3920a321a0c0c011036a014c0c08c1a837f1c5421941b583de42dc0294025832a00920d1c0110a6106561d780d704320f2a0c6c70d230105ee00d930682f3157c9e8413f857a261206bc0d724b205e206bc13f01ae10020bcc011027e2992014c4e302f215240d9802882f3044c87081a2827f1ddc09f40d589be035209fc0d70cc629ba06bc0d70ec6065406b83c1036a432c423910b108a187c42185570b1a00441e386f3187605ec8a58011037e310a06bc3370d2e06d409f83c12196211c88580d7002206345029545179605e467286f90dc9063634b81b5027e0f0406b90cb108e442c00887c503e6551437c86e5172505e686588472216211430f855700220f340bd890b0db20f64258413f81ae0f5c0ca83c1036a063400890cb108e442c0d286f90dca0e542ab8923188631045c9813f2546452c1b58c37072e05c40e1859f21fe01c461a9139257e13cc31a82ef06220af40bc418d831a07ce86588472216211430f88430aae16340088c3b079a05ec36c914b037f105c5c9418d834a432c423910b0aae004467283cd02f61b648a581bf080a2f2a09fc6f90a0a07942cd86c92202234c2c2813f03e606341d884110dd1065606b81b50b1e0f040ca845684a740241be41958de60044230884b261e1d8c0b8819507a623a44b7914b1796092c6c7825325da1b4c3ef85b720d60fe2230c6f308c21d8c0ee90cb108e442c422861f213a210c869855700221cac0bd9513121606948a581bf01960f645e5807123b2428c44f91ff199d11860088c3b0e4e432c422861f213a07742c6801109fe544c485877f01960f6423091d9186d1cae00888e919c9163e0da80110782309c06b81b5002231040ee90cb108a42f442188030aae1c849f490e71196032c36c874302e2197c9598344880b01c4125834b25ce304a06bc0d7066f1da41eb4241872a22920f9c6f90a0a161446983b104820cda06bc3d70ede163c1eb8011036a2fc41e080d70022310437c90cb108a004467b801b124623fc61b40d78782432c4228011036a2fc44598011036a2fc41e088b50db2432c423910b108a187c2ab83d702f6242c1ec80d719de23ac2588a0481af05ec00881b517e2432c422909d07ae07cc06b8c372196211485e861f213a167400884051cde3102202c17b03e600445f8865f05be10141168ec48b1f) (ReplayFast.packedGroup 6 0x413435380e70216032410a82d50eba12ca42bc5790ad20124427c05109251a9e2be85790ad208dc13187a1055e1a9c80391fb1c0e08d410646a7846e0be4048918e8827132c20986a69093175420f845490774fbc2e0483782b634a40ac4833850a3c42418c0690f410f7e8f2871880a71be40298345069618ec04842cd859a0f7a1aec2cd06b920a6166904a87c70b341f14371859a0dc2186c2cd25b909a6166826883b70c340ed43098612076a0f4c1e903b512ae16684aa84330b3410c439f873e076a0bac17503b5033616680cc8aa7154c0ed481b96b2076a118c23103b5014e1668052827704ec0ed4115822a076a057c0af03b5094e12981da902f0b3447d4815859a4772225c44b03b51ffe48181da8fc30b349f347df859a2b8a005c2cd00151eee16688328f730b3442447a7859a349a3cbc2cd1b1517d616685f481f30b3407c4783859a41fa3bfc2cd106114c616685308c030b34300445d88ba076a1bbc37703b50d8e1b181da876b0ed40ed44f189e2076a253c4a703b5071616681c48ef30b345e947739b2a076a3b1c2cd23691d5e166899c803f0b3400f4751933e076a2e7c2cd0b9d1d3e45181da8e870b343f0473f859a2592396c2cd24ad1cae1668968846b0b3411a4727859a2692392c2cd1189089e1668226884f0b34213471f859a226a281c50303b51c3e1668fd08e030b349ac46fd859a4faa0d4c1a903b51bee16688f48def0b3483246ef859a43c2374c2cd24711b9616694828dbf0b34a3d46dd859a48fa36dc8bb03b51b5e16691688d970b348dc46c9859a49d234bd43703b51a469e181da8d1f0b348fe4689859a218207bc2cd01ed116622c81da8d0f0b3469d4683859a364233fc2cd1b5519f616692d88cf30b347fb4677859a487212ec2cd04b9091616682448ce70b349404671859a2192337c2cd210519b616690868cd30b347fe4663859a3fe232ec2cd1fc50ff61fe81da8c7f19bc0ed42e985d2076a126c24d03b5095612a81da84c70b3413142e385c6076a078c0f103b50b9617281da857f0afc0ed42c18582076a074c0e903b5092e12581da84bf0b3412f425b859a096a161c2cd0585185e33481da8bb319dc0ed45cd859a1a1a2e0c2cd0d1103ee16680fa85930b3416442f585ea076a2ddc67d03b5093e12781da84b309640ed425784ae076a175c2eb03b516de166868281cb03940ed40eb81d6076a15ec2bd03b516c63ef81da8b3f19fc0ed40ef81de076a2cec01308190dae1b58779169e0024633436b91122c1c1b58ac68b1f53843d0458d898a1c62167cda51b620b3c6c643df87be12aa2b3cbb3268a206c1688e930a1e3cea2afd01d0cf115767c88f0505ba3d620f6cee11d620b74762401b803607b2184c01b0611154e00d94ba815f006c0574551803622f2298c01b0b81148e00d86e889ff006c36b406f803601ba1dac01b076913c600d89c48383006c0e043b180360ec21abc01b06ad084600d821089bf006c44044cb803619c2262c01b22110eae00d83aa8127006c04941bd803606f2086c01b021912f600d91a48973006c8a344b180361bba231c01b2895118600d912087e3006c1f8445980364d2222bc01b1221113600d9048888f006c40b4433803643aa20bc01b2269104600d870e880b006c7f04401803621f21fec01b0cd90fce00d85cc87db06b40ea43e38b764f921ebc1ad209d0f56783863f1eb50f4e1698f0c87a3006c44943cd97ce1b1a1e5c5490df50f265b3801115810f1e20a863c804f006c2a2853f00ca41247f6802686530aa4165401980320ca41978a5c86533b5c19a8eae80530f1c1948028878f3a1474383231d05006600c8e8a81af09d406b43c5826e2ce21e0cb1b218a13c21d7c5190b150e9e1d3801111910e9e0098922872b08ec11b937f2506076a176c2ed0d96076a1c0c569254d0df600d823b24a90dee2008ae486e3097412d804905b10d76976885729be097a187c5530b46213c40a884321a61ffc27f81a506d21c1c1d090d106ba45fc1e2875722621c94187436b803623844be42d985b20bc617881da86bf3b3c1938ee485cf0b9c88242f3a8d63b8476083811d890b5e17982d703b50d6e228901709210d6627993ca83b72fd456f800916762b7c0ed801117e21dcc5fc876d1f6e2fea1a9c71d265d0d46217854c866f0a1c493433180222c42192c9010022231a184c23b24d90bbe0048ae4859721dc5c9427d80121d4a00cc0191d0d09ae0aa814907aa024a134c0c1247e3f8c2bf4241988e3d2210cc2e121021b2a048c33b012107be2ab8555144907b62cd81e506b507a62778d6681af035c2ad41dd8df214ba0e1c3c9158906fe31482ae836b2bf40048ca080271dcc3bb801318d906ae2df86290e1a535a0d3c4b90595068e047936c831f022c69e4013aaba1ddc0c780130eda31ba009d1710025067e1a58169068506560df94fe831f1ddc57a418d8a9207520c0c44f097905fe00483c882eb15ec2b5849305d2124209fc16b063504ee23f8796822f0124130411583d2007409f40d78e7e0ff2067c3c915e503360c986f903e6014c9dd854b20d5014e1a58053068902be9fa936881230ce41b8852280a70ce47dc403389223ef424940299d5a0c94757402585be3d6200cc3311d05004e5a780098026065400881ef0ed225bc3b780088027))) (q (q (ReplayFast.packedGroup 6 0xdc009902f0a1e208c3cd80e1059b00443948cde858b120c239426b9d8e38f40948e6884634f4c40690bd0e81087e0c587a0843b1dbc2ce420d802228b20fbc5b3035507be27993ce824f265c71881271c91078e2f885b683c32254511836515f506fe0048af482ff13b42c1817e833717c4414417f892a124c2f884510b6d05ce0b983b28193167400dc2370b3613bc064801b0bb206a43ff845d01de0b342fb8159033605fc1358087013e0a9425e850b0d56401c0f485851fae0d540da419b819213bc00d80ef02b2117410b81a90bee0b3411b859b03361c0c80380a9097a16140318231037711440dac4c51fcd066e00d85d901de06a443182d9019213bc0ac845d042e087c2fb83d900260f9c21c85030d1a066c15e81b50db21da40dd8011001232b454a90d519bd06ee1ce8af3121a168c421884521a6187c44e8511163506d611b86570b19066e06484ef003603bc0ac81a907ce02242ec82d90ede17dc16682370f421b9c0f0401b8ede03242778237003608741ed815b02ba066c0da401b837609f400d417f89de08dc00a801d01ce020c1e881590b0a05fa0ddc21f09d506d627780c9059a08dc0da820d0cd215ec3df401b95ee13bc11b80c900361da42cd81e30c1e06ec0f29505037e087c8c689d910fe1ce403682a10d6217141ab8443061d06ee00d86b509de032400d81e30c1e21fc0ae82370ed20b3433e839d03de080c10f8159024a166c22d86b90c860b140dd8db11eb23d6c70a8f490f96108434c81b91eae07dc74b41bb85a606ea162c23708b6369479e8f3f1c223cbc3e584210d3206e479d8e9303ef122c2fb86731fae16320ddc6431f223e547138f7908421a640dd8ae7285a2bca0f7c8ab1e723d547f5869e83c713bc11b80c900360b343b481ef073a19f45748af903c612f4162821f03ee2bca0f1c0e703c650e2162c15b036a083446f86690f7d07de4b888dd1cde19841e982d31cd61ae41d68f3e83df08dc27780c9037e087ca82876915d22bcc50f851315f106fe1ed815b02ba4cac0cdc05f09bd006e27780c9059a1da411b9431062a06d410f8217043a0fbc32f801b02b201c414f809f033606fc0f78a29163a533458f41ef83de0d1c2d18845108e42f48858e6f2ada28b20dfcb0516162c245808aff03de1c7426381f683370044004819b19d6336454a8ccb1cde06943838559110a44c48698db91b360d3c8f8401b819208dc27782cd062a06d410e82c503ca087c3b483ef0cce17c410b859b01ce053c247847b091a12f423092890b7e06fc00d86b2836b13bc0ad80e703690b16277823701920b3418a82c5065a039c0da821f042e2bcc57b8ae7143e155ca16863723650cb627780c9059a0c543b481590d0e1b1c19684530d123f4a1a3cb230a2628aa196c087046e12f41d98400859b01240218158858b13bc06482cd08a6039c7e981590d0e1b1c33382c4862b15ec12f85eb0d8d0b362778237019206d410f827c836b0f6c697417f813e401a064c10b02fe17640e280c9036a08742b5856904120e4424785830ed20b320dac10b02fe1764064848f0cce17c42c2858909de08dc0da884f02bd094630983f2836b03240bf848f0bb217c427787a702bd05fe064858502fe09443b481b484a305149eb82d90cd2401c33c88d6836b05fc064858509de06d42458669279e401a0dac4ef02fe044c24a81b50f2e1a0c2d985b511c506d61f78679095d066e008800919d105fe06485850b12160c085810f046e004c0d480ef00a217dc80387a104a2092c46b8691042e066c8c7831502fe0d1c57b817f036a2c6451388d911aa2c6c1d0832c836b05fc0da8a2d14420d4c51441b582fe533458f81b527ee4a7a1a3cc1b16162c24511834703f50c5611b81df0d360c5498082d884a3042c0878237035201443d080c90b0a401c2fb80ef0b12218c37382d903c3460c25386570989032611b859b0192104c007850b03c206cc2bd8251046206a4077857908a2218c2fb82d926022f849a3820908960d8c1d8835084a30324209800f0af60784285811309de08dc2cd866904be12541ad85b30bd6051436382511a5515ee2f8825f0bb1104e2778237021e137c08587a100a2010c0d48495038a104c2bd815f043e08743b4867484a31d7c35840c98192044c08584ef0c6e1b1c3b482510caa1ac42d9860d0e1a1a9c2b988570dde1ba424a4857846e093429146a789de08c437784908cab042c08786550ca61a9a128c1130216043c11b859b0496094433c87a105b2142c0f082351fae4e6c35846b384fa0c3e5748af9143e1d4c578830f15d519d60a28209092615e41c882cd84fa0e747aa8e4d05a23ce2064c10b0bb2199c33a85f1021e13bc11b80c90d4e11dc16686b3109f010c343809304c61634373c33f28ba463a359c10f0d7e032408584ef0dce1a9c2b9847b0d651b9e2778565091e1ace0af82050b364ae415746a78b3644b4209c2370f42137c42740c9846e032445b93810812132c366906a819313bc42b85790bb208dc06486b30d0e18945018413097a039c0858158819313bc42b86e70af208dc2cd80c90a92152c25e80e7021605647e988e70d4e1d7635a86128d4f17642f8857d0af215a4333823708c20b12064c5d90be215e433a82370192104c35a8a02819313bc42b857d0af215d42b4859b0b7e) (ReplayFast.packedGroup 6 0x95e058803b0bee142428286ff067e0362124c0b104920cfc01d850523da120406c42498076142c827803b002614148f684e509d210dc29f81d30ca908cea5b821483b70ea406c4163807619a408f862b0bc902c60588505007647b42ba853f288a0ce4494930b03a6058c00985b1049608cc282803b23da08dc28481db0c4e13c20edc03b0a0a47b4125843503b508ce6d688d114a60d9c54b41db8aca15cc0ed80130a7a460c37841638162511419c803b0a0a24a498586690c72136a08fc5051b4a143c1d483b081c314ec27493a08163141401d91ed0aea02c42d880b38026103a058c03b00a214148f682370a1619a4058850f046636ec6da8d43090202ec3d081a305421e4a058c03b0dde0d1433480510a0a47b4285853b075211fc1d88da50bca18ac22180a1033100ee6d88dbb00760a6414b827f1ba23674304887f1a6d00ee24c81630496004c01d833f0a7a02c48c18bc88163105407084990076058c1258257016636ec00883bf1b9235dc6e285db0566134c6a185150492147405881251b9a353c08f84dd17a90ace6bb82e3056614ac6d287311a9d0ace69b88f31aed095e2ba84990076058c19f85650e9a08dc28483fd0c4e24a2059c16304ae369405982e91ba9095e0b182e51ba902ce11b80e1093200ec19f8163049602cc15982f10a7635b4220843d10ea1b0c9bb40b38a7a1c6415982f1125a02cc21d823f9b6236ec6a18d9d1bb2373413f83c4816736c46a18d9d1a6e376405982810705058e29e849900760cfc0b18718846708fc6d84163893200ec19f804d0a7a17ac835825e80b70a84341403b9b62126412b833b0642105411b850b0926187c6d28603123e016c281845902c610ec6af8dc91a9e37546e6803b0bb623e4232922f0fd1058e02d8237123e140c6af8dc91ba236ec6da8d4f1baa00ec2e8829911f2191427b87e90fca36743d587ef01c60c040db8011292d016e11b891f04660ba446f8687053e357c6e48dd11b6a353c6ce803b079e058c05a805b0935187e24c867501b1124e12b853b0e2e1102082c8f9025a015c08287ea84af376c6d88dc90c0610546af867b11da20643f282570926054c6bb4493846e142c29d843f087a1a1c22c4257846e141429d89e904ae10fc6e6891f0262353a12bc50513d219d412b82fb1aad095e6d28499046e141429d801305d2092c12b8dd50c3e23e42498d4f123e110233ac0e125ad19963098de688b3022422c461f97c60bf4670460381b21262269c7991a85126624c80430a7a134c050894904c1134e009853b0932474421e8d7702aa475a24cc53b08821c5c4a7853f03a6141433d86030c3d124e35d86231bcd0386070849309ca139c26984e90ae614ec29e85650cca12642f8867508821e9c1d880a1053e36942f288f70c2619543b386ac8ceb17c41d88da50bca194431587788ccb038424984e9090e19863fc850e89b752f43018a6e87c336941d8cd4305a236c2070c3b1129e15cc2b283e10932167c28285090762513426d82e51b4a124c272845b0a0a35046be8d871aaa02cc07043b189b615cc2b283e109320b94009849309ca139c274853f0e9e0ec40e8865487631414285853d0a7e066419f81d507621c6226dc5730aca0f8424c82370a1213c4009849309ca13a429d84db065a189c22044db892613a400984e5045615cc2b283e1093214242cf84e70a0a136ca268af5002200246748c83244a337a26dc0130456092c6d881bf837e136a1f0c45b082a08dc28585530cc202341718da505d237546e485db0cca219c40e83e1006234da332c6450cc91986009849309ca13a432ac22d1aed124e2b9853b0aca1244249843f087a1a1c174461f8eaa2a4c0088a26874b0e9472545f58b8e067c0b4832b05dd0a7679e88691eb105b622680bf02f605b40f5411b853a046a2d1c32b0b45171e1a585c705dd168e1a182ee80433ebc01084bc86bb0b242da85c506b916367ca8e27053a3de22c4c5f1009a097a161c6dd05aa03f636e86df01fa0b0a2c1c12501e5117e243952e86f702ec16342ef86f6117c2c182ef1689160e610876d184a2b948b8876f184507f646e81fc88c70e9c23144b5850612d22bcc3a70b19037e09280de849b09345744559a5fa0bb2296c031109112b636a84ac8a5705147cd43d384720f4a175d28305d508f611e86cf07e5144e06085f489ef0a0c29643b1854a13da17ac54307610b8617082f48a23331c0088b0e8a1f3694281cdb105a63752199c23b0b7a1714328833289d719a42bd8494861b0124021869284bb218c186825d092912b61c484b2894f36346ea82dd1b6111ce02580f286cb01741be426b84d60d9471581371cc10d9609894a6825721447638e69025a37f2093c1271c460d940958df2849b00444418af8826b093417a4127824e04d2230ce271c2a0b74701445d9d8a12b471d416d82da0d12225c0c10d920912209c009159d0fde32380b505750f4e05b80670f410f4602c87db27f50ece226839286cb0d944cb8e2286cb265c4434363902e14ba1abc67902b50d5637e8158866f0cdc2fe852a86a717a41fb43239ac635cc1918d6e86a3310c5a4917118810d1e36a873a81531054054432d839a08b218ac55f20210c3e20c85d50a3904be00a806d0a4504ae098812b1bd9049e0978126826b38c409c813481c3)) (q (ReplayFast.packedGroup 6 0x1b2c2f685c10dfa297a06bc22b08b9011e3a480d7008e19cc7de85cd07c61b2c15984f5059e1234247864d06b63e840b387a1059e13d400987130e2e2f443e192f502360ac43d840d78e923ef433984f5059e09f413182cd0b8617b42e087750d7e1ddc3b4871326e60b2417984df01b208c482d81af2572035c19442f38ce60b3c27a86d902ca05a482689a907160ee4154834109a6087c00490c315b90b262e185bf05910b362e185bf0e9217b413e85c1091e011c82f8fa102ce1e8438982c9a706132a13ec7490c9a199c39f8775075d098e3a48fbd0ce617b42e0847b059e123c27a86bf008e1ddc13183f308661b3437683d30339098e11c92970ab60c9212dc58714b6040c25584f484a30a7c29e8250846308ac603420f900239b20fdc3fd0dde3e2493c8f950092096c13a8f5b04623e3c13181fb028a053c73c87371c4a00c4107931b1255098e93c83fd1f2a3d6c16987f91e7d08c61fe92791f2a3d6c1698f3f0ff20ff40a98ede83f7012413185b506f60bca007c717001d05e60d887c303a5036637c86d90eee1dd43b4876f01b205e40fd88cd11422c244e18b1d05f6233a0fdc1fb04fa2b144e08b1f07461c74118427d84fa153c1e0427d98021c7457c41798eea1ddc11587690022278c0698e3b2a5e116c166827d02f22dac2368cea82f33e9c2a78845180242740bc427d8eee1dbc62040d98ede036457b80d90df21b643bb87750ed209f40fdcb05161607ec38e90b284fb03643b486d921862be206cc7770eea09f2026c66d0d8d003e31a8637074e003c34185c70bea011c36287690e2a36fc17684a701761e843e1804d27da067410c85cf036212e4913835d06860bb41bf8f0104f22102026c6210c5a02ec29886370d06171c02383a70bea1e8402682ef06560b241c383630cdd013605d83430cde14bc2c28817070e03f2007c7770c5a18dc170825f0e1e003c0268344801f18b41d386210c6e097c387800f009a040c02982d90ba20e1406c838706260fcc32d857f0d8a19a43b784950eea162a2e8c5b70cfe0b622dbc6370b3916c666f8cd70986313a2cfc7b72055041605a81048a7f20bc5d3451d8a5e067219bc5d10c8a0a6419b40e1807e02dc070451584520324116450f8452224218fc02f10d903de240804b01ed0c6e32885b684ab0c7c18d82bd04aa1e821b6c67906d9042618887a0820f041c00281088a131ea4a4b441388260572220c2a11e8e3d241a68f1082db1d1c3a4834502da110417c45039ca61e8c7ad44ff9dc23b1416f8e3a89b70ce4a0544cb8d7e1ad49d184ca89a72b6c0048bea87bb16141ee44998e6a1b9219ac3351e11124e12082971ad10d5e1ab86c688cb063c0c8445980861a3a128c53b0a120942220c45314b5104e33c86c6881f026c3ab421f987a002457441918322087a1fec0490bd6098a09ac13510c50b2600a801728d20b221e9c1670afd04d631d900681d703ac09a43cfa31e13fc41885228763030405b82d6818b03147f743839db63b8c6fd8edf1d8a14d47324341978e004456b433383a61a1c1a543279e920c9c7a342f1846e08ec17642b3890e173213dc0491029095e0ed834105dd09263fc87ae847f4aac0e9423388262f1a113d4a909a23332112c0bb01f5076e399939c837f38544198f4883573d5c70a8f5b109a3c420b1c6570c960bb208fce9f1d42119c71940e180ba1e82058c08b0f4100ee01d853d0162047c21c8163007602c4431850503b6038208fc0b10076038442d8da50a0a47b411b86690a1213c423f83a90a76110c4968609047d0386058803b0cd2004c028850523da15dc2ba85730a16159408f848101de038498581ab037e06641168d7f1aaa34946b58d71027206e414b89ae837f06ac01d850501c24c2c0588669023e0b8c8f6823701de004c2fb853f03aa08ac6d88d37044a18246f386b9037d06ae01d850501c24c2c0588669023e0b8c8f682370902004c02885f70eea36c469b81ab044b367414082ca8357142c1e986091bce1dac13d40e1807602c4334811f05c614148f682370a16154c07784810026116c2fb85770a7e254448f8061011a3f1407081ab045a08943ba8232835715dc2ba85730aca35fc6b28d491ad6360c6b8827f0a71047e01d80b10a0a47b42b9853d0aca552c2fc8497086e139408f8163a7161c6208fc0130a7e074c11340e18a7614f433240b181c200ec028850523da08dc2b9850b0aca058c058811f03560abc21b808f092e02ec3d041ab807602c4282930b0c72092426d40b181621cf401d85050bee142429e824b0dfe41aa0b1c0e101621cf401d850523da17dc11b850902c6092c0d584f082c700ec058873d0a7614f408f816311ee1d742f2424980761bbc6dd80e106721aa46ce40e1802600ec150829f00a214f407094bd177e5212070c505007647b429d82a1053e110c27280e1044f08b4282803b23da14ec22184e700a2142c0cc8d711a4a35540dc8a6e816302c438b80b1007614148f682370ae6142c124822704ae167c3e7855303461bcc9cf4257807614148f685730aca19a4070811f0ff21d2424b42278a76092422180b1007614148f685f7046e15cc284853d0aca095c33480e1053e047c3fc8333092e0fcc113861284af00ec282853b0492110c8f682370a16004c12b84590aa6023445387750ca9) (ReplayFast.packedGroup 6 0x3e2c7848ea310c60ce4a40403d80b2003c092807d0f2220fc01e8f950a5a250c22a8f8b1e12174c0288f991266520201ec1251eba0f44129400f801e18dc7ca400f801e0b843e08615007a39ec00782e105da02ec7ae80031c4e03ac026866d09e63e5c29a8f8b23be16d416340eb807a39ec0078f09005e3d7413a80db84ce464201ec00f04fa0b82007c00f01d63e52007c0db1c4e00f400782d91caa3d7413a8003024a18e415090091e4e3e2c3628f9102b2106c33c86951f2e257c3c440eb81b6389c01e800f05b23d740018615055e19c473d815909e640241b681ee81b700f400782d91caa3d740018125013e0a7c15290091e4e3e547c580db137a39ec33c814b0d8d036e0088ee10292055473d80db1f2100f60078e551eba00f4713829f054a3c9c7ca85e7010339ec0a48ee0807b092c177824f01d63d7413a8003024a00f418387f310ba07ec12e8f94807b03ac7ae8003024a3de412582ef049e09d41b7825d1f2a03b434c400f9eba09d4092800f049600f417787c11c4e3de41b78ee102a609747c887c71f29003e00787c11c4d003e040800f1f150206132825f0006049480484151f2a3d7413a83052a721fca007c03104be3e5420f82651eba09d40928081001e39ea132c25f1f2a000c00882651e4e3b840a98f91084209a49448aea84d340247ed88b684cb01c413282ae84bf3d7413a8003024a18e434382a12a6e389c7938f8b00b200c435c86c51f2e3e449fd841b0fb5094e35c8f96807b000c01e8f5d04ea0494183824b0fe60bbc3c682530c720a9415095371c4e3c9c7bc8f8b00b200c441242539eba049413a83070fe6217401e80e5049e01240018f950126389c0fdc61d01db105420f83f91f15024e3fe8ee0807b3d7417882750006049478482ed05c202ec0768f950bae07ec83e803d005e00e47c58e271d46054404d809f0126050c3fe954907b61a2c12f41fb81da3e5417682e101763d7400187df01f6003c713804b1cf619b40f7cf8b023714d47cb40ed85da0b847848f5d04ea000c09286310c72477c7c585e3007a41f43ef8e27001e39ec3628f9108360206182933d1255003e7ae82750006049400783070fe61f4c0408f0905c208bc9668f8b1c4e09cc7ca86392a6d02060078f5d024a09d418387f310ba0204009800325ae092c17780ed029205347138f9104ba046a076cf5d024a09d418387f310ba03ac00181ef04a63e2c07686c50d7a052c7ca8f971c4e107c25d40ed9caa3e440af8467054a331420c8f94810309f416c400f8006003c16c82ed00921d8a007cf5d04ea000c09286791f2e19c479387fb1c4e1f7c0a4814b05c20a941ab4003824a1dd42778f9100063c2436d80811c4e00bc00780ed04be06dc7ae82ed051a013435c81fb0c7209a413ec1451dc109a67cb80131baa375c73d924b00ae127c03d85110f121e3c20d879d107a1fd47c581070b5e0c142458479074618047c241fb89de000c78486db0102389c07682ed009a1ae47cb8f5d051a004c7c88ee1028a39ec925849f03532f140088ad281db000c170400f80060b840fa80031e120204713802f0db613bc7c881251eba0bb4007828d028a39ec02b804d0d723e5c24f81070f3e1e742d6878d0fde01ec182836f0481003e36d84ef05da003c209408180061f0417040038eea006c04081a91eba000c12f408180361dd422d812503f6389c04086691f164f5c341825f1f2a06dc2c68912810307ec713801b09de3e443ba845b024a09d47ae826904be06dc00180e71f16106c48980811f2a1e2435c82a1203a3e5c9fd8f2681cf13bc11b80ed01ce09f4aa9900684fb235c31c933508864eec0c4905684d307ec2778dd51bae0b649eb87b506da297c02886c711ae52c42c2826883f7006c3ba81fb0136097a0fdc04309de1f0427541a980361dd40d4824b03f609f47ca930b0b0a540412f427d803607ec7ae80ef05b206a42778775024a1854363827d1cf64c8469f8f2684fb0174060812304be0edc35541fb9eba03bc72a84ef1f2204947138a5f03f63e543638421266e1d6479341fb83f61ae4a5a8f971e4e133c9fd41fb85020a6c79394b51f29000e0db84ef1f22116c09282ef03f603bc3a88e5504ea026c713825d1f2a1084040878b0f1e1e543fa82ff0005097635c82a11f2e3de4793836112b507ee0db84ef08b60494377840f04ba3e2c9eb8e2704ea244c0fd425f80261a02118c04310fe0a7c2d9825e823724fc7ca40d78dc63e4a023c673008e0bac32887490d961ddc339804705d619442f687490b821b2c41a8d590d86035c20a8d53175e09f433980470e920bac32886cb0d861afc06b84151aa608c439b40d78ce6011c17586510e921b2c36185ed0b8220d46ac80d71aa62ebc08d827d8a321caa08dc0d7008e19cc17586510e921b2c35f92f3074a08c4158811b04c72b440088bc0846319cc02382eb0ca21d2436586c304c61bf40e2815b039a4ba206bc27d0462098c023867305d619443a486cb0d7e4bcc1d2811b01ad09f6339804705d619443a486cb0d8617b42e088351ab2146c28c8baf0e55035e339804705d619443a486cb0d7e1dd436c81710462035c13182b1068200248588ad484c719cc02382eb0ca21d243658775065a1172118c673008e0bac3288231013a4ba416342318ce6011c17586510e92)))) (q (q (q (ReplayFast.packedGroup 6 0x3d740008e271dc20154099812d1caa39ec05b804100d63c9c150803100ce3de47ca8f85077e17ec03e82e3056e3d043f78647093901f6005804100d63c9c1508f950002389c7ae8055025a39ec0998e55005e000c13d803908b63e2ca3385d5083e164a035c0011c4e3d7402a812d1cf63b840358013111e0372035cf85069e3de2020c013005e0b2a018c80b0e460b62000c013001600bc00180311e820b6402080b700d63c9c2ff8001054a3e5418b8f8b0baa0c54005803105b2010400180430ced00060358f27008201747ae80311e82191c16c800b008600bc00185070a66105421b8f951f16175400084f708b609ea035c00b046e00c416c804101c2000c6ea8dd7053e01ac071404180623d040058043005e000c73d80b500823c9c14f9311100e105421b8f951f1617545dc88590fca08c45ee40419cf63d747a08647005e002c2ff8b9110aa1f743f186870fce20fc7ca83f71ef20dd44b98f990cc651fa018c03100fa0104793407d80160b8c72a80431eba00bc0018dd51bae0a7c03080e32622201c20a84371f2a3e2c2ea8bb9107e1fdc3178e7b06fa01ae0d6898c8083002c01882e31caa3d7401785ff008239ec0948de4808300c401a901d0fde3d747bc802f0446403c7c240359ef200bc1a78bcf1f0a088c73d40318016010c7ae86871f2a00c414f8f791e4e00d473d834f069a3e147b6837f048900d6005849b0fc620fc4b98f990dae0ceca3f40319eba00bc00186eb139d00be7ae8275005e389c7bc829904fe3e541108f26805f01f47ae400b9e1200bc01a800b0062389c02e82e104ea14cc7ca82931ef1002e0358f2705c200bc00180a511de4e1c713800b00810296770802f040201ac7938ee1005e0ec417082ed006a37546eb80a5008219746cc8700814b004c71380a510bd01ae01782e105da00d40018537002601ac71380a5a59a135c206406b805e000c17680350a6e12a417085cb0d1a23c47c58013111e1d4c0048af50d8a485c7ca841f15d501061708f5d006a3c249fd906100d500e6240804b102900d67848f79006a0a2c7ae40359ef20bb401a80a51c4e00bc1518f27069e186201ac2ed1e1200d47518039005e02947138f7901d601747c880031f2a175c2fd94a305de1f543ec834b0f5a20fc30d841508323e2c02285f307f647541be850d036e05840c24035806a3e540528e27005e3de407582a31e4e0bbc0208f79005e036c19e947e81b701741d3819f01b500d601780a51c4e3de40758f090bae17ec6f08f090486091c01a82351ca903ae02e8f09094a0cbc1d38ea3008205a406dc37d01c20b5a052c07b1eb9024e00987c48103012c33b407b9f2204e402ac013007900be7848e7b05c23d7417680551c4e00bc14680811f22127c03d85270fe61fbc3e9883d0b564cb203dcf5d1cf602ec0528f91093e04b402b868d000601ec3c4879d020e07d44f386dd25fd020673d8f5d00aa389c0968f09051a00bc02b82e105da02ec0018081036e01ec3c587d100d603dc7c58f790bc6091c1978092814b3de400181b901271dfc75140818006004c770888f045901ae139822f1f2a07c47c540559eba0b847848081012601540308f2704ee2cb43ee87d100d608bc7c58ee103e2120421b949506323e547cc8ea3066a4baa035c03f00d5024e040859d05c200fc17680bb1eba0bc478480030f4205843628f95051e036c0528317036e3e2c393822f0fa21fc418080111dc2024c0e68ea281b70a3c2eb8003082a139c21b8bb90f7218447c5409380721f543d684a30305020673d8f5d1f221a3417082ed010250c400189e6810302ec049406b8006086201ec0030f8900de20a8d5280630a447bc400f8d060b8a001c013081a000c01e8031001e04f41e6400380063e2c01b8e270d8a3e5435e8f5d1f2e14d473d814d1dc100f60018f8b006e389c01880671cf600f43628f950d7a046c7ae403d806e00c40338f5d1f2239ec03680031c4e003c009803d0d723e5c439849f00fa06a201ece271f163e4420d8f95088a0a6c1314003810200c4007800301d60f32001c0371c4e02047ca8f5d053600f40188003024a0154033806d00d639ec07684f320123c24176802f01b6477c2da8015058d03b67138f951eba0a6c6eb8f9101da3c24176804d063d03b680491ed24323f9a075c59500790206018800f027a1b1401e804b1eba1ae47cb8f91006e389c0188239001e005c03382ad1cf6127c5cb807d852e3de201ec0370062003c03e803d1f2a52d40ac407d800613cc80482e0807b1854018800f007a39ec99b86c6807b00dc07f8158806f00dc0aa8ee0806f00dc0188061001e04f43634037806201840078be680633c9c0188e270f82000c79380311c4e00dc7c592f91f2a3d7414185fd001e049417086691bca020201bcf27006e3e540188e27001e000c7ae8283007a39ec0a181490296395416c83571f220c3c233801300222f0a01ec5d5075900de79380311c4e000c09280371e123d7417682e104ee1f7c5f2822e806f1b1479380311c4e04947ae80370f82395201bc6871f22119c01b86b91f2e001413f8f78800b4084181800527921fca018c03105023d72018c00f000600c401e841500fa3e2c80480eb1f2a10847c8859505c103ae00190092a6e0b8203ec1250a5a106c7ca86c51f2100c6018802f005a) (ReplayFast.packedGroup 6 0xa0e14b828b1c05088670e8efb051a3d220a1c1371d8a050c46f8eb105163b3a0a1cec5026e0c346fd81510b3a050c3638edf050634fc75d4143861a37ec2ce81370d723b8c0a1800f04423c2a0a1c0010c82054476e81431cca12bc76080ef20ea4be43f68edb0f0a1f32186cec5026e0c1e14b8ece860b11841ea841f1e050c0e4098f24844b0894176428785320a1c78843019eee3d241418f1883df3dd40f78e2285ff107c7ab42f3899a058216bcedd1db6106476f42cf9eb23d6c20c8f56830b1afc0c241879e223d7c59687dd0f52525c0c38f470cc64d12166c4f302c10b2e1ed858e85933e342338e56858f0bac6ac88350f750ade170937905d5023e04781608567146c38c42ad880e0582155c01b0bb10a8e0da83fa83d30dcc0f4853685373cec79e841b0832384479f86870d7e0bb2149c04310fe26342d9810304c108e658b80110471039e44580e685230dd42ac421b843616a2147c6c70cf20b62009c0130b610a16009851484b7004c12d4249802609220b9c01302e509f600983c883c3004c0f04277802618ca126c013049909ce00988fc84d3004c43c426780260e62132c0130739037600980dc84c7004c2dc425f80262ca212ec013274d040e009810284a7004c483424780263532115c013045508a60098228848b004c66a42438026334211cc01319b908ce0098cd88463004c54c422d80262c1a111c0130ef5039e0098c3681b3004c61f40cd80260ee2041cdff055604da026c6fd05d5011e0c585850322154c801401b803615ac2bb85710afa011c2468667009a1cac175404d808e199c2f7847f009a1bbc3348637098a08e435a86f90866401c204905d053e184a023c01b0eea011c3da82e109ce1bbc2fb805107f6004c17080cd0a2a13fa023c01b0ae215dc2b5877501060bb406c80e70026011a079c66d05d90366041801b01b203cc02681370172088c0b3841709261182111c2ed04460e1c12b422385da15c42bb856b01f903ce04182ed090219b41f740e783ca03f206cc01b017211ca041c0130cd21bbc00d848100961dd404183ef0b2212bc0a780e70a29020e05c80f2809b0bc42468394808f08a40f6401b809a020c00d847f0bde199c35f839501b2011a10ccdef1c2a38441e28e2881b31bbc11c86f90866401c118809f20b9011e00d804d008e086200dc013009a088c37782270206006c277847d08e215fc2fb86ef0d8a0b6432c82308037004c1118083009a1dd406c801b05b220dc33c83ee81b3004c11185f70dde020c02687750c6e036411c871908a2151c24b8585200e2b8411684fe844701341704083809a19a4041847f05c1020e0268669010608666ac82e1106a1eda041c04d0f7a19a4023c2eb0d120e24023404d891612341118219010601343348242809b123424082330bee17a402682ec84670864245848d0106088c11982438cba0bb2119c48d0432122c11184810dde15bc2ba82f10c6e1b1c7eb85790df210cc900860d116d0866111848d0902122c10c82370bee19a41198447080a20e42b7857507de3f5c9b982398c6e15e2119c2190bee19a437785bd0c4a08c606c8578845f004c61c4219891a012c10c4223891a088c25382278a0a00ec80342238026123423c848b0afe040c3778dbe843f004c8d0409d813a05820fdc563026d07d636686d5068907be14282971e25078e39b81c7888a05820dbc01306a102860508160835345cc0b0419f8ab604da0c2c6c30e6d060e0098899184d058643780131869052e31b824b056104f6009822c826f004c16541319eb2385420d8f568237107c72941078026087a01fc03f00860b82076c0131b0903ae009850e80fb0b7c3628f5b05c213cc8048f5700fa03b400880eb161903b6009807d05be1b147ad82e109e640247ab8cc501d7107c70a815509fd01f6170845b08d201f495d802481c706c481440e1835a06240e940b5802602d206dc01304563aa205ac2291d5102c60098ae8814b0294140829b1e5102967b382891e2501f623582df1ead011e12b80470b4501ee46f84ae80d750d40e3904c80ab0b7c000404183c623dc326864f164a0f842bf403d80023a4c1698e96806b3cbc1698f48804b00040128e508063394c16f8f5a805f0bac24382ec800b4c2ca8b92f880074d1c0584001802600f477080011f2e001444786bd0026000c116822b005707d41b5400b809203c433c82ec800b223c0008f971eba3e4409b8e55026239ec09c8e271dc215847c282f101c2004c0018dd51bae0cb4393822d04563de40fa918f077e0dac35c8f95053208cc050901b044e1c1434e86a10da60e7c1f94001805601047938f5d005600bc0008e270ff60ef401e400180560004002800b0d1a000c34386c713d900ae7ae800500023e440058003026e04c41868e550cee39ea002c0011f2200c472a8005026e3d72002c00b1baa375c0028e2700563c9c14f826c805700147138031005e3d7416c83030fe61e0401a4005806239540008f91005e002c01580411e4e3d741e88005082a106c22d90091f150106000802f00161a3400189cf073627b2018c00b1eba0b8c7a0864700023e44009802f0d1a00c471380411f2a1b1c2fd8055053e3c9c2af94a10fde216440483031f6a132430e405580261ec2020c00b005e0a9416540319eba01ec000c00b0006)) (q (ReplayFast.packedGroup 6 0x2c0128013090254ba01ac013008200b4018800700b6002c012809301b200e424080f7041e04b41824031808200943308012805b010401280930026040c6d983fd0dde0362003c0130082012400580252a5e1cb43fc8677090a3e8400080130016120402980250126083c096804108b601f41fe80351e221a0c01680070022110419d83dd268a355a016c339069a3d1a003c00100a601fc78880591e56191401e802d0082002c178801303e20ff42f581bf006207d419084571ebe2cb40c387dd06ea1ea43f38007057501fe0008053007a00b4020800b004a024c178801305a604b4786820f007209ec79d80d908b60ff42f5803103ea0c8422b881f1e8650cc9fd833b0fba1424796407d802603640d5404180160094049801305da03dc02080d900af1b142ce404185da004c020866d1ebe002c01280f71eae3bd405d84611b7e129c000952f01f21dfc24285131d2e39b402b807d05e60f5414a807f0ef901f6110800b00260094a97846105da02ec3bf8e9708b6000477a80f71eae0904197940f0fae20841f287172689010613c82a7026d002e012809300261774020952f0cee002ca0f8426809b37ec09c8ec48083004c01280930bba02dc0b080410e5a1572020c0250082024c00985dd016e04e439684608083024c2ee8013010204c2012c0250b3900c60008053007a06e401a4025804a006c009803b251200c2012c0410026009402686c70c7200ea026c01301e600940208013009a19a413a863904d61b1c0d1918c80a738541698e10809b078c94486828083167427784f3004b004c012804b20120892018c59d004b1dd4009803b004a13bc31b81e2804b0584009803b04ea000401286c50d7204c416e82d3053600c40208f871f1a3c0c32082a11e46172426084c718a10106009841b25ae1572018c2dd04ea380c1508177028a37ea012c01303c6051c0a986bd0705004e018801300020a34020804d02c200942ce93d700fa1b1408d8e4e804b01340b080410026000414680250262106c16f8e4e809b010402993cb0b3901060188041009a010400982e10cd200c40ac859d0c720a3a020c01305c2036c804401381a60bac0098091165602440b080d30082140c17980dd083e030a048c01300a700c4026c4f30b390106026801381a60bac018839502b2057c05680130d7e03543778489023e401c0648041017e080402981f30382524404880b500ca01a41c582631fd10326175866b02fe032417590070dde01445928395012205b20bfc2eb00a217c4592839500ca01a4151411f81aa034c05682eb0c7619a206ac0d3015a004c35f803102be056417580d5023e058437d8baf02fe088c833843f0ec216248f98268823f00c400980d301aa0584056877102be0f2c31d874905d60dc42c48333019208a2009c013015a1afc2e640d5853a04c406e841b018737bc1688e10802702b43c180d3053a030c00981610262035413a82190836037672782d11e75035600980ad01a60bac2f886bf0e8618f2009c0c3015a1e0c069829d05d600c420a80dd06e2162419085210e2e2ecc2b38c4f0592047c06a873d053a1dc443d80131eae393c79d82f70789037631d80ac818702b406982eb0cd2402431c859c815b00c40ac80d305d617c41f08b25072a078c02886ef01ba40248f6921920ba02b40cd822d0a4205ec17c80c304b508b606982eb0be203740f191ed20120f84592803102b2486405690c102be17342e0822d202e145c8c1422d817e0804091419b8ad21934223883a81bb078c06dc01b0b39034e018835501b6034c018819b090611fc274816101ba23dc11687bb1ba6372c20f8d38845b34dc6e4841f1ba1037601880db01ba066c41a822d044619442418d5903dd08b624182c68337036c2e692f70e960b1a06ec4ed0ee2173206dc0d300621b0c14140d380621bf40ac804d8d821672018c0930d2600c402680d3061e0e3444786fd164a3aa406e874701b60b1206ec093009a1a4c361888f071a1bf417585f11d520e540cd82230fc220e406e8760841704cc71d404d8b3a0b640188093071a1a4c26b8537045900c604980d3061e0e34349804d05b2087401884ff0cf203042d384f909fa088c38584990ec2082c8bd4031809a0b8416c80010126034c1c686930d8a08b4018853709ba0a5a116c28b0002034c34986c504d60a24018404d81260e34026809301a60c3c116830d0b990c3e6d881331a8508b604985f1071a08b4592830d0d0a1d2c80b9533111e036e10080da861b1b0c349429782c24024179841f0266393a116c0930d261b0c97b40d38d2638546f7828d05f6034c00086c30459036617d829701b10c16000846105a64efc7084297824a078ca97845f09ce00040b082dd05a60a5c18242ff89ce0582179ce1505fe3d6a14bc2970ff2384214bc7f91e7e107c79d428d9c2a0b7c6f7428b9c163c440998e428507056437e828e84d70abc09b41ef85861c920bbce0b1c52388c0bb8df4832f056c1358092821b043404941578d86088a0a1c157032e024a03dc07b180d00ee1458143029e04dc321868301de054c01d81ef0b3a039c3ba863505e6033a01dc28b0286053c09b8643050618243578103001e17ac178803b09c21ae46f3826c80771abc081803b04d90a2e0a18137029e0882141c8df044308841418d691c29) (ReplayFast.packedGroup 6 0x17dc11b840501560364125810300a2089c05c80f90af61dd407d802d01d202dc305812b0a460584051855302be53ca07cc0b90bee08dc20280ab01b215f42b4824b02060144113829d03520bd407c812b0a9a072c135429d8e5e1cd411140b981561cbc39a82ff0172088a055c57d0ad2092c02885f7046e061409b80ab0b3a1dd41f8829b00ee00ac71184810df2450c14040ab8bee01440c2859d049602ac14dc0ef03e200b2055d5530155078617e80b0801300240f040df8012037a126c0090499099e004826684cb002413242998012287a14bc00916350a560048af88527002458f428f80122bc2145c009157d05b608d816d03fd077e6268222833f093c170411980ca046209fc1690a39045e2ce80498b7e16cc1d38621016e077c305860d00921254170828b0036014403f819f030a161424b86970ada114c2a68523019a04fc1c740498b66188405b860f022e0aa42d9877513be188405b860f022e0e9c306860b0dd201fc02480ef01d2067c015828e833f08740bf814503ed045e08b819e85170a2c24a428f8a460a360af8edc80571324015428b90c60b82144c13d1db90a1e0f8859c850741ec0af4081a426073c0d6808081c7038c10782af0d8a066a140c13d036d02c600480b084ff04f4767427b86fe433a131c2ff0b39026604c8262839715240e5816084f31ab405b426b81460582131c08d0f410026447800884b702f438c4255813601ea112c09d0449083e0d8820e8493087405940098012033a122c5f10f4d0896099822480571344015422b81b205820d1c5f103460b92105c47f0bbd06de762820b1bf5065e2a4817e832b00640b4832a82cb1344067412b81ba1f0c0b0400586a6001203dc137001f3b14183859d1bf609d4007807b048a1afc17882ed0ee600fc2f5810302561ae435f811b0e2a18840548de70f8504ae122800f04ea01ec35f877302060bb42f5803f05b20bc435c811b0e2a1884a798de70f86029c115400f801e37ec0958ebb05023b12007c00f02563c2a079c0bb0bc1003e095800f1aca35ac13f8d70801f091413a804323a217ac08180f302ca53cc343800f078e16fc30286070f8607240db8254801f09d4122800f0086474408180f302ca53cc1b286c5032d0596122827501521c543e140f3848a47440818275001e010c2f580f3032e0d9412481650329092612291d1008609d400780f3032e0d94124816b04ab1c5c1a24249848a474408185eb032b091413a811b032904ae1228249048a182413a9023048a015c09542498c1209d443a412b825605720dfc1bf0b3909167628ecf05323b7a121c0ef03e208a404942418236167211dc2ff0d8e0aac0e3402d8f7a00b42ec41fb889e07ea119c061014d08c63e1854d014e04c20a5c14b0b3904360e0810d012108be0f981c6845b07cc2ce422b81ca1e82112c0ef012508862ec859c8433042c3d042178be60612107c0dd0a99083604e815c840703640bf41ff855a05820fdc2ad096d0496092952c814f0494053419b824a066a051c12501450476092811c81570494055415f824a08aa09ec1250279024e0af809282b7056c049415d82ba024a099c1330125025604a809283e70b34049409f813e024a044c0890125027604e809281df03bc04941f189de024a0f7c4ed0125070626c8092837f138c049414d829a024a0a9c153012505560aa809282a305440494087810e024a087c10f0125044608880928227044c049410b8216024a072c0e50125053e0a78092810b021404941b9842e024a0a4c149012506de11d825483570a7c14941a59bee071a061c59903dd01ee03d8ea8804308ec01040098012030a03fc56500fd068e10e831a814f1054053419b882a13ea0c3c41507e9061620a83fa82c3110c0b0417f887a05820bbc43f02c105b626e816082b310d40b04147886e05820a2c3e702c104e61f58160826713a40b04095812a0582098c42f02c1049e2168160823f10ac0b0411b8c6a058204fc09f02c103ee311816081f3189c0b040f788720582079c43b02c102260448160811b02340b040998132058206ec40b02c10366204816081ab0e9c1f94011848a004458940d3841a08c2064d0cb0aae06941b4878681870044280821d036d02f631d81608137026c04940b989ca058205bc6c70b3902b615781fa812f049c048c1590125020616c837d028501fe2b982270921016e028844d0b3d007e222816100b601fc00f8e1880ff10642108e1680b7111402d816080fb393c78182db1ead01660ff805880b73d9c70d841b1ec90166100820308010156198824280a7393c02a8f5680833d6c02a8e52807b0c0414383031eb500ee159927e807349dc38c403585620a5409b40318552067a016c01b175d000e04b8002803f3d8c20f8f6680273d2472581331c39002e5778011045d001e00980070016012c24683e90bde0ea4282801f01f60b9c05c80bd006200b42a38541081210b40cd86f70a2e1c62018c5cd0e86111c12d402d8026001c005848d2a5e0fa445b803a8017002c2ce402b8466004458a400b8016001c0c2835902c1002e003800b03c6009635f859c8017001c22f8012800f001c00980410092009433b4007806a00e40098041005a00c4003805b05e6058400580250126192401e84e709ca0924015813c807b0094a9780128073))) (q (q (ReplayFast.packedGroup 6 0x1614376920b00ca03540778553035a527c0e9815f054a166c8c780b700de0c72039c00510c6004c08b8051043a089c0a280a1017a51540ff81610d9a15040c691f3033a059c3b29435016e0b641b987691fc901a638a90730bb9019608b849708a20352009c00510c601448e78013000a218c2fb80510bbe02840348fd90e3201942a385a702c101a605081d703a6169c0e54013800a218c2fb80510bbe02848f6821d0166089c11b8069017a004c01c86d91fb2145c0e9920b034215142a581af035a072c3d0822302be12fc0a9830b018a0b6432f9019251a1d140ec8397110a223409090f903f216940e14039a0ee088a009c00510c617dc02885df017a01a405082ef00e6074c7ec80390e32151c0b081f302be041c03c832706c23874009812d0a5639c203cc3611efa3f640e94073835e072c0af81f280d3001443185f700a2177c032c0a1017a47ac38c8fd903ad018e00285f700a2218c1ec807101360a7c05085df00ca12fc23f80cf10e21554423880f00c6108c2018ec5000212d475d4065813602840b28edc80b7099c7b84005800a47b403285f700a2177c1258103044e03442c086f9026e09b4034815f035e016c38a803c80d300148f685f700a2177c03281930df20274120823e80cb02c4447824b026e0d9c13f8005043a17dc02885df111e092c073859d026e046c0f9876900ca0a4c06980c900e205b40b0823904e2130c0524065853202cc1d0870729b2033a002c88f0009017e11482690402042c1e7400580be0014142405f849601ea02dc719024e1532002c24b020601442fb8227046e019402d8069028e02740468005039a06240e4805f0aa608c42298073092d001611b805100ca016c034808d01ee02740a380050bee092c081822700f20ba42a980b7035a08c40e88085075501e602d806901ee051c03285f700a2092c11b859d0af6125c3da845108a602640b7833b0af1018e2128529085100162fb805100c6016c03285f7000a040c1138237028e06a409880f704361c140e6870d00f207d427883f30ca602da03cc103046e1c4c1a286d309e20fcc228857f092e03a44d5405b911e016c2ce40698bee0144031d5530309016e03285f700a2092c0818227046e15ec03c8063030a016c07085530f42031416c406380f2092c028857b000a040c113823705fe018c35c806902c20b642a480dd01de1d940ea808580b2057a03cc0510bee0a6c042818500c6087403c408583260a0c0eb40798afa092c028857b00ca17dc0028103044e08dc329875b068e4dcc39d816f22861b440c282ff041e154c3de406985c61f2404b4065800a11f424584890b0a167403282d90d264c2c05b87c910a501962fb8051030a027416c80970f92018e08d823a80bf53cc03140058b3a017c9a3824b00a215ec002806301d20af416c40638bee014411b87a10362075404c9563030900163ba824b00a215ec02f93470bee00140518103044e08dc0af81e50eca0b6415f82bd0f42018c23e93c480c7040c11b8063098a1f0a031c0630412025a031c1af03ca3fcc0e9405f800a092c09b859d0eea009e09e800e800b092c0028027029201ea013c02701de092c028800500be15ec16c82bd03e21dd405182370126018c3d0826917c1018e013800500be1dd40878242804f092c05180ef000a017c3ba81f100a215ec16c8027057e1ed408185f7044e08dc04e9347044a0df40dc806920e6058420880fb07e61b4c12f402780a217dc11b81850b0a018c9a3819306ca009c0e9406380c6024c134822917c20814087855080c7017405440058146092c08180510bee089c11b8137000a04cc23e847103de02ac0c2857f03ca113402d82291bf601e414c405b83623f1a002c0ef049601440ad8091000a15ec3ba87b500b60a1202fc00501de028c08180510bee089c11b805f00ca018c22687b520e601ce31f84c480c7028c0028065268e17dc02880ef0206089c11b87b705b20afc1be8063082241ca032d3470bee014411b813308fa05340c280270326073a02fc24b026e017c0a6800e80bf03bc051810300a217dc113823700be15ac0f3844d0f6a009c034863f098a153202fc0050146040c0288227046e1edc02f806300ca0e441d9831104320332032c0ef057a0df40498be1050a08240be4063820617dc1138237021e0194088825d057e09e430384b080bf03bc05181030bee089c11b805f00ca01a403182bf08221532031c103044e1edc16c405f8206089c05187b7000a03bc02882d901de0af41be809306222f84039817d04d100161258137000a0524007405b81de028c08180510bee089c11b809d268e02140c280af0f42018c2c280c705a9001608182270146016c12580ef015602e43db800500a208dc02f8063057a02dc3d0875f17c1018e1d994390211017e081822700a217dc11b808900be018c0c28585037615fa05cc0ef00a217dc11b81e5089a1ed4044805f00c6021431f818502b610447f482288157055403d405b849604dc02d8155001d016e02d810300a217dc11b80ab089a017c03180b88157092c0778103000a08dc11380510146016c2c280ab0f6e09e205cc0ef046e1ed431f81b48157070489f844f200a113202dc0ef0146040c02885f7044e08dc0c2930b02660224226805b04f21354aad82228147028c14d859c8147) (ReplayFast.packedGroup 6 0x5c00d815f035e236c0298215072e0114343888f0082007417f841d019e22bc05840298dba166c07e82c3238607942258028808b0874017871f05c220d424186510186223c0ab402d805a00bc38f845c805b011401686c309fd011600e85830176121c257402d89fe068c754401d850e1674280804b072a00743ba802d008e014400d849500ba001c022805b00861164122809b010e0a140ad810b0dfa1e840b981dd09b60ecc1dd405d8096011c00d945880b7012c023801b092a01443ba8395003a001c0228043048a016c04d828502b5016e02e814902164a843d04051803a012c3ba804700361254a2c8045000e091404d8229016a1bf40ad40478bb2011a00ec04b003a00ee110804680670874111401d809616743ba801b092a014435f82eb007608bc0cb81c50d121b7437e80330112027400e85850332016c114815a80b715441bf825680a31674025801b28b200ec117809f09d5012e077804b029e001a025c04b01de1674028815d0d0e1afc0f6405181de08d4003404b8b3a03bc00d8007029e0144025800680a30b5c04f404f813a05da026cd5728a60a5a023c0470929012e0a7807a808b4b8403e841925e500ee04a8139038d00e63e18124806f12f408c402185da0dfc2ac401980ce020a006c00500690026004800502b2051c01a4009800a0034010815305c200ec027813b00120014006802102a60062010c04d009e0084447800d050604f2014c59b05aa4702010c0450099006636182e0801b0014006801900760bb200cc00d000a012c175400d80720014006801900a200a42f981870df21bb43b4802106fe0e2413d824d1db100a600280390b8d0066002813b0032012c01c800500130b842f780091096061a010c1db05de1be41a44019800a223c01c800d0042006402d82ee8033076c1909313003100860108029062205ac17781d101d500a601482ef006e0d22010c02106fe463a006c05f00960034002937505c1017e00680050276354202dc03706950036006803b000a013407282e08073013c01d8039009e0144887803b000a0b840a8803480a3001409d404d807600e6002813b0071011e00282e0807717bc105403985c20bb402580f2806f1be410b40178182004e02e811c8013177c02582b6800b223c00480370026001409e804d051100160098037001214040028863043a088c00b83ef0c6e0abc307803900a217dc07785df02c201b48c6403985020b64049809717be044c1144017800a218c10e8501044618dc02885f7001200dc0098227046e0ba42ec8617076a0a0404980970bbe00ec2bc805f045608f2004c0050026012411b8227000a218c009803700a200e438b80470e2600241578017025e166c3d092b9040e045402d40178b36005c0d992b88093002476740478012011a01cc013000a00241778051007208a41af94b320863b2a01cc0510026001410e8863044e166c024822306161c2c38c91cf017a11f423889a1007101262cd8037002600140048e1d043a02cc177886304ea089c36286bd055e1c642a58f771e923df47bd86e11fea20fc3fb85270dea39c201cc0510bee177c8808184806f00140098037264e002401c404784523b3a01cc27f050d00de0028013006e00247ba4037800a004c004801304fe17dc0028863053e0a9413a8051046e027c04385df030a16142ce80ef08b61764a15804905b202dc24b84530f42000478c8f490a7239c40a4812325421d7c5ef4013800a087443180510bee089c11b8013111e011c23f848108fa00e4034806300de04cc04d8185006e0b64376920b03a615140d687a1018a0af418584b280c700e4002888f00c607541eb81d680df218c238847d090211fc2fb8051043a089c0af81af00de00dc827811f02ce077a037c15f035e08dc90581d300ca0164050830b0d9a0b640cd8211096501a601c800510c6004c023847108fa120423f888f0bee014410e8227046e07c417f876905b2061401b920b00d2057c03281af00b212b408087110aa101a601c804700260bfc01b800510c6120423f888f00a2018c040406582be166c02c857e807300144318013008e11f4240847f111e17dc0288227046e00e40f882ff0c6e0b640c287190af244042a182bf0582069c23281cd00c900e600288630026011c238847d090211fc447821d00a217dc1138237007218a409a91d105b244040c582230e2a091c18580c50afe119403281b9021a07ac18482d516c6486a032c15f04020e32023c06f000a218c02380a1017a096c2a38160808f00144318013010a01bc44785f700a208741138237030a161488080470116063c03980790b8a019407780690c6e50d403385dc80d301a401c40798bee089c11b84c520e601e2042c06f111e004c00285f700a208744318227046e0ba42ec863f091211dc04281852202131401c91d1048e088c04b9073061605ec2bf4085898a096a037c5f700a2001410e8863044e08dc03782e9010a061409a880528aa02840b086cd012e15048f9817b0b3d0216009806f08ee122431f85d905d2223c0288005043a218c11382370a361bb490588b90446094c185857f0122026c0428062812308dc0e980970d260abc0d781ad017e04349984079812e177407740738b3615b40af80ef092d01be0028013022e223c43180510bee08dc0398185006e)) (q (ReplayFast.packedGroup 6 0x478200ac0110986210c422882b104e46547e583ff07b2013a009c4c30892003400a8555174e004442188451006434c4138013003211bc00b8151003a006c0d794eb0426017c0ec839704921c84a5c83791a6a04146d7401d802a2e9c4218fa50529006e13980b1043a4ce40594019801a032c00bc2550285004e2aa815b0196004a00ac00d045a0832009cba7108e203c4228827108620ac26684490022128423780ff0d1a197c0ae8075016d004629f8022801b02c400982990002001c0dc8501049a033400c800d002208e40df8015099a3e0a006c1b90516001c28081b9049a08740598019002e07f400392c70aaa003200bc0010372001c13e8055002e4b1a00cc001052a039c26185a5249a0a2a006c09d0482003400140178aaa005604e807c8013087405990cb1086434c0044013800e087405990cb1086434c2808009a6720a52003c88f019d001604f807c8007090403c400180060024000803a8007223c0048003003a001c015800501d2004c11082f101e2140400a8027027a04dc047855307b6037c7324015802602840468099026e06b40f0802d059610040e6803f02e60ad41774007800a0004003807b002a04dc43a803c802b0014001801d002a0594050401580020024110801500b6165c00282f101d203c400e80170e26006403681fb0a7600e200cc597006e247c43540178012001c0378578800b001c004800d0006001c000801d02ca071a001c001000e002400e828d002e000c01a80051c46007c09681a504123b72001c001000e00241108015002e1d7c07480f105e2007414684bd0512000c0b1802104ae07343528031266e087a001c01700020074004828d044203c400a875f0086014400282e30702011400183391d7a04fa001c009000a000400e828d04420a2407480f105e212f446081d100020074004828d0442001c07480f105e212f400b80150ebe0874021805105c600141c0804528ba01fc0d580b30196082438c854702fe000c09b837705de035c147401780020074004828d04420a2400b800901d203c417884bd002a001c00c806700a2006c17186a5266e00c200dc0090002011c176800507010066000806b1f05005e00480e901e2088417884bd002a01743ad8017001203a4003801d00ce01440238013023a0b8c00c4017802a014c02e80090442001c0008291000a05d40f1885f0f6500560008007016e0884004c0070002036c00a81c7001202840468137040609bc01e40098012223c00e813d1d89005606d800700020b3c004c0410039001e4478001003a001c2cd85b70096090409b807700123d64268802b04ee01a470a8db1004a472400a400983c20072003c88f003a057c00785b7026d000600e8001026e098c03b81e11c2a007400b800701e2000409b826300ae00ca001c07703c2017c0a080670f4a00fc1cb8811288500064478017000e121c07482f1000600bc000800903ae11941f692d28013001c00b80f1090e0bc4074801d02be12f4000802f00060bbc131821d016611d424289530b6e14040e9817100122864032871b216a0132004c2af002e001c078848705e203a425e81d3001214bc0c88713025d00060178017000e000c24382f1043a11d424280f101d2002400e808b0f42142c000815f039a019428f918f061616dc25686d505da5154127807100c500060178017000e03a424380f1000600a410e82f101161e84177801b054a0b8c14f8ec500023b0475d8edf066e3b3a00dc50b032a22440b483230e26006a017c003003a04f40244003800e092c0408017000e007400180f10496098c092806100ae0aa2001c007049600bc0818017090e0bc424280f101d20074041815f010a000c04587a100b2142c0394085800e052a041c00704960204003801701d203c424382f1011653cc3d0408180ae0ac2004c007001101f60b6859c80f7277c2ce4079845e1672001c003030501ce1ba81a680e30dd41ef406f873e1672036c1810b3901ae1ba826480d306f42ce4067a382060a031c4630305017e995818280bb1a8c2ce405b8d3a1672029c69b0b3901460f28182809718b42ce40478722060a022c3930305010e1ba83ba805b03b40074017803a167417f8007005a16ec0cf813700ee135c02181e105b2005c70a4043800e00b42dd82e1000e00b4127813704b217ac00e859d05fe0e34019c233007900b6014802d000e00742ce85d905b206dc00b8e651d8a04a471d402d911e14040168032807f041c0af402d8ede001c2ec82d90d8a002446d84d70a020074447815f027a00b4386870906120eec3d9801703d202b2016c88f003a001c2ec82d900120ae426b815f0b3600b40609073023900b6447801d027a001c2ec82e10d8a0bfc26b815f035e166c004854d005a00fc02181cd086223040fb40438a9a074c071806b0a4900fe003888f003a04f40af859b035e0bfc2ec86c505c200b4130803f071900b600e881b0e32092c19f81d302f2029a014c4d70b39006e0d6949f031615340fb8430802b1f0c0534007800e01140218237003a01044478071097e00b40af813d035e006c01480cb0b0608d400a8401072e050405887a510220f0a020c2fb016100a62ce86c305b1006e00e80450d0e223c0af813d035e167400d8483048a19442f886b704a200a200dc01d111e04f438f859d09ae) (q (ReplayFast.packedGroup 1 0x39c00181bf001a003c76e8137099a0012001c00b0162000c00482988007130c006801301fe0044116809d0126032c00a85a10a5246544168003104e) (ReplayFast.packedGroup 0 0xb1000e000410e80b30006140407380f50529000e28080070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29450 : (runProg 6 (evenMask 217) (s29450,get4 s29450 0) p29450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h46 h56 h64 h78 h87 h88 h92 h94 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z752,Z4858,Z752,Z752⟩,⟨(R u43 Z1789 43),Z5437,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z6781 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z166,Z3866,Z166,Z166⟩,⟨Z995,Z4989,Z995,Z995⟩,⟨Z1982,Z5611,Z1982,Z1982⟩,⟨Z2781,Z7158,Z2781,Z2781⟩⟩,⟨⟨Z309,Z4274,Z309,Z309⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5150 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5819 u56 56),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2999,(R (R Z7453 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4620,Z478,Z478⟩,⟨Z1505,Z5301,Z1505,Z1505⟩,⟨(R u109 Z2356 109),(R Z6272 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,(R Z7756 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,(R Z4908 u78 78),Z820,Z820⟩,⟨Z1856,(R (R (R Z5517 u23 23) u56 56) u87 87),Z1856,Z1856⟩,⟨(R u124 Z2659 124),(R (R Z6849 u30 30) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z187,Z3984,Z187,Z187⟩,⟨Z1019,Z5028,Z1019,Z1019⟩,⟨Z2017,Z5646,Z2017,Z2017⟩,⟨Z2819,(R (R Z7259 u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4381 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1307,(R (R Z5188 u56 56) u78 78),Z1307,Z1307⟩,⟨(R Z2204 u108 108),(R Z5871 u56 56),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u45 Z3115 45),(R (R Z7531 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u27 Z1579 27),(R (R Z5339 u23 23) u87 87),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6382,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,(R (R Z4938 u23 23) u87 87),Z904,Z904⟩,⟨(R Z1887 u108 108),(R (R Z5549 u23 23) u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1078,(R Z5065 u78 78),Z1078,Z1078⟩,⟨Z2050,(R Z5749 u56 56),Z2050,Z2050⟩,⟨Z2878,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4418 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5218 u56 56),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2235 107),(R Z6038 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7601 u30 30) u94 94),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4763 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5373,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6554 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R (R Z4966 u23 23) u87 87),Z933,Z933⟩,⟨Z1950,(R (R (R Z5573 u23 23) u56 56) u87 87),Z1950,Z1950⟩,⟨Z2752,(R (R Z7056 u16 16) u88 88),Z2752,Z2752⟩⟩,⟨⟨Z272,(R (R Z4174 u56 56) u78 78),Z272,Z272⟩,⟨Z1114,(R Z5089 u78 78),Z1114,Z1114⟩,⟨Z2084,(R Z5775 u56 56),Z2084,Z2084⟩,⟨Z2964,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2964,Z2964⟩⟩,⟨⟨Z406,Z4568,Z406,Z406⟩,⟨(R u27 Z1414 27),Z5246,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6220,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3263,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4813 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5402,Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6640,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z4878,Z758,Z758⟩,⟨(R u107 Z1818 107),Z5482,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z6796 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z174,Z3875,Z174,Z174⟩,⟨Z999,Z5006,Z999,Z999⟩,⟨Z1986,Z5619,Z1986,Z1986⟩,⟨Z2785,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z325 u23 23),Z4294,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1254,(R Z5155 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5834 u56 56),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7457 u30 30) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z488,Z4642,Z488,Z488⟩,⟨Z1510,(R Z5308 u56 56),Z1510,Z1510⟩,⟨(R u109 Z2363 109),Z6306,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,(R (R Z7777 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R Z826 u78 78),(R Z4916 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,(R (R Z5533 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u124 Z2663 124),(R (R Z6853 u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z191,Z4042,Z191,Z191⟩,⟨(R (R Z1037 u88 88) u92 92),Z5041,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2026,Z5709,Z2026,Z2026⟩,⟨(R Z2835 u87 87),(R Z7294 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z356,(R (R Z4388 u23 23) u87 87),Z356,Z356⟩,⟨Z1315,Z5197,Z1315,Z1315⟩,⟨(R u43 Z2212 43),Z5972,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3134 109),Z7552,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4720 u56 56),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1588,Z5346,Z1588,Z1588⟩,⟨(R Z2483 u108 108),Z6424,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z4943,Z908,Z908⟩,⟨(R u45 Z1892 45),(R (R (R Z5555 u23 23) u56 56) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2700 49),(R Z6976 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z244,(R (R (R Z4134 u23 23) u78 78) u87 87),Z244,Z244⟩,⟨Z1093,(R Z5071 u78 78),Z1093,Z1093⟩,⟨Z2056,Z5755,Z2056,Z2056⟩,⟨(R u49 Z2902 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z384,Z4432,Z384,Z384⟩,⟨(R Z1358 u94 94),(R (R Z5225 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6106 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3195 128),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z593,Z4779,Z593,Z593⟩,⟨(R u128 Z1661 128),(R Z5378 u56 56),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2517 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,(R (R Z4971 u23 23) u87 87),Z972,Z972⟩,⟨Z1959,(R (R Z5579 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2764,(R Z7062 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z283,Z4192,Z283,Z283⟩,⟨Z1140,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨Z2088,Z5781,Z2088,Z2088⟩,⟨(R Z2972 u60 60),(R Z7399 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4576 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1419 27),Z5271,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2316 109),(R Z6244 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4820 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,(R Z5408 u56 56),Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z6713,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,Z4888,Z774,Z774⟩,⟨(R u107 Z1830 107),(R Z5495 u56 56),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z3880,Z178,Z178⟩,⟨Z1003,Z5011,Z1003,Z1003⟩,⟨Z1990,Z5627,Z1990,Z1990⟩,⟨Z2804,(R Z7217 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z333,Z4308,Z333,Z333⟩,⟨Z1286,(R Z5165 u78 78),Z1286,Z1286⟩,⟨(R Z2176 u46 46),(R Z5849 u56 56),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u107 Z3042 107),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z500,Z4674,Z500,Z500⟩,⟨(R Z1516 u94 94),(R (R Z5329 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6332,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,(R (R Z7783 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4923 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,(R (R Z5540 u23 23) u87 87),Z1870,Z1870⟩,⟨Z2667,Z6895,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5046,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2038,Z5730,Z2038,Z2038⟩,⟨(R Z2839 u87 87),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,(R (R Z4402 u23 23) u87 87),Z363,Z363⟩,⟨Z1322,Z5202,Z1322,Z1322⟩,⟨(R u43 Z2218 43),(R Z5990 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3143 109),(R Z7590 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4737 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1614,Z5351,Z1614,Z1614⟩,⟨(R u49 Z2505 49),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,(R Z4948 u56 56),Z923,Z923⟩,⟨(R u109 Z1924 109),(R (R Z5561 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z258,(R Z4152 u78 78),Z258,Z258⟩,⟨Z1098,(R Z5079 u78 78),Z1098,Z1098⟩,⟨Z2067,Z5761,Z2067,Z2067⟩,⟨(R u113 Z2930 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z392,Z4468,Z392,Z392⟩,⟨(R u27 Z1366 27),(R (R Z5233 u23 23) u87 87),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2244 43),(R (R Z6136 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3232 u64 64),(R (R Z7648 u88 88) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4786,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5391,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R Z986 u91 91),(R (R Z4977 u23 23) u87 87),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1970,(R (R Z5586 u23 23) u87 87),Z1970,Z1970⟩,⟨Z2772,(R (R (R Z7128 u30 30) u92 92) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2093,Z5795,Z2093,Z2093⟩,⟨(R u124 Z2984 124),(R (R Z7414 u30 30) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R (R Z6254 u16 16) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z4825 u23 23) u87 87),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1774,(R (R Z5421 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z6732 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,(R Z4899 u56 56),Z809,Z809⟩,⟨Z1849,(R (R Z5510 u23 23) u87 87),Z1849,Z1849⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6823 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1007,Z5020,Z1007,Z1007⟩,⟨Z1994,Z5638,Z1994,Z1994⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7239 u30 30) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4352,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1302 u91 91),(R Z5178 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2200,Z5856,Z2200,Z2200⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4686,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1573 27),(R (R Z5334 u23 23) u87 87),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6362 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,(R (R Z7792 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R (R Z5544 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2673,(R (R Z6920 u16 16) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1067,(R Z5052 u56 56),Z1067,Z1067⟩,⟨Z2046,Z5742,Z2046,Z2046⟩,⟨(R u128 Z2871 128),(R (R Z7310 u16 16) u92 92),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z372,(R (R (R Z4407 u23 23) u56 56) u87 87),Z372,Z372⟩,⟨Z1341,Z5207,Z1341,Z1341⟩,⟨(R u43 Z2225 43),(R (R Z5996 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),(R (R Z7597 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z579,Z4749,Z579,Z579⟩,⟨(R (R Z1623 u87 87) u91 91),Z5368,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),(R (R (R Z6533 u30 30) u92 92) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,Z4953,Z928,Z928⟩,⟨Z1939,(R (R Z5566 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z268,(R Z4167 u78 78),Z268,Z268⟩,⟨Z1105,(R (R Z5084 u56 56) u78 78),Z1105,Z1105⟩,⟨Z2079,Z5769,Z2079,Z2079⟩,⟨Z2946,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z402 u88 88),Z4550,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1377 27),Z5241,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u43 Z2251 43),Z6184,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3238 128),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z618,Z4794,Z618,Z618⟩,⟨Z1731,Z5396,Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R Z6590 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3845,Z161,Z161⟩,⟨Z991,Z4982,Z991,Z991⟩,⟨Z1976,Z5606,Z1976,Z1976⟩,⟨Z2777,(R (R Z7140 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z297 u78 78),Z4252,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1213,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1213,Z1213⟩,⟨Z2099,Z5806,Z2099,Z2099⟩,⟨(R u124 Z2988 124),(R (R Z7435 u30 30) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,(R Z4608 u56 56),Z471,Z471⟩,⟨(R Z1490 u30 30),Z5290,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2325 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4834 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R (R Z5429 u23 23) u87 87),Z1780,Z1780⟩,⟨Z2575,(R (R Z6767 u16 16) u88 88),Z2575,Z2575⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,(R Z4864 u56 56),Z753,Z753⟩,⟨(R u43 Z1793 43),Z5438,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z167,Z3868,Z167,Z167⟩,⟨Z996,Z4990,Z996,Z996⟩,⟨Z1983,Z5612,Z1983,Z1983⟩,⟨Z2782,(R Z7173 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z318,Z4280,Z318,Z318⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5151 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5828 u56 56),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3011 43),(R (R Z7454 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z480,Z4624,Z480,Z480⟩,⟨Z1506,Z5302,Z1506,Z1506⟩,⟨(R u109 Z2357 109),(R Z6278 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,(R (R Z7770 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,(R Z4911 u78 78),Z821,Z821⟩,⟨Z1859,(R (R Z5519 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2660,(R (R Z6850 u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z188,(R (R Z3996 u23 23) u87 87),Z188,Z188⟩,⟨Z1025,Z5034,Z1025,Z1025⟩,⟨Z2018,(R Z5648 u56 56),Z2018,Z2018⟩,⟨Z2821,(R (R Z7261 u30 30) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4382 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1309,(R Z5192 u78 78),Z1309,Z1309⟩,⟨(R Z2205 u108 108),Z5962,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u45 Z3117 45),(R (R Z7532 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4708,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,Z5342,Z1582,Z1582⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6388,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z905,Z4939,Z905,Z905⟩,⟨(R Z1888 u108 108),(R (R Z5550 u23 23) u87 87),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2687 49),(R (R Z6950 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1089 u87 87),(R Z5067 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2051,Z5752,Z2051,Z2051⟩,⟨(R u128 Z2880 128),(R Z7328 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z380,(R (R Z4420 u23 23) u87 87),Z380,Z380⟩,⟨(R (R Z1355 u92 92) u94 94),Z5221,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z6066 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7602 u30 30) u94 94),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4766 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5374,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6558 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R (R Z4968 u23 23) u87 87),Z934,Z934⟩,⟨Z1953,(R (R Z5575 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2754,(R (R Z7058 u16 16) u92 92),Z2754,Z2754⟩⟩,⟨⟨Z273,(R (R Z4176 u56 56) u78 78),Z273,Z273⟩,⟨Z1127,(R (R Z5098 u56 56) u78 78),Z1127,Z1127⟩,⟨Z2085,Z5777,Z2085,Z2085⟩,⟨Z2965,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4570,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1415 27),(R Z5264 u56 56),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2313 109),(R Z6236 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7667 u88 88),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4816 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R Z5404 u56 56),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,(R Z4879 u56 56),Z767,Z767⟩,⟨(R u107 Z1819 107),(R Z5484 u56 56),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z175,Z3876,Z175,Z175⟩,⟨Z1000,Z5007,Z1000,Z1000⟩,⟨Z1987,Z5620,Z1987,Z1987⟩,⟨Z2786,(R Z7186 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z328,Z4296,Z328,Z328⟩,⟨(R u27 Z1255 27),(R Z5156 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5837,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7459 u30 30) u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z489,Z4646,Z489,Z489⟩,⟨(R Z1513 u94 94),(R Z5309 u56 56),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2381 u78 78),(R Z6312 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3352,(R (R Z7778 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z827 u78 78),(R Z4919 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1864,(R (R Z5536 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2664,(R Z6885 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z192,Z4044,Z192,Z192⟩,⟨(R Z1038 u88 88),Z5042,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2029,Z5710,Z2029,Z2029⟩,⟨(R Z2836 u87 87),(R (R Z7295 u16 16) u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z357,(R (R Z4392 u23 23) u87 87),Z357,Z357⟩,⟨Z1316,Z5198,Z1316,Z1316⟩,⟨(R u43 Z2213 43),Z5974,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3137 109),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4732,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1591 27),Z5347,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,Z4945,Z920,Z920⟩,⟨(R u45 Z1904 45),(R (R Z5557 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,(R (R (R Z4136 u23 23) u78 78) u87 87),Z247,Z247⟩,⟨(R Z1094 u87 87),(R Z5072 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2058,Z5756,Z2058,Z2058⟩,⟨Z2916,(R (R Z7343 u16 16) u92 92),Z2916,Z2916⟩⟩,⟨⟨Z386,Z4452,Z386,Z386⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5229 u23 23) u87 87),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),(R Z6108 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3198 128),(R (R Z7645 u88 88) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z596,Z4782,Z596,Z596⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5381,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z6576 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R Z4973 u23 23) u87 87),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1962,(R (R Z5580 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2768,(R (R Z7098 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z285,(R (R Z4200 u23 23) u87 87),Z285,Z285⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2089,Z5782,Z2089,Z2089⟩,⟨(R u124 Z2973 124),(R Z7401 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4582,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1421 27),Z5272,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2317 109),(R (R Z6246 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7697 u30 30) u94 94),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4821 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6715 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z4894 u56 56),Z775,Z775⟩,⟨Z1833,(R Z5499 u56 56),Z1833,Z1833⟩,⟨Z2626,(R (R Z6819 u88 88) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z1004,Z5015,Z1004,Z1004⟩,⟨Z1991,Z5630,Z1991,Z1991⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7218 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z335,Z4312,Z335,Z335⟩,⟨Z1287,(R Z5171 u78 78),Z1287,Z1287⟩,⟨(R Z2177 u46 46),Z5852,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7506 u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z501,Z4675,Z501,Z501⟩,⟨(R Z1517 u94 94),(R (R Z5330 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6334,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3372,(R (R Z7785 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4924,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,(R (R Z5541 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u124 Z2669 124),(R (R Z6908 u30 30) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4056,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z5047 u56 56),Z1042,Z1042⟩,⟨Z2041,Z5731,Z2041,Z2041⟩,⟨Z2867,(R Z7302 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z365,(R (R Z4404 u23 23) u87 87),Z365,Z365⟩,⟨Z1323,Z5203,Z1323,Z1323⟩,⟨(R u43 Z2221 43),(R Z5992 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3145 109),(R Z7591 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4738,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1620 u87 87) u91 91),Z5363,(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R u113 Z2506 113),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3433⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,⟨Z924,Z4950,Z924,Z924⟩,⟨(R u109 Z1925 109),(R (R (R Z5562 u23 23) u56 56) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z261,(R Z4156 u78 78),Z261,Z261⟩,⟨Z1099,(R Z5081 u78 78),Z1099,Z1099⟩,⟨Z2076,Z5766,Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z394,Z4524,Z394,Z394⟩,⟨(R u27 Z1367 27),(R (R Z5234 u23 23) u87 87),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2246 43),Z6148,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3234 u64 64),(R (R Z7650 u88 88) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4788,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5392,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z4978 u23 23) u87 87),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1972,Z5599,Z1972,Z1972⟩,⟨Z2773,(R Z7131 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R Z294 u78 78),Z4236,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2094,Z5800,Z2094,Z2094⟩,⟨(R u124 Z2985 124),(R (R Z7424 u88 88) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z460,Z4592,Z460,Z460⟩,⟨(R Z1439 u60 60),Z5283,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z4827,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1775,(R (R Z5425 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z6736 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z810,(R Z4900 u56 56),Z810,Z810⟩,⟨Z1850,(R (R Z5511 u23 23) u87 87),Z1850,Z1850⟩,⟨(R Z2651 u56 56),(R Z6824 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z184,Z3934,Z184,Z184⟩,⟨Z1008,Z5023,Z1008,Z1008⟩,⟨Z1995,(R Z5639 u56 56),Z1995,Z1995⟩,⟨Z2815,(R (R (R Z7248 u30 30) u92 92) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z348,Z4366,Z348,Z348⟩,⟨(R Z1304 u91 91),(R Z5182 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2201,(R Z5859 u56 56),Z2201,Z2201⟩,⟨Z3105,(R Z7525 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z508 u78 78),Z4688,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1575,(R (R Z5335 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6365 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R (R Z5545 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u124 Z2674 124),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1068 u23 23),(R Z5053 u56 56),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2047,Z5745,Z2047,Z2047⟩,⟨Z2872,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4408 u23 23) u56 56) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1342,(R (R Z5208 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u107 Z2232 107),Z6012,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3153,(R (R Z7598 u30 30) u94 94),Z3153,Z3153⟩⟩,⟨⟨Z585,Z4750,Z585,Z585⟩,⟨(R (R Z1624 u87 87) u91 91),(R Z5369 u56 56),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u113 Z2510 113),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,Z4960,Z930,Z930⟩,⟨Z1943,(R (R (R Z5568 u23 23) u56 56) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7043 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z269,(R Z4168 u78 78),Z269,Z269⟩,⟨Z1107,(R Z5086 u78 78),Z1107,Z1107⟩,⟨Z2080,Z5772,Z2080,Z2080⟩,⟨Z2952,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z403 u88 88),Z4556,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1383 27),Z5242,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2307 45),(R Z6186 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3239 128),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4797,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,Z5398,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩⟩,⟨⟨⟨Z162,Z3847,Z162,Z162⟩,⟨Z992,Z4985,Z992,Z992⟩,⟨Z1979,Z5607,Z1979,Z1979⟩,⟨Z2778,(R (R Z7141 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4260 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1215,(R Z5117 u78 78),Z1215,Z1215⟩,⟨Z2100,Z5810,Z2100,Z2100⟩,⟨Z2989,(R (R (R Z7444 u30 30) u92 92) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z472,Z4614,Z472,Z472⟩,⟨(R Z1491 u30 30),Z5291,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),(R Z6264 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3314 128),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4836,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(R (R Z5430 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z755,Z4867,Z755,Z755⟩,⟨(R u43 Z1804 43),Z5463,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2603 113),Z6788,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z172,Z3873,Z172,Z172⟩,⟨Z997,Z5003,Z997,Z997⟩,⟨Z1984,Z5615,Z1984,Z1984⟩,⟨Z2783,(R Z7177 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R Z321 u23 23),Z4290,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5152 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5831,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3016 43),(R (R Z7455 u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z483,Z4632,Z483,Z483⟩,⟨Z1507,Z5305,Z1507,Z1507⟩,⟨(R u109 Z2360 109),(R Z6284 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,(R (R Z7772 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),(R Z4912 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1860,(R (R Z5520 u23 23) u87 87),Z1860,Z1860⟩,⟨Z2661,(R (R Z6851 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨Z189,Z4012,Z189,Z189⟩,⟨Z1031,Z5035,Z1031,Z1031⟩,⟨Z2020,(R Z5649 u56 56),Z2020,Z2020⟩,⟨Z2827,(R (R Z7263 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z353,(R (R Z4383 u23 23) u87 87),Z353,Z353⟩,⟨Z1310,(R (R Z5194 u23 23) u87 87),Z1310,Z1310⟩,⟨Z2206,(R Z5966 u16 16),Z2206,Z2206⟩,⟨(R u45 Z3119 45),(R (R Z7534 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4716 u56 56),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1584 27),Z5343,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6414 u30 30) u94 94),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,Z4941,Z906,Z906⟩,⟨(R Z1889 u108 108),(R (R Z5551 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2688 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4124 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1090 u87 87),(R Z5068 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2053,Z5753,Z2053,Z2053⟩,⟨(R u128 Z2883 128),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z381,Z4426,Z381,Z381⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5222 u23 23) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z6068 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7603 u30 30) u94 94),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4768,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5375,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R (R Z4969 u23 23) u87 87),Z936,Z936⟩,⟨Z1955,(R (R Z5576 u23 23) u87 87),Z1955,Z1955⟩,⟨(R Z2757 u56 56),(R (R (R Z7059 u16 16) u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z276,(R Z4184 u78 78),Z276,Z276⟩,⟨Z1128,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1128,Z1128⟩,⟨Z2086,Z5778,Z2086,Z2086⟩,⟨(R Z2968 u60 60),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1416 27),Z5267,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2314 109),(R Z6238 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3292 128),(R Z7668 u88 88),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4818 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z5406,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z772,Z4881,Z772,Z772⟩,⟨(R u107 Z1827 107),Z5487,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z3878,Z176,Z176⟩,⟨Z1001,(R Z5008 u56 56),Z1001,Z1001⟩,⟨Z1988,Z5624,Z1988,Z1988⟩,⟨Z2787,(R (R Z7193 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z330,(R Z4298 u56 56),Z330,Z330⟩,⟨(R u27 Z1257 27),(R Z5157 u78 78),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2155,Z5842,Z2155,Z2155⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7492 u30 30) u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z495,Z4648,Z495,Z495⟩,⟨(R Z1514 u94 94),Z5312,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6314 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3353,(R (R Z7779 u30 30) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z829 u78 78),(R Z4920 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1866,(R (R Z5537 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u124 Z2665 124),(R Z6889 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z193,Z4046,Z193,Z193⟩,⟨(R Z1039 u92 92),(R Z5043 u56 56),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2032,Z5712,Z2032,Z2032⟩,⟨(R Z2837 u87 87),(R Z7296 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z359,(R (R Z4396 u23 23) u87 87),Z359,Z359⟩,⟨Z1317,Z5200,Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R Z5982 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3139 109),(R (R Z7579 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4734,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1601,(R Z5348 u56 56),Z1601,Z1601⟩,⟨(R u49 Z2491 49),(R (R Z6454 u88 88) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z4946,Z921,Z921⟩,⟨(R u45 Z1905 45),(R (R Z5558 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z249,(R Z4140 u78 78),Z249,Z249⟩,⟨Z1095,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2060,(R Z5757 u56 56),Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z388,Z4462,Z388,Z388⟩,⟨(R u27 Z1362 27),(R (R Z5230 u23 23) u87 87),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6124 u88 88),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R Z3209 u94 94),(R (R Z7646 u88 88) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z602,Z4783,Z602,Z602⟩,⟨Z1678,Z5382,Z1678,Z1678⟩,⟨(R u113 Z2521 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z4974 u23 23) u87 87),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z1965 u46 46),(R (R (R Z5582 u23 23) u56 56) u87 87),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2769,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z286,Z4216,Z286,Z286⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2090,(R Z5784 u56 56),Z2090,Z2090⟩,⟨(R u124 Z2975 124),(R (R Z7402 u30 30) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4584,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1424,(R Z5273 u56 56),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7701 u30 30) u94 94),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R (R Z4822 u23 23) u56 56) u87 87),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1771,Z5411,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z6719 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,Z4896,Z776,Z776⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨Z2628,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z180,Z3882,Z180,Z180⟩,⟨Z1005,Z5016,Z1005,Z1005⟩,⟨Z1992,Z5631,Z1992,Z1992⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7228 u88 88) u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z341,(R (R Z4314 u23 23) u87 87),Z341,Z341⟩,⟨Z1299,(R Z5173 u78 78),Z1299,Z1299⟩,⟨(R Z2178 u46 46),(R Z5853 u56 56),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7507 u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z505,Z4676,Z505,Z505⟩,⟨Z1518,(R (R Z5332 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6354 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3373,(R (R Z7787 u30 30) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R (R Z5542 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u124 Z2671 124),(R Z6917 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4066 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1063 u23 23),Z5049,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2043,Z5738,Z2043,Z2043⟩,⟨(R u128 Z2868 128),(R Z7303 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z366,(R (R (R Z4405 u23 23) u56 56) u87 87),Z366,Z366⟩,⟨Z1327,(R Z5204 u56 56),Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R (R Z5993 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),(R Z7593 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4740,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u91 91),Z5365,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2507 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z926,Z4951,Z926,Z926⟩,⟨(R u109 Z1930 109),(R (R Z5564 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z262,(R Z4165 u78 78),Z262,Z262⟩,⟨Z1101,(R Z5082 u78 78),Z1101,Z1101⟩,⟨Z2077,Z5767,Z2077,Z2077⟩,⟨(R u113 Z2937 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z397,Z4530,Z397,Z397⟩,⟨(R u27 Z1371 27),Z5238,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2247 43),(R Z6170 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3235 u64 64),(R (R (R Z7652 u30 30) u88 88) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4791,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5393 u56 56),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493⟩⟩,⟨⟨⟨Z159,Z3837,Z159,Z159⟩,⟨Z989,Z4980,Z989,Z989⟩,⟨Z1973,Z5600,Z1973,Z1973⟩,⟨Z2774,(R (R Z7138 u30 30) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z295 u78 78),(R Z4240 u56 56),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2097,Z5801,Z2097,Z2097⟩,⟨(R u124 Z2986 124),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z466,Z4596,Z466,Z466⟩,⟨Z1466,Z5284,Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z724,Z4829,Z724,Z724⟩,⟨Z1778,(R (R Z5426 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z4903,Z811,Z811⟩,⟨Z1851,(R (R Z5515 u23 23) u87 87),Z1851,Z1851⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z6839 u30 30) u92 92) u94 94),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z185,Z3976,Z185,Z185⟩,⟨Z1009,(R Z5025 u56 56),Z1009,Z1009⟩,⟨Z1996,Z5641,Z1996,Z1996⟩,⟨Z2816,(R Z7252 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R Z349 u87 87),Z4368,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1305,(R Z5185 u78 78),Z1305,Z1305⟩,⟨(R Z2202 u108 108),(R Z5865 u56 56),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u45 Z3108 45),(R Z7526 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z510 u78 78),Z4692,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R (R Z5336 u23 23) u56 56) u87 87),Z1576,Z1576⟩,⟨Z2435,(R (R Z6366 u30 30) u94 94),Z2435,Z2435⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1884 u108 108),(R (R Z5546 u23 23) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2677,(R Z6926 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,Z5056,Z1076,Z1076⟩,⟨Z2048,Z5746,Z2048,Z2048⟩,⟨(R u128 Z2874 128),(R Z7315 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4414 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,Z5216,Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z6014,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R (R Z7599 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z586 u16 16),(R Z4752 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,Z5371,Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R (R Z6536 u30 30) u92 92) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,Z4961,Z931,Z931⟩,⟨Z1947,(R (R Z5571 u23 23) u87 87),Z1947,Z1947⟩,⟨Z2731,(R (R Z7044 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z270,(R Z4170 u78 78),Z270,Z270⟩,⟨Z1108,(R Z5087 u78 78),Z1108,Z1108⟩,⟨Z2081,Z5773,Z2081,Z2081⟩,⟨Z2953,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R Z404 u88 88),Z4558,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1385 27),(R Z5243 u56 56),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2310 45),(R Z6194 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3241 128),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4798,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1745,(R Z5399 u56 56),Z1745,Z1745⟩,⟨(R u49 Z2529 49),Z6610,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z993,Z4986,Z993,Z993⟩,⟨Z1980,Z5608,Z1980,Z1980⟩,⟨Z2779,(R (R Z7143 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z299 u78 78),Z4262,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1218,(R Z5126 u78 78),Z1218,Z1218⟩,⟨Z2101,(R Z5813 u56 56),Z2101,Z2101⟩,⟨Z2991,(R Z7447 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z475,Z4616,Z475,Z475⟩,⟨Z1492,Z5298,Z1492,Z1492⟩,⟨(R u109 Z2327 109),(R Z6266 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,(R (R (R Z7739 u30 30) u92 92) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z749 u16 16),Z4837,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,Z5434,Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z6773 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z756,Z4875,Z756,Z756⟩,⟨(R u107 Z1815 107),(R Z5477 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z6794 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z173,Z3874,Z173,Z173⟩,⟨Z998,Z5004,Z998,Z998⟩,⟨Z1985,Z5616,Z1985,Z1985⟩,⟨Z2784,(R (R Z7178 u16 16) u92 92),Z2784,Z2784⟩⟩,⟨⟨(R Z324 u23 23),Z4292,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1227 u56 56),(R (R Z5153 u56 56) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5833 u56 56),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7456 u30 30) u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z485,(R Z4636 u56 56),Z485,Z485⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R u109 Z2361 109),(R Z6286 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R (R Z7776 u30 30) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z825 u78 78),(R Z4915 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1862,(R (R Z5532 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u124 Z2662 124),(R (R Z6852 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z190,Z4032,Z190,Z190⟩,⟨(R (R Z1036 u88 88) u92 92),Z5036,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2021,Z5652,Z2021,Z2021⟩,⟨Z2830,(R Z7293 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z354,(R (R Z4384 u23 23) u87 87),Z354,Z354⟩,⟨Z1311,Z5195,Z1311,Z1311⟩,⟨(R u43 Z2210 43),(R Z5968 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3121 45),(R (R Z7535 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4718 u56 56),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1585 27),Z5344,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u128 Z2481 128),(R (R Z6416 u30 30) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z4942,Z907,Z907⟩,⟨Z1890,(R (R Z5553 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4126 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),(R (R Z5069 u56 56) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2054,Z5754,Z2054,Z2054⟩,⟨(R Z2889 u88 88),(R (R Z7337 u16 16) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z383,Z4430,Z383,Z383⟩,⟨(R Z1357 u92 92),(R (R Z5224 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),Z6078,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3186 128),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z592,Z4771,Z592,Z592⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5377,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u23 23),(R (R Z4970 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1956,(R (R (R Z5577 u23 23) u56 56) u87 87),Z1956,Z1956⟩,⟨Z2763,(R Z7060 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z277,(R Z4188 u78 78),Z277,Z277⟩,⟨Z1131,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1131,Z1131⟩,⟨Z2087,(R Z5779 u56 56),Z2087,Z2087⟩,⟨(R Z2970 u60 60),(R Z7371 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4574 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1418 27),Z5269,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2315 109),(R Z6240 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3294 128),(R Z7673 u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4819 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z5407,Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,Z4882,Z773,Z773⟩,⟨(R u107 Z1828 107),Z5494,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z6808 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z177,Z3879,Z177,Z177⟩,⟨Z1002,Z5010,Z1002,Z1002⟩,⟨Z1989,Z5626,Z1989,Z1989⟩,⟨Z2801,(R Z7205 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z331,(R Z4300 u56 56),Z331,Z331⟩,⟨Z1279,(R Z5158 u78 78),Z1279,Z1279⟩,⟨Z2175,(R Z5848 u56 56),Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R (R Z7502 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z499,Z4673,Z499,Z499⟩,⟨(R Z1515 u94 94),(R (R Z5313 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6316 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,(R (R Z7782 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4921,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,(R (R (R Z5538 u23 23) u56 56) u87 87),Z1867,Z1867⟩,⟨Z2666,(R (R Z6892 u30 30) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z194,Z4048,Z194,Z194⟩,⟨(R (R Z1040 u88 88) u92 92),Z5045,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2035,Z5723,Z2035,Z2035⟩,⟨(R Z2838 u87 87),(R (R Z7297 u16 16) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z360,(R (R Z4400 u23 23) u87 87),Z360,Z360⟩,⟨Z1321,Z5201,Z1321,Z1321⟩,⟨(R u43 Z2217 43),Z5986,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3141 109),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4735,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1608,Z5350,Z1608,Z1608⟩,⟨(R u49 Z2495 49),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z4947,Z922,Z922⟩,⟨(R u109 Z1918 109),(R (R Z5560 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z256,(R Z4148 u78 78),Z256,Z256⟩,⟨Z1096,(R Z5078 u78 78),Z1096,Z1096⟩,⟨Z2064,Z5760,Z2064,Z2064⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z390,Z4464,Z390,Z390⟩,⟨(R u27 Z1365 27),(R (R (R Z5231 u23 23) u56 56) u87 87),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2243 43),(R (R Z6134 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,(R (R Z7647 u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4785 u23 23) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5385,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R (R Z6580 u30 30) u94 94),Z2522,Z2522⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R Z985 u87 87),(R (R (R Z4975 u23 23) u56 56) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1967 u46 46),(R (R (R Z5583 u23 23) u56 56) u87 87),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2770,(R Z7112 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z289,Z4220,Z289,Z289⟩,⟨(R Z1144 u88 88),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2091,Z5788,Z2091,Z2091⟩,⟨(R u124 Z2976 124),Z7406,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,Z4586,Z455,Z455⟩,⟨Z1425,Z5275,Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z6252 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7703 u30 30) u94 94),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z4824 u23 23) u87 87),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1772,(R Z5414 u56 56),Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,Z4897,Z808,Z808⟩,⟨Z1841,(R Z5505 u56 56),Z1841,Z1841⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6822 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z1006,Z5019,Z1006,Z1006⟩,⟨Z1993,Z5637,Z1993,Z1993⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z7229 u30 30) u88 88) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z344,Z4318,Z344,Z344⟩,⟨(R Z1301 u91 91),(R Z5177 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7513 u30 30) u94 94),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4680 u56 56),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R Z5333 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6358,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R (R Z7791 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4929,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,(R (R Z5543 u23 23) u87 87),Z1876,Z1876⟩,⟨(R u124 Z2672 124),(R Z6919 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4068 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),Z5050,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,(R Z5739 u56 56),Z2044,Z2044⟩,⟨Z2869,(R Z7305 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z369,(R (R (R Z4406 u23 23) u56 56) u87 87),Z369,Z369⟩,⟨(R Z1330 u30 30),Z5206,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2224 43),(R (R Z5994 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),(R Z7595 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z565,Z4743,Z565,Z565⟩,⟨(R Z1622 u87 87),Z5366,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2508 113),Z6522,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R (R Z4952 u23 23) u87 87),Z927,Z927⟩,⟨(R u109 Z1931 109),(R (R Z5565 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,(R Z4166 u78 78),Z267,Z267⟩,⟨Z1102,(R Z5083 u78 78),Z1102,Z1102⟩,⟨Z2078,Z5768,Z2078,Z2078⟩,⟨Z2942,(R (R Z7360 u16 16) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z400 u88 88),Z4532,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1372 27),Z5239,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2249 43),Z6174,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3236 u64 64),(R (R (R Z7653 u30 30) u88 88) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4792,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5395,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3842,Z160,Z160⟩,⟨Z990,Z4981,Z990,Z990⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨Z2776,(R (R Z7139 u30 30) u94 94),Z2776,Z2776⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨Z1212,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1212,Z1212⟩,⟨Z2098,Z5805,Z2098,Z2098⟩,⟨(R u124 Z2987 124),(R Z7429 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z470,Z4600,Z470,Z470⟩,⟨(R Z1489 u30 30),(R Z5288 u56 56),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2324 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4833,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(R (R (R Z5427 u23 23) u56 56) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z6742,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z812,(R (R (R Z4907 u23 23) u78 78) u87 87),Z812,Z812⟩,⟨Z1853,(R (R Z5516 u23 23) u87 87),Z1853,Z1853⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6843 u92 92),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z186,(R Z3980 u78 78),Z186,Z186⟩,⟨Z1018,Z5027,Z1018,Z1018⟩,⟨Z2006,Z5645,Z2006,Z2006⟩,⟨Z2818,(R (R Z7258 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4380 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1306 u91 91),(R Z5186 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R Z2203 u108 108),Z5868,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u45 Z3113 45),(R Z7529 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4696 u56 56),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1578 27),(R (R Z5338 u23 23) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6368 u30 30) u94 94),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4936,Z883,Z883⟩,⟨(R Z1885 u108 108),(R (R (R Z5547 u23 23) u56 56) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2681,(R Z6928 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),(R Z4108 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1077,Z1077⟩,⟨Z2049,(R Z5748 u56 56),Z2049,Z2049⟩,⟨(R u128 Z2877 128),(R (R Z7320 u16 16) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4416 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6016,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7600 u30 30) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,Z5372,Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R Z6552 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R Z4962 u56 56),Z932,Z932⟩,⟨Z1949,(R (R Z5572 u23 23) u87 87),Z1949,Z1949⟩,⟨Z2734,(R Z7054 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z271,(R Z4172 u78 78),Z271,Z271⟩,⟨Z1111,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1111,Z1111⟩,⟨Z2082,Z5774,Z2082,Z2082⟩,⟨Z2963,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z405 u88 88),Z4560,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1386 27),Z5245,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2311 45),(R (R Z6198 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3246 128),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4809 u56 56),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1746,Z5401,Z1746,Z1746⟩,⟨(R u49 Z2530 49),Z6618,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩⟩,⟨⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z994,(R Z4987 u56 56),Z994,Z994⟩,⟨Z1981,Z5609,Z1981,Z1981⟩,⟨Z2780,Z7152,Z2780,Z2780⟩⟩,⟨⟨Z300,Z4270,Z300,Z300⟩,⟨(R Z1222 u23 23),(R Z5148 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5816,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,(R Z7448 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z477,Z4618,Z477,Z477⟩,⟨Z1503,(R Z5299 u56 56),Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R Z6270 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R Z7754 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z751,Z4857,Z751,Z751⟩,⟨Z1784,Z5435,Z1784,Z1784⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29450 ok29450)
