import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 1153019372550635562) (lf 57349)) (node (lf 3959676955) (lf 13826023502) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 927843783054671900) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 116011094343692) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143287027277830) (lf 3260715) (lf 1153055657374416952) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 954849988058808350) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 1044951123436044330) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956871) (lf 3408225) (lf 9731956871) (lf 9731956871)) (node (lf 16040419495) (lf 9371783738148436525072) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967751) (lf 14228095060) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 140753059340392) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 107212584484888) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 7379535382582227583000) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 927851479636181056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3195149) (lf 1153022671488221232) (lf 1204363)) (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 109959484866588) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1071972719321268238) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3391803) (lf 1062977068025610344) (lf 2885787659)) (node (lf 26941055131685) (lf 7526956208386795044880) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 954849990743326750) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1071972721737187378) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3375473) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 927820696397660176) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 7379535397975390371892) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 1153022668803866632) (lf 17114718443) (lf 17114718443))) (node (node (lf 810731505810817156) (lf 89620801110044) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577355943) (lf 9371846792941266337816) (lf 16577355943) (lf 16577355943)) (node (lf 2023641) (lf 1144030862041055296) (lf 2023641) (lf 2023641)) (node (lf 1693418338862694456) (lf 1098981673104474132) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 1153055656837546032) (lf 4630814725)) (node (lf 123155906756752) (lf 109964249595968) (lf 123155906756752) (lf 123155906756752)) (node (lf 117111478853765) (lf 139646433460252) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191888) (lf 1098994317488193556) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 24740957921293) (lf 3293509) (lf 1153052359644790852) (lf 24740957921293)) (node (lf 130303739125925) (lf 86871082516496) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 113261777895476) (lf 59928551661581) (lf 59928551661581)) (node (lf 860261) (lf 127555966140499) (lf 860261) (lf 860261))) (node (node (lf 114908697059469) (lf 3187075) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308986035) (lf 83571205439512) (lf 16308986035) (lf 16308986035)) (node (lf 114912858317001) (lf 9371846808334429126708) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385143260479568) (lf 6494019602851450667020) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671546515) (lf 116553869975580) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 918821190502694940) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 1144024264971616328) (lf 6510288921) (lf 6510288921)) (node (lf 1711436586065756268) (lf 8707655926492527198244) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 882808893406216248) (lf 9597689991)) (node (lf 99517413499013) (lf 927851487487967304) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 7379508364282998194206) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 950352991003951142) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3490127) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 123154966773776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 14227767360) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1098994320306765886) (lf 15906726091) (lf 15906726091))) (node (node (lf 14027202705) (lf 139651063988259) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 112160387203096) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 102262903406650) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1062952875548573708) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 954870333990141982) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 17046683676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 950336496316022792) (lf 1007643) (lf 1007643)) (node (lf 141304358953151) (lf 1153029267752779812) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 1153022671085568042) (lf 155659)) (node (lf 12550660251) (lf 1597564) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 1144016568389681180) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1062926485121818636) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370119) (lf 3211569) (lf 1071961177536184382) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 1144030866671910996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035269) (lf 7600959365160463040542) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 140751649718314) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892722831) (lf 3514795) (lf 13892722831) (lf 13892722831)) (node (lf 16040583335) (lf 1008885487811166224) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717199) (lf 17046683772) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307833233612) (lf 1099009165123027054) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46731190509573) (lf 83567178965016) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 837753101896597528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 974937) (lf 1144024264971190336) (lf 974937) (lf 974937)) (node (lf 8523800679) (lf 8707655917696434176020) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3162383) (lf 1044938479454978096) (lf 1597587)) (node (lf 10551960982613777367054) (lf 1144021519816441908) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 1008918473160097820) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 950350790772703252) (lf 1826975) (lf 1826975))) (node (node (lf 10403029131) (lf 3350935) (lf 1071986466303623276) (lf 10403029131)) (node (lf 59926403964965) (lf 711647907975233552) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 98967589650476) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 116011094704184) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879678096) (lf 1143993478646038544) (lf 11879678096) (lf 11879678096)) (node (lf 53331750412305) (lf 837768495059386420) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 8560226073697495678984) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 1597468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675349635222) (lf 927825094444171288) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1728663) (lf 7600977402648716738632) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 1153035863748902932) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 1153022671622438962) (lf 13221568645)) (node (lf 352291) (lf 116559171977280) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 10603724830) (lf 125908377182341) (lf 125908377182341)) (node (lf 827459) (lf 950357388916310052) (lf 827459) (lf 827459))) (node (node (lf 80999653353768227677749252) (lf 3424585) (lf 9003056057440805912656) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 7526983229984559317008) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 139650057355316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249700) (lf 130856045215854) (lf 15638249700) (lf 15638249700))) (node (node (lf 11879456911) (lf 3416479) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579221) (lf 6862900447727854010392) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858284177) (lf 9371873829932193398836) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657384043480219696) (lf 1153014972490792972) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1237127) (lf 123156241842204) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957909018) (lf 86869740339228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 954876379022393422) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585663037532) (lf 8707664933691781955620) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 1098981675520393272) (lf 11208351879)) (node (lf 1026919682631049378) (lf 1144024269602144328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486430125394151096454) (lf 8264952079822667284510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 950363986120392742) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3424597) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879669927) (lf 9371720687753653223440) (lf 11879669927) (lf 11879669927)) (node (lf 8707800064226900869260) (lf 113263120072776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 1062965523690389572) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812111379) (lf 13087408144) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460787) (lf 10201563160) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728707) (lf 9371846811632964010042) (lf 1728707) (lf 1728707)) (node (lf 7852433461) (lf 1153035863212032012) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 1144021518340046878) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 1144008871808172060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 950350789967396872) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 1153051257985663012) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1153051258388316202) (lf 1138821)) (node (lf 15944730714125) (lf 1008913530458210348) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866527) (lf 116553870213148) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369885) (lf 950340894765252622) (lf 8389369885) (lf 8389369885))) (node (node (lf 684626317392527492) (lf 3195187) (lf 1044942878306795588) (lf 684626317392527492)) (node (lf 11611234443) (lf 139651063988348) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 9371846796239801221150) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 1062965522348212272) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 3228003) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731369638) (lf 7600959357463881646096) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092566125297806) (lf 7600959372857044434988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 6789068426640514777096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371656237060) (lf 918823944382414872) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819308723) (lf 927825091357048856) (lf 12819308723) (lf 12819308723)) (node (lf 679959) (lf 112158508154944) (lf 679959) (lf 679959)) (node (lf 2089207) (lf 1153019371074240532) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1409359877) (lf 3408145) (lf 8707746005082144538672) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 107214866481210) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 1008919572671741980) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 950360686377500692) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624270987) (lf 3473729) (lf 140753461805166) (lf 13624270987)) (node (lf 59926672416781) (lf 837748699420655632) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634004080183119200394) (lf 113261241024556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 1062965522885083192) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035244958226898321416) (lf 3252619) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11289920812058490978322) (lf 810731499300290584) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535388905489) (lf 927840484519837748) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976881) (lf 1153002877862707212) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080579607) (lf 107214866432028) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 9371954879332323426328) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 7822347338732888768584) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833451) (lf 1153055654958497812) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 140750106279986) (lf 11074183301)) (node (lf 1400995) (lf 123158389325888) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 116558836432926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 950367284521107492) (lf 942187) (lf 942187))) (node (node (lf 81000834017453136196747268) (lf 3375437) (lf 1153055658985029712) (lf 81000834017453136196747268)) (node (lf 130304812916909) (lf 9371657637358869921808) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 113262180548666) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 17181409363) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 3539325) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412501) (lf 7822131139562495524888) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 1008905280899776564) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 1153018271025725452) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 139648916504604) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559963) (lf 12482723868) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272217) (lf 1008922873085821012) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 8707691955289546227748) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 8560226100085774745656) (lf 7305658333200028598407)) (node (lf 1368103) (lf 112161125793868) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7379535385880762466334) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1071972720931880998) (lf 1990819) (lf 1990819))) (node (node (lf 17043571204107) (lf 3424599) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819243175) (lf 7600869285471334072336) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1062963868517163088) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 107212047908880) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 810731500105793560) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 9371873833230728282170) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1153018271159943182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14564139161) (lf 12080930868) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 927840484519739420) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056403) (lf 116011094310920) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 8707655927592038826022) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 7674674293757002055728) (lf 1138823)) (node (lf 1279072873654468628) (lf 107214463828020) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17114325151) (lf 918844280247222300) (lf 17114325151) (lf 17114325151)) (node (lf 123160135106764) (lf 950357387439915022) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 900803498022609030) (lf 3424565) (lf 1062963873886077008) (lf 900803498022609030)) (node (lf 12550758539) (lf 6641512492847125954576) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 7822347315643144585246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 950367285460631602) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176328683662) (lf 7600977371862391160848) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523156041) (lf 9371873825534146887724) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735143) (lf 1153018270757289992) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516071190661) (lf 89620399226904) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819308711) (lf 1143997876692058136) (lf 12819308711) (lf 12819308711)) (node (lf 974871) (lf 113258019799104) (lf 974871) (lf 974871)) (node (lf 7852597305) (lf 9002839851673342902292) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483134469) (lf 3522833) (lf 1153035865627951152) (lf 2483134469)) (node (lf 15100747921) (lf 107214866972730) (lf 15100747921) (lf 15100747921)) (node (lf 117111747322053) (lf 116556554731548) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821469) (lf 950373880517230612) (lf 17248821469) (lf 17248821469))) (node (node (lf 15944059559947) (lf 3178821) (lf 9002947964452679057476) (lf 15944059559947)) (node (lf 97318390292621) (lf 927820693310242832) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 140752455139384) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 3449251) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 918817891967795224) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 1144013269854847028) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 846766899294666764) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893331) (lf 13086752796) (lf 10268893331) (lf 10268893331)) (node (lf 1405158271937314840) (lf 810734797835190300) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 729173) (lf 8265096218100487585864) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 846770199440212004) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1153051258925187122) (lf 1105927)) (node (lf 10773348927599370608674) (lf 13087244352) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6912811079) (lf 7822194193255813709854) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 1071972720797663268) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3359055) (lf 1153055660864077932) (lf 112711552835723)) (node (lf 130303739076749) (lf 9664200720) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 139650460008506) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255266859) (lf 950373883335802942) (lf 8255266859) (lf 8255266859))) (node (node (lf 114910844559501) (lf 3441023) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 98966247473176) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 918836583665762362) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566579) (lf 7674674273965792755724) (lf 8389566579) (lf 8389566579))) (node (node (lf 10330573028832560988168) (lf 107212987432990) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399583387) (lf 13825064988) (lf 103916399583387) (lf 103916399583387)) (node (lf 761883) (lf 116009483362340) (lf 761883) (lf 761883)) (node (lf 141304358985975) (lf 1062952877159186468) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 8707908139066776682552) (lf 40133852274697)) (node (lf 1324114368157466630) (lf 954876376337989699) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99135754527527676485877828) (lf 837756400431480862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 950360687853895722) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961376916589078724614) (lf 3490139) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583345) (lf 7379535378184181071888) (lf 16040583345) (lf 16040583345)) (node (lf 100948774286038799349235726) (lf 123159127523406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501029) (lf 140751447679056) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004465171) (lf 107212048400400) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 7822230218754297856024) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1008908579434659898) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416484532) (lf 8560226076996030562318) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 2080612379) (lf 1335360) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 1144013269854748700) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 950340894631034892) (lf 2056347) (lf 2056347)) (node (lf 17249059040) (lf 1153055656166457382) (lf 17249059040) (lf 17249059040)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 846777896424374314) (lf 90117)) (node (lf 3959644179) (lf 14228676692) (lf 3959644179) (lf 3959644179)) (node (lf 1432179870104240158) (lf 954865381221548060) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 8389402717) (lf 950367282910494732) (lf 8389402717) (lf 8389402717))) (node (node (lf 9740205143287027277828) (lf 3309867) (lf 936853188714823742) (lf 9740205143287027277828)) (node (lf 1400875) (lf 116561319788628) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1008893184392560670) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1062965521945559082) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431687) (lf 3440993) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040583339) (lf 900799095143661584) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 139652204838996) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824868412175078228012) (lf 1071986467847127148) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190542357) (lf 810731499300347928) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 7527109335172172431384) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 954873077803057216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974963) (lf 1153011674492731412) (lf 974963) (lf 974963)))) (node (node (node (lf 1335435) (lf 3244301) (lf 855787295105073200) (lf 1335435)) (node (lf 10551960965571011592206) (lf 98964368424995) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926222979120) (lf 1144024264971190300) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843423) (lf 1098994317085540366) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3506491) (lf 1071984267280367720) (lf 2885804043)) (node (lf 26941055131661) (lf 7600743184681767469072) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 9371900839435329765406) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1098994319501459506) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3408241) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 9371873810140984098832) (lf 4362477585) (lf 4362477585)) (node (lf 5436465225) (lf 7527109350565335220276) (lf 5436465225) (lf 5436465225)) (node (lf 140203773452495) (lf 855787292420718600) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 107212987154460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855785096216887446) (lf 7822338305145354944536) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777815) (lf 123153624596544) (lf 1777815) (lf 1777815)) (node (lf 1693418338057388088) (lf 140750106034196) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 846777896961245234) (lf 9463472261)) (node (lf 15033630864) (lf 112163272884288) (lf 15033630864) (lf 15033630864)) (node (lf 125908377247941) (lf 94568603549726) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 140751649538068) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3342661) (lf 1153055658179723332) (lf 42333143965709)) (node (lf 103915460059277) (lf 6641539514444890226704) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 116560312827956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258185) (lf 127557510332520) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731956873) (lf 3219847) (lf 9731956873) (lf 9731956873)) (node (lf 8929061900174174208146) (lf 1143997876691763224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 918833288352202804) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385143260479536) (lf 6789167508031340363788) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1237139) (lf 116559171977244) (lf 1237139) (lf 1237139)) (node (lf 34638576050203) (lf 927828389891653660) (lf 34638576050203) (lf 34638576050203)) (node (lf 729161) (lf 8265069198701746569292) (lf 729161) (lf 729161)) (node (lf 1711436586065756252) (lf 1153018272636338212) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 936852088934760504) (lf 10134560903)) (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 7527082316872943042590) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 950357389050527782) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3539279) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 9664692240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 15033172032) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 140751649882174) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638247921714299016) (lf 878285499884830736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702591025331) (lf 113259898847256) (lf 134702591025331) (lf 134702591025331)) (node (lf 696403) (lf 1144016568389730362) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 1098981672567603212) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462601) (lf 86869740380190) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 918828887084204060) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 1004379691844468744) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 8560226089090658467876) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 1062952877561839658) (lf 548883)) (node (lf 12550627475) (lf 17047249022) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 109955995140124) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1062965519932293132) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432581) (lf 3244337) (lf 1098982775300456510) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 123158389555296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 7822320294045380313118) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 950360688256548912) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3539297) (lf 10671480971) (lf 10671480971)) (node (lf 16040386703) (lf 79173159223312) (lf 16040386703) (lf 16040386703)) (node (lf 131405532684431) (lf 7527082324569524437036) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307833233580) (lf 140753461993582) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801187861) (lf 89620398735384) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 9371783742546483036184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729111) (lf 927853678659469376) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 1153018271562596372) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 1062952877964492848) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 102258876825635) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 112158508154908) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 950352989795991572) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3375425) (lf 1099008064067895404) (lf 11476770955)) (node (lf 59926403964941) (lf 9663905808) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 102266124582956) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 950363987328352312) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3506545) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 711652306021744664) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 9371783757939645825076) (lf 5436465169) (lf 5436465169)) (node (lf 1144045712696983758) (lf 1153035862943596552) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813060) (lf 98966985670684) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989974287171734) (lf 8265096191712208519192) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2023623) (lf 7822338331533634011208) (lf 2023623) (lf 2023623)) (node (lf 8389615731) (lf 1153049057888632852) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 936852088532107314) (lf 10000375941)) (node (lf 417827) (lf 116553870237760) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 109961766567966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 950360687451242532) (lf 876647) (lf 876647))) (node (node (lf 81000833945388945089052676) (lf 3457353) (lf 1153049061915164752) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 7600770206279531741200) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 12482773050) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 134153036005459) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940559) (lf 3441021) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864371) (lf 711652308303462424) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573265) (lf 8265096207105371308084) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 6789194529629104635916) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 123158389325852) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 1144001175226662940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 9371900865823608832078) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1153019372147982372) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 140750106329144) (lf 13355835527)) (node (lf 1026915284114751620) (lf 927853686511222860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 810734802667208734) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 950367284655325222) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3473749) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243179) (lf 810727102059282448) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132620) (lf 116561655005256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 1098994320709419076) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 878300893047848976) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 139648178307096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990867) (lf 7600977394952135344186) (lf 1990867) (lf 1990867)) (node (lf 68727329300533) (lf 1153049057351761932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101715094446217) (lf 11544059948) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 98960341893148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 950352988990685192) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 1153052357497307172) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1153055656434892842) (lf 1204357)) (node (lf 51129237020685) (lf 107213927448620) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564831) (lf 123151745286172) (lf 1564831) (lf 1564831)) (node (lf 15101305045) (lf 950349690858405902) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379382255801213173892) (lf 3227955) (lf 1062957276816310340) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 684626310076760080) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 8265060166213724373022) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 140751649767472) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955783) (lf 3260771) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071953479747289230) (lf 8265042144118633463824) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125265038) (lf 7822320301741961707564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307430383788) (lf 846766899026231304) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516071190675) (lf 918841536568459288) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606375) (lf 954846689523925016) (lf 12416606375) (lf 12416606375)) (node (lf 778263) (lf 1144026463994478656) (lf 778263) (lf 778263)) (node (lf 2023655) (lf 846777894947979284) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 3440913) (lf 1153029268558086192) (lf 2483101701)) (node (lf 10671562897) (lf 954870335869190202) (lf 10671562897) (lf 10671562897)) (node (lf 97926681079912863791333380) (lf 113258019799068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 116011094409236) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624500363) (lf 3506497) (lf 140753864458356) (lf 13624500363)) (node (lf 59926403915789) (lf 79169132396560) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 116559775957036) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1071972722139840568) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3375481) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 837753097467166744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223437) (lf 954862082686713908) (lf 6510223437) (lf 6510223437)) (node (lf 7449944145) (lf 6272631652368769122316) (lf 7449944145) (lf 7449944145))) (node (node (lf 1677910023) (lf 4295254044) (lf 1677910023) (lf 1677910023)) (node (lf 4362543157) (lf 1143997876692549656) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 8265069196502723313736) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 1153012775078117412) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 1153025970157371442) (lf 13221666949)) (node (lf 1466531) (lf 8322023459) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 123155906297886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 950373881590972452) (lf 876611) (lf 876611))) (node (node (lf 81000834017453136398098436) (lf 3391821) (lf 1153051262549065832) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 94567664025616) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 116560715481146) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 17181597884) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 3359103) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 711652312329994264) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 9371954894725486215220) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 7674647252368028483596) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 139651063988252) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 524316) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 9371954912317672259668) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544365527102) (lf 1153022670682914852) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3227943) (lf 8707800052675719594040) (lf 1122313)) (node (lf 161630826807302) (lf 112163273277516) (lf 161630826807302) (lf 161630826807302)) (node (lf 44535120437257) (lf 7527109338470707314718) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 1098994318696153126) (lf 1597603) (lf 1597603))) (node (node (lf 17043571204103) (lf 3359067) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879637135) (lf 810727106085814288) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806795) (lf 13691224140) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389501035) (lf 1062965524495695952) (lf 8389501035) (lf 8389501035))) (node (node (lf 7748434236364146507923) (lf 900827137522073616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 7379508360984463310872) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 8265096210403906191418) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 1153022669206519822) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007049) (lf 12080144436) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685099188) (lf 954862082686615580) (lf 12685099188) (lf 12685099188)) (node (lf 1728667) (lf 950363984107126792) (lf 1728667) (lf 1728667)) (node (lf 2105598) (lf 1062952877293404198) (lf 2105598) (lf 2105598))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 8560118009296671146032) (lf 1204359)) (node (lf 1279072873654468620) (lf 900827139937992756) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356228145) (lf 927851479636181020) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 950360685974847502) (lf 794719) (lf 794719))) (node (node (lf 900803498022609028) (lf 3178809) (lf 1071971073140834384) (lf 900803498022609028)) (node (lf 15772115115) (lf 6862873421732043227152) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 8265069173412979130398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 950373882530496562) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8265060158517142978576) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 9371900847131911159852) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 846777894142672904) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235077) (lf 107212585271320) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416508055) (lf 7600959361861928157208) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038938879508502) (lf 1144027563506122816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852466233) (lf 1153022669609173012) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630618117) (lf 3227925) (lf 8707908134668730171440) (lf 4630618117)) (node (lf 10604445840) (lf 109955995140131) (lf 10604445840) (lf 10604445840)) (node (lf 125907840344261) (lf 1144030862041055260) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 1044951121959649300) (lf 15101272273) (lf 15101272273))) (node (node (lf 42332338626571) (lf 3195205) (lf 1153035866970128452) (lf 42332338626571)) (node (lf 130304007577771) (lf 1008885487810871312) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 102266661453876) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 116011228954686) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 927825091356753944) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750363153) (lf 7527172400960118521908) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315726385) (lf 7674584201973245181964) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671562903) (lf 109964249595932) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 837756396002066460) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 954873080487510088) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 8707628904894762926116) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1153052358436831282) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 139648916504640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528711) (lf 9371720695450234617886) (lf 4899528711) (lf 4899528711)) (node (lf 1990885) (lf 1098994318561935396) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3408207) (lf 1153055660998295662) (lf 95117487743109)) (node (lf 130304812884109) (lf 112159850332176) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 13422362688) (lf 130306960662733) (lf 130306960662733)) (node (lf 7181262891) (lf 1044951124778221630) (lf 7181262891) (lf 7181262891))) (node (node (lf 11879456905) (lf 3473791) (lf 11879456905) (lf 11879456905)) (node (lf 11363716797751741415444) (lf 102264782405656) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1008921229322190992) (lf 927843783054721082) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852679253) (lf 8707691942095406694412) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573028832560971784) (lf 900827138461597726) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001394393259) (lf 14227767324) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007699) (lf 116009617580070) (lf 1007699) (lf 1007699)) (node (lf 141304358985967) (lf 1098981674178215972) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 1153049060304551992) (lf 9739988966106397196292)) (node (lf 1324114368157466630) (lf 1008919579315667022) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99135164195684672269221896) (lf 900806791725056030) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 116011094589482) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 7527109330774125920272) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465358) (lf 13825441870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 1062977069569114216) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190509587) (lf 1144003925214478352) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025301) (lf 810731504132325400) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 9371954898024021098554) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 9002947934765865107470) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3959660571) (lf 1597504) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244511) (lf 102258876825628) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 950350790235832332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105568) (lf 846773498377797674) (lf 2105568) (lf 2105568)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 7674674290458467172394) (lf 90119)) (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 1432213954964701214) (lf 1008908577555300380) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6510321693) (lf 950373879980359692) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3326251) (lf 1044939579771912254) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 1144030862041055267) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455614601) (lf 86869740617758) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 1071972721200316458) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671497359) (lf 3473761) (lf 10671497359) (lf 10671497359)) (node (lf 16040419471) (lf 918813493921579024) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717255) (lf 15033401440) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307900154029) (lf 1099008065611399276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801155093) (lf 837759151089598488) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 7600896311467144855576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1008916274136809536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040503) (lf 846773496901402644) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1597579) (lf 3293453) (lf 882808892869345328) (lf 1597579)) (node (lf 10551960982613777399830) (lf 98964368547892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 927853678659469340) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 140751649488910) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 3522875) (lf 1099005865044639848) (lf 5033517067)) (node (lf 59926672416811) (lf 684626316519211024) (lf 59926672416811) (lf 59926672416811)) (node (lf 5167996939) (lf 1008893186271871006) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 140751649783858) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3441009) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381414416) (lf 954842294161932304) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535523123217) (lf 7600896326860307644468) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718439) (lf 1062952875280138248) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813074) (lf 286748) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974287270054) (lf 918817895189413912) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728711) (lf 1144037459110920256) (lf 1728711) (lf 1728711)) (node (lf 1693417238545760312) (lf 1153029266679037972) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 7674674294856513683506) (lf 10000343173)) (node (lf 303139) (lf 113260637044800) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 98966650126366) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 950350791846445092) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3375433) (lf 8707908152260916215888) (lf 42334217707533)) (node (lf 130304812884139) (lf 711647910256951312) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 123157382692916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860233) (lf 129756533588076) (lf 860233) (lf 860233))) (node (node (lf 97316511015049) (lf 3375485) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 86871619387416) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 9371864822732938641460) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385143260282928) (lf 846770197829599244) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671546503) (lf 116553870237724) (lf 10671546503) (lf 10671546503)) (node (lf 32439015923739) (lf 954849988058529820) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 927853681746493516) (lf 5973286937) (lf 5973286937)) (node (lf 1711436586065690716) (lf 846774597486788644) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 1044938479991849016) (lf 11208302727)) (node (lf 125906229436549) (lf 1008916280780783688) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512007) (lf 7600869293167915466782) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 950360687585460262) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3375445) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 139647641436176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1015872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 950373883738456132) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 89619861569552) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 116558433779736) (lf 103915996995749) (lf 103915996995749)) (node (lf 680003) (lf 7822320309438543102010) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 140750105968652) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268876937) (lf 1144001175226703902) (lf 10268876937) (lf 10268876937)) (node (lf 7010609527555859234970) (lf 954857684640038940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 950340894362599432) (lf 1810643) (lf 1810643)) (node (lf 140204578889967) (lf 1153035864822644772) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 140750106214442) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 918841537910636588) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 112155286831132) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1098994316951322636) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3309873) (lf 140750240579646) (lf 110511187370117)) (node (lf 10994736881380117200906) (lf 1144037463741677664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 8265042151815214858270) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 116011094638640) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955787) (lf 3162467) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583311) (lf 1143993478645547024) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297862) (lf 8264979109117012951084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 140753864646772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 107212584779800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 900803493190172696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680007) (lf 954875276826345536) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 846774596413046804) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1089541) (lf 3293455) (lf 1098981674983522352) (lf 1089541)) (node (lf 10671579279) (lf 102265520652346) (lf 10671579279) (lf 10671579279)) (node (lf 1663171) (lf 1144026463994478620) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 950356288330924052) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3408193) (lf 140753327587436) (lf 13624254603)) (node (lf 26941055082509) (lf 774698303697944592) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 11543248940) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 950373882933149752) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 3277173) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289668610479358230546) (lf 10200776728) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750395977) (lf 900818886352961588) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976937) (lf 1153055654153191432) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 107214463729692) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 954846692208443416) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1630359) (lf 8265060189303468556360) (lf 1630359) (lf 1630359)) (node (lf 8389615723) (lf 1153051256911921172) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 1062952878098710578) (lf 11074117765)) (node (lf 1351843) (lf 116561319460928) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 112160789856286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 116011094540324) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3490121) (lf 9003074071839315427408) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8264852992934283558928) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 109963645616186) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249672) (lf 134154580099188) (lf 15638249672) (lf 15638249672))) (node (node (lf 114910844559503) (lf 3473789) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 7379409281792660979736) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 954862085371232308) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679219) (lf 846773496364531724) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 10939760668) (lf 31337759301653) (lf 31337759301653)) (node (lf 105016045559987) (lf 11543085084) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 1008919574550937678) (lf 14564368537) (lf 14564368537)) (node (lf 69827243663423) (lf 846777896021721124) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 7674728341350577111096) (lf 11208417415)) (node (lf 1026919682161262724) (lf 954875284275494988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 9371756724247253647390) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 950373881725190182) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401540) (lf 3490133) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879669903) (lf 7379508356586416799760) (lf 11879669903) (lf 11879669903)) (node (lf 8707854107422429315212) (lf 139651399532616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 140751649931332) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 878304191582781456) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 7379472332187444281368) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728659) (lf 918836586887086138) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 1153051256375050252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416393353) (lf 13087637548) (lf 12416393353) (lf 12416393353)) (node (lf 9224218816401005428890) (lf 900818886352863260) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 950356287525617672) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 1153055656032239652) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1153019372953288752) (lf 1335429)) (node (lf 1279038238836817932) (lf 1144021519279570988) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2089151) (lf 8322023452) (lf 2089151) (lf 2089151)) (node (lf 15101305037) (lf 950350790370050062) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3277107) (lf 140750643232836) (lf 900799099506311300)) (node (lf 102815948431499) (lf 83572547584016) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 918821193724297246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 950360688390766642) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706439) (lf 3309923) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731369614) (lf 900799098633388048) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092016033906830) (lf 9371846803936382615596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1153011673687425032) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416606359) (lf 1008889885857677336) (lf 12416606359) (lf 12416606359)) (node (lf 974919) (lf 954876376337989696) (lf 974919) (lf 974919)) (node (lf 7986913337) (lf 7674674278363839266836) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 8707800048277673082928) (lf 4630585349)) (node (lf 15100797081) (lf 1008913531397734458) (lf 15100797081) (lf 15100797081)) (node (lf 97926681115941660810297348) (lf 1144027563506122780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 950363984912433172) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 8560226103384309628990) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 900799095143366672) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 123156845821996) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 1098994319904112696) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3408249) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550840499) (lf 83567178907672) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395921) (lf 1008905279020466228) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449944113) (lf 6493992581253686394892) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080563219) (lf 10939269148) (lf 2080563219) (lf 2080563219)) (node (lf 3825639449) (lf 10603446300) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 927851482723237960) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 6494019616045590200356) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 8560226096787239862322) (lf 13221798021)) (node (lf 1351717) (lf 10939760704) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 10604216350) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1044951123033391140) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3457357) (lf 1153052362060709992) (lf 95117487743115)) (node (lf 103915460010125) (lf 98965710602256) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 123157785346106) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 17181409375) (lf 7315742763) (lf 7315742763))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 64325255864357) (lf 9371657641756916432920) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229322191048) (lf 1144013269855338548) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056519836713138) (lf 1153019370537369612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 13087522846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648923) (lf 13422362652) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 1144030862041382996) (lf 761931) (lf 761931)) (node (lf 14093884494345342271550) (lf 936852087592583204) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13745036271623) (lf 3260711) (lf 9002947957855609290808) (lf 13745036271623)) (node (lf 161635054706722) (lf 1144026468625399884) (lf 161635054706722) (lf 161635054706722)) (node (lf 57729259970569) (lf 7600896314765679738910) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 950356289807319082) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468647) (lf 9371756716550672252944) (lf 16040468647) (lf 16040468647)) (node (lf 61028331806735) (lf 139651667968076) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742797) (lf 1071972723750453328) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 918841536031588368) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 7527082313574408159256) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762089264516544363790356) (lf 954865383906115642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1062952875682791438) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7969822186296669536392) (lf 12483584058) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685099180) (lf 1008905279020367900) (lf 12685099180) (lf 12685099180)) (node (lf 2056395) (lf 1062965519663857672) (lf 2056395) (lf 2056395)) (node (lf 17249059040) (lf 140750106181670) (lf 17249059040) (lf 17249059040))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 8707691961886615994416) (lf 1335431)) (node (lf 10478164980977407000588) (lf 918841538447507508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 954873077803057180) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 116011094360078) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3277113) (lf 1098992670905106512) (lf 1138699)) (node (lf 8633913990596238000266) (lf 684626312492679184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 927828392979054622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 1044951123972915250) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 918813497142902800) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465229) (lf 9371954890327439704108) (lf 5436465229) (lf 5436465229)) (node (lf 13503584176538450182222) (lf 7674674271766769500168) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136316053) (lf 1144003925751349272) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577405095) (lf 7822320290746845429784) (lf 16577405095) (lf 16577405095)) (node (lf 1777875) (lf 1008922871206674496) (lf 1777875) (lf 1777875)) (node (lf 1693418338862825560) (lf 936852086518841364) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 1153049059767681072) (lf 2483200005)) (node (lf 15033680024) (lf 109962102112320) (lf 15033680024) (lf 15033680024)) (node (lf 112713432342661) (lf 123153624596508) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821465) (lf 1062965520469164052) (lf 17248821465) (lf 17248821465))) (node (node (lf 15944059559941) (lf 3227973) (lf 1153049061109858372) (lf 15944059559941)) (node (lf 103915460059301) (lf 79173158928400) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 12080119860) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 116011631607876) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3506553) (lf 9731956877) (lf 9731956877)) (node (lf 133603213615283) (lf 954846689523630104) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436416017) (lf 7600959377255090946100) (lf 5436416017) (lf 5436416017)) (node (lf 7315529777) (lf 8707601870102859120652) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893319) (lf 112163272884252) (lf 10268893319) (lf 10268893319)) (node (lf 12416614552) (lf 86865713807388) (lf 12416614552) (lf 12416614552)) (node (lf 6510288969) (lf 9371900862525073948744) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 1153014974101405732) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 1153055656971763762) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 139651063988288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912860231) (lf 6862999530218191224862) (lf 6912860231) (lf 6912860231)) (node (lf 1876163) (lf 140751649669156) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3440975) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 113259361976336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 13690830912) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 1062965523287736382) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940553) (lf 3506559) (lf 14026940553) (lf 14026940553)) (node (lf 103916265447603) (lf 10201071640) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322158224) (lf 954865381221597242) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727329415221) (lf 9002839847275296391180) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268893333) (lf 954849988058570782) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 15033171996) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 116009886015530) (lf 1007691) (lf 1007691)) (node (lf 141304358985919) (lf 140750106165284) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 1153051259327840312) (lf 9740205138888510980100)) (node (lf 1368199) (lf 1008922871206674467) (lf 1368199) (lf 1368199)) (node (lf 99135754527527676485877768) (lf 918821190502973470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 950367284923760682) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 12819194023) (lf 7600896307069098344464) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 139651802185806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 1071984268823871592) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801122323) (lf 1144021517400522768) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 9371756720948718764056) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 1144016568390221882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 1153055654555844622) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080595987) (lf 13423370312) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 900822184887795740) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 950352989259120652) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 8707655929791062081578) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 8707691958588081111082) (lf 155655)) (node (lf 10671579275) (lf 1335420) (lf 10671579275) (lf 10671579275)) (node (lf 1564859) (lf 102262903357468) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1044951121422778380) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499207) (lf 3178801) (lf 1062953978281427006) (lf 110510650499207)) (node (lf 10994736881380184383522) (lf 1144030862041055299) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595147913) (lf 1144001175226941470) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1098994318964588586) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 927820693310537744) (lf 12819161231) (lf 12819161231)) (node (lf 113813078204559) (lf 139653010145376) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 140753327775852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 878304192119652376) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 7822257240352062128152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729159) (lf 109959484866624) (lf 729159) (lf 729159)) (node (lf 974951) (lf 7674638249566820237332) (lf 974951) (lf 974951)))) (node (node (node (lf 1335443) (lf 3326221) (lf 936852088397889584) (lf 1335443)) (node (lf 10551960982613777399822) (lf 107214464319540) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 954875276826345500) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 950349691261059092) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 3244351) (lf 140753059151976) (lf 9597722763)) (node (lf 24741897609229) (lf 9371630615761105649680) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 1144001175227432990) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 140752455090226) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 3457393) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879686289) (lf 1008885489690476560) (lf 11879686289) (lf 11879686289)) (node (lf 6510223439) (lf 8264979113515059462196) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 140750105935880) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230218758660702340) (lf 1335324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287270038) (lf 7822347312344609701912) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2023635) (lf 139646433460288) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 8781587009179482718228) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 8707691962986127622194) (lf 11074084997)) (node (lf 319523) (lf 116553870213155) (lf 319523) (lf 319523)) (node (lf 125907840311429) (lf 102265185058846) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 950352990869733412) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3408201) (lf 8781695128555888640080) (lf 42334217805837)) (node (lf 130303739125901) (lf 7379409277394614468624) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 12080611380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541542600) (lf 129757338894444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 6641539518842936737816) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 927840487606960180) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657385142991847472) (lf 8707628891700623392780) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1302679) (lf 116561319460892) (lf 1302679) (lf 1302679)) (node (lf 67623924949035) (lf 1008893184392282140) (lf 67623924949035) (lf 67623924949035)) (node (lf 729113) (lf 1008918475039309900) (lf 729113) (lf 729113)) (node (lf 14020088513050675347548) (lf 7674647265562168016932) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 1062952878501363768) (lf 13355786375)) (node (lf 810742502000967812) (lf 109964250021960) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165191) (lf 7822230222052832739358) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 116011094556710) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 7600833256674315042832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 17046683712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 1044951125180874820) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 107212047613968) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 123155503644696) (lf 103915996995733) (lf 103915996995733)) (node (lf 1745107) (lf 900822188377571386) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 1153029266142167052) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 1144001175226966046) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1008900880973791260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 950349690455752712) (lf 1810635) (lf 1810635)) (node (lf 140204578824383) (lf 1153049058962374692) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1153049059365027882) (lf 1106053)) (node (lf 837756402512576650) (lf 954870334929666092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 113254932676636) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 140751649472524) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187435657) (lf 3162419) (lf 936856487249707076) (lf 110511187435657)) (node (lf 12550774955) (lf 139646433460259) (lf 12550774955) (lf 12550774955)) (node (lf 128106595131529) (lf 900806795214782494) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 936845485086998576) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892706443) (lf 3195235) (lf 13892706443) (lf 13892706443)) (node (lf 855780697633505422) (lf 7527172381168909221904) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8191291231262545068174) (lf 7527172396562072010796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307833036972) (lf 140753864745076) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 83418980840616371454885892) (lf 900827138058944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424645268) (lf 918817891968090136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 974931) (lf 1008918473160097856) (lf 974931) (lf 974931)) (node (lf 17114783975) (lf 7674647256766074994708) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3375377) (lf 140750106263600) (lf 872488965)) (node (lf 12819095695) (lf 102259078201402) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 954876376337989660) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 950357387842568212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3440961) (lf 1099009163579523182) (lf 11476787339)) (node (lf 59926672416805) (lf 810727101253779472) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 109962706092076) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 1044951124375568440) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3309941) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920815357093109794) (lf 774702701744455704) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5436448841) (lf 918833285130879028) (lf 5436448841) (lf 5436448841)) (node (lf 7449976913) (lf 7674512144379207122956) (lf 7449976913) (lf 7449976913))) (node (node (lf 1677910035) (lf 102265520603164) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 918844283468480584) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 1153052356423565332) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 1098981675117740082) (lf 13221601413)) (node (lf 1368227) (lf 123156241842240) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 113260301500446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 950363985986175012) (lf 843843) (lf 843843))) (node (node (lf 81000834017453136398098442) (lf 3539273) (lf 1153051260938453072) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 711647914283483152) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 112162668904506) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638233288) (lf 134153036005471) (lf 15638233288) (lf 15638233288))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 7600770210677578252312) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724066449) (lf 9371900851529957670964) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846332147) (lf 8707655913298387664908) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301641) (lf 13087244316) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559979) (lf 12080021532) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 1144027563506499662) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 7674674287159932289060) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 1153029269094957112) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 1008918479804039244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 837756396404949022) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 1062965521677123622) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 16040468651) (lf 7527082309176361648144) (lf 16040468651) (lf 16040468651)) (node (lf 8707854109071898083468) (lf 116561923440716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 1044951125986181200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 89619861864464) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 6862999526919656341528) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 927843786141843514) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 1153055654421626892) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14563877001) (lf 12080021539) (lf 14563877001) (lf 14563877001)) (node (lf 9224227823600260169882) (lf 918833285130780700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 950357387037261832) (lf 1728715) (lf 1728715)) (node (lf 9445881518900173848766) (lf 846773498109362214) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 846777896827027504) (lf 1597573)) (node (lf 10478164980977407000588) (lf 98966985769012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 139646432968732) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 950352989393338382) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803497552822404) (lf 3309875) (lf 1044949475376562256) (lf 900803497552822404)) (node (lf 129205167038635) (lf 6346364587667236257808) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 9371864810638310735902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 116011094655026) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892837519) (lf 3342691) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731336846) (lf 9371846788543219826704) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1712209) (lf 7822338316140471222316) (lf 1712209) (lf 1712209)) (node (lf 8523735147) (lf 846773496096096264) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405107) (lf 83571205734424) (lf 16577405107) (lf 16577405107)) (node (lf 581655) (lf 1008919572671742016) (lf 581655) (lf 581655)) (node (lf 7986815033) (lf 8707691946493453205524) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1409392645) (lf 3490065) (lf 9002947953457562779696) (lf 1409392645)) (node (lf 15100797073) (lf 102262903357475) (lf 15100797073) (lf 15100797073)) (node (lf 97926681115943859833552900) (lf 1008922871206674460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 950367283447365652) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3547567) (lf 1153035866567475262) (lf 1155085)) (node (lf 103915728511147) (lf 918813493921284112) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551710733) (lf 11543740460) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 140751649833016) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 3424633) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 900803493189877784) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 98964368523316) (lf 5436448785) (lf 5436448785)) (node (lf 7449747505) (lf 6789140486433576091660) (lf 7449747505) (lf 7449747505))) (node (node (lf 2080563207) (lf 4496818204) (lf 2080563207) (lf 2080563207)) (node (lf 4362543129) (lf 774706000279355420) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 9371873840927309676616) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 6789167521225479897124) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 1153035865762168882) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 8322048064) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302198343) (lf 139648580960286) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 1062965521542905892) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3490125) (lf 1153055660595642472) (lf 112709673787531)) (node (lf 130304812884133) (lf 102264245534736) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 12483264570) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 17181696188) (lf 7449960491) (lf 7449960491))) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864341) (lf 94568200896536) (lf 64325255864341) (lf 64325255864341)) (node (lf 8265082710607389065360) (lf 900822184887844922) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 846777894411108364) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 89620801388574) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001394393267) (lf 13690830876) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 1144037459111149664) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 1044938478649671716) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13745036271621) (lf 3309863) (lf 1153035866164822072) (lf 13745036271621)) (node (lf 1324114368157466630) (lf 954876376337989667) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874249) (lf 7822257243650597011486) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 950357389318963242) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794823) (lf 3440987) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819243151) (lf 837748699823554576) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465414) (lf 116562057658446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 1098994321514725456) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944596496403) (lf 1008913528579162128) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 7600869289869380583448) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 9371900854828492554298) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 140750105985038) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 12685050028) (lf 98964368424988) (lf 12685050028) (lf 12685050028)) (node (lf 1663131) (lf 1071972718918615048) (lf 1663131) (lf 1663131)) (node (lf 17249059040) (lf 1153051258119880742) (lf 17249059040) (lf 17249059040))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 9002839867066505691184) (lf 1597575)) (node (lf 1279072873654419468) (lf 954870335466537012) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028272) (lf 1008916274136809500) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 950363984509779982) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3359035) (lf 140751448539216) (lf 1006739467)) (node (lf 1417261) (lf 7379382255796850196496) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8265096195010743402526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 1062965522482430002) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3342703) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 8265069165716397735952) (lf 4362477613) (lf 4362477613)) (node (lf 44535523155985) (lf 837768491032854580) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485263) (lf 9002839845076273135624) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 1144021517937393688) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259559) (lf 900803496679899160) (lf 12819259559) (lf 12819259559)) (node (lf 1777863) (lf 116556554731584) (lf 1777863) (lf 1777863)) (node (lf 1693418338862825528) (lf 1062952876085444628) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630683653) (lf 3293461) (lf 1153051258790969392) (lf 4630683653)) (node (lf 15033680016) (lf 109955995164736) (lf 15033680016) (lf 15033680016)) (node (lf 125908377215173) (lf 1144037459110920220) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821457) (lf 1071972719723921428) (lf 17248821457) (lf 17248821457))) (node (node (lf 42332338626565) (lf 3260741) (lf 1153051260133146692) (lf 42332338626565)) (node (lf 95119232770189) (lf 1143993478645252112) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 109963242962996) (lf 51132458639373) (lf 51132458639373)) (node (lf 860263) (lf 116012436914256) (lf 860263) (lf 860263))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550824083) (lf 1008889885857382424) (lf 12550824083) (lf 12550824083)) (node (lf 6510223377) (lf 900818889842688052) (lf 6510223377) (lf 6510223377)) (node (lf 7047094321) (lf 1153011673955860492) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253527) (lf 113260637044764) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 900806791724777500) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 1008916276016054344) (lf 794713) (lf 794713)) (node (lf 14020088513050675347548) (lf 846773497975144484) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 855787295641944120) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 918844288233209928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302181895) (lf 810734798640676894) (lf 5302181895) (lf 5302181895)) (node (lf 1876131) (lf 140752454975524) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3457359) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 116557896908816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 13825065024) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 1071972722542493758) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559497) (lf 3539327) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740197) (lf 109961363914776) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 1008908577555349562) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 64329148440629) (lf 1153022669072302092) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10268893321) (lf 954849988058832926) (lf 10268893321) (lf 10268893321)) (node (lf 138001528610987) (lf 1015836) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 116011228192830) (lf 614427) (lf 614427)) (node (lf 141304358953199) (lf 1153025969217847332) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9740205143286557491204) (lf 3244331) (lf 1153052358839484472) (lf 9740205143286557491204)) (node (lf 1892519) (lf 1008922871206674499) (lf 1892519) (lf 1892519)) (node (lf 99135754527527676485861384) (lf 927828389891932190) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 950373881993625642) (lf 7047258149) (lf 7047258149))) (node (node (lf 113809185431691) (lf 3375457) (lf 113809185431691) (lf 113809185431691)) (node (lf 11476983951) (lf 837748703850086416) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644899552838074382) (lf 123159530176596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 140753058463827) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944596496389) (lf 89620398440472) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859460773) (lf 837753097870065688) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 918844280247222336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705476960436) (lf 846766899831537684) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 2080595979) (lf 13691805772) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956063) (lf 918836583665713180) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 950357387305697292) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 1153018273038991402) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p41101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498e2b3857ca4c3242448351c58dba471292fc1fb043149760eb925b843249668f78842a3c307e40d891e1044943ce87981d6a4af06c490b525587f2107a04dc52b1961026604c800f0135494e42b895524a322ac20f524f8d52493634686caa497105484652498b1618c2923c4151971491639087250ce9490e20a87eaa4830c041f2523f830647f62b191fca47b1a3c3be523b866a0f9291cc7af0f8548d630f9234a46f255447f52018c3e480291ac63111fe2554900c85712a64802901c611240548ce4848853043148162dd8563240948c620e922f920e2424459522d91fe48ae4aa8952a4530cd41d35227853619d2901c3ff2405489613f83aca42308649088852a447170431852218fa2254c4aa921f9156107290ec3ff0c42180c8f19209128e16244a489010c61486e230849ca43325244a352178c420fec1008224a42b252c4748576a42723b4908c909129e1f0a907c8e71292231a906c7c3220a438a474c93911d1482e2b185b50aee443487152098c3e1ea48f187d1240f251c4a48956a40b15dc0eb88e71292210a901c61f0f52478c4a3894910b2255c900c2250b321f428ffc40b0fd547f62bb91fb91d224e44278218a3f31f0c3189105a20a251a8fbc0f5026d47d62f087c2a3e71d5c3e1485f9212217a8f8c3f9044947be4a4884ca3db241c484893ca3d710748f4c85723cf255445551e5837e1e441d351e38f521f0a8f0c21923bf215c8eec955109512be25785faa3b7185c21c857e90df0edc2e381d88d7301f4437894110291ade35c86b70b6147663dc91d78f221faa8eac2930ce9474e49e88479212211a8e8c221239f072c11d51cd8156038a8e5c7cb0fe5472614783f6a38f2124431516186e6458243ec87d12862224192425b8d16010412d51bd8d3646f28e2c68d0e19470e14f870aa3831a5438551bf827e038a8dec57b0efd1c4637180ab058e0a7213ac6a704e903b634a871081d303a400880eca377055419451b98d1a46de35786c8a363094c8d851b58d361dda8d9c6d7235d09de02f8245236609dc321864b04b246948d751b3848a21bc43889411286218c43e82590c8a46ba8d8c17106de44da8d7c0a3051146b6309858084eb091413a51ab884a130421b51a98d1e1dda8d3c29f07ed46968a08862918323f446051a3a2ba218a8d0c4d509c617ea8cfc17100960682381c6d50e05467615c829ca33711940155199814203428cbc4250ae210d28cac1e70341464e04f811f0191464612282a10509463e34290dea31b1ab4364518b8b9616c28c4c68d0d91461e0b8918580a615ec0d451838d1e1b228c0c03922ff19fc86f46e780a61b9a8bec6dd0e1545ee106820b005520864a18820a2f321fc402912a8ffb1ff40065177848e1a9c13a5175823e0c928b9c20b07d145c6123832ea2df21bc4a0916d910e0c92400c801001945ae34c870aa2d3092c3a6832e88a710a42708452a2cf10943438571086d4596126805106fa09ba447c83b1262208a424c941111d204e4098848a2c717d4275492f901624ba8b0c1e70779457e2148452925b247449647ff82d61d3412588b90ffe223c198512f849a013416a826690f721ec4a088b892370934897480f901e246a8aec94110dd456e12680550d3e09b28acc681084a00ec26084370eda1c0a439c6a90d9120164028872a2af455436a8885122f195440789168a1710ac035850b0d6611a28aac6d5050d454e38491518dbe1b842fd514f8ea21dda8a6c8712297250c43e432d82d60cb244ac6e30e15201e4038894a293450440f51478852015434f844ea28b10a402a869f08a1450e1238274907f0634405c80b107d45064a0887aa27f1b8c386513d90e222464a18890a277092c003833089df168c1d544e989de179c27449198e06034448c882591fa209289cc823117b24c445e51378ea20d0a89ac05f04f7091c13d5133849a015434f826a90cf24c443351318d0a00f412f512f8d3a1d441a1801304dd44b640f88b901a2062c21b4911900a244432a471385b61c3e38786590e2544ae124805f04ed44a64aa8856a24f1a4436351238ea20db43bd4b11962214f429791229623449c891851d1621449e29b852b1b51449629786c52189448e58c8523161d09e602e8278a2431a4c363511f8d1e1dd288ec7850f46446e2108937127222ba88cc6c51895232e49d86cf9252232a366c6cf0cae1b3288bc6230ace17242d851158c46150c253850ea227189487e507981560ae4071501ba0361cfc39e9078a037406c39c901ca2231b9439547bd8f7a1eec33a449fa1d608c4103802a84f31a9413c4499893e167c24c46e7885215ec34d84528dcb1b9c37285faa21f174c0fa510d9202442e4a488e6a21323a449c884ea20f2134882c9491201238625184c49023204447051038b9e188c2a390fb21fe179c3f186408b2716642c987d0a203189423084a70a82143a87fc6230a8e43f62308512a1f7118431185470a1d43e63dc87eca1ef188c2a686150c8143d631387910f721fc418283ea8ea71ee43a98342a1e7215c4aa8840a1e31f44877c85f12122572876c1fb07910f9e37685fa87cb0f9c2fc83e4a1d707041028230a1d31a3c36350e787661072872c7330e5e4282871c61b0b6a17fc31850e18c0214d426240ad815202b42fd50df848a096a86ec04b01c9) (ReplayFast.packedGroup 6 0x1ebc3c292b681372f3404d83a507e916060c18218874b2b4c62181f9195a026c65a862313d627b465b83f725aa0cd420391610c7246b465c87910f721fc48f48b57258232cc2b387210e4a32a41d383a503920c041f7820d032e4ba42c04ca98ace32a28f5c62123d547a61dd91e4a35b32d40fc92d5235a480c5ab87570ec632cc8ecc567252145862038cb503f24b5431191d9197246b490183ff16ae1d5c3b18ee3252632ca569c09b07ea071c656809b196a10249738cb707ee0cd4569863d0c72458465c879124d60c2c1d651618c2232d411a8b57076e171c4f589ed0f0a4bbc65985670222042c0cb85810eae408e8f18cb18f4232ae968894695a7026c1fb8cb7081232b465a8623046a2d5c1db91d919721e149778cb30ace17243098ad3195345841ba858095a732b465a823516ae0edc11b8ad306520c8c810409b995232ac656902316ae0edc04d8c43195f0fec0d8841d23d2485a04dccad013632e465a823715a64bd431f83290646409c295853d196232bc08b872921fd4bd66568cb5046e2b4c1918329205d408e6568ca91956026c65c8cb5046a08e46218ad307f61054194832320454bce87392cd25af48644564ca9979a27ac04d8cb90f2232d4311840b0f721fc487a8c4323b232dc31c863f0c7a32b44f681f925ae2d5c11d85c7076e06c49608cb30ace4bc4654833507ca0fa4105820d06020c1417783ad0392065c015857f0092013c0b152f18c22060494092e3a4b2075a96bc09b197232d4311840b23b21e4431f863d195a06fc11c8ad306520c8c8138e8d0a5614f42d88cb108c232ba87ac40b041243d497352b7880243c630f90f09e47171c96b409b995a026c65587850c3e0ff43d987d112a625544558cb5257e107c1db8b5704724ada04dcbcd195a1e1465a89eb13da026c6548335196e184497183e525923c8c5ab83b7235a310c0e3820925ce0fa405785f105fe04441d685a10f261ef49778cb3032e1dcc2c052ef8b8e18442b181830ec615dc976c08b0f41488630f92209e471e1465a823518860ffc90487570ec63c8c65952e3996e18443c28cb507f210249048c430eae1d8c8d68cb316ae3c8e0ce92e2813732b41d98345196a101c791905f20d60ffc31f8c4320c64b9c11b811701362b4a791ccad196a0ef40f682350472310c56983ff211a3c8c31f9083065204bc81152eb8f524b92962c56303064b12974c7710ee619d20cbc19f032e00aa973c629038e082411852e58eca4aba970c6c508f94b760fd9280a5b316b42d583a6a573189c95c5247894e17ea65accb51972189c92383f52573102c95c4cb58f0a491c65a8cad0b7e186c5e68605252e24044a48947196e0fd41fb91e3252a0cd43ab876307f20ffc6598c430ace18a40e382090462041412183bb033a1734970838aa48f4b7465592d90f22189c9238cb50c362f34302929712022524426894724be05d465b92cd24721d8c654875719664b8c11e8243038e041411885f90ff61faa971c567077617341c792e1a266160a96fc38f07260e3296ed2d90c4e491c95c52d9996a32b430d8cb90f0a4b7465587b307fa4b6296eccb90f0a491c65a8cad0b7e186c5e68605252e24044a48947196e1fd494a91e31dae0ffc3b28c431952071c104833504620f9417f810507460eec12152db837e0eec1d183a70b42021413e81f5033200aa923d24707f232d430d8785080e32ac3d992d98fa2254c4aa88ff252e2f3294ac61b0c061ea494a48e78c12239a96bc1d723a61e8296ac5c90ba232cc9608b56a5a7062c305876923f94b464a4893487470e8c2d783a4a4231d9490852cf90a624244a748e78f521e142b185b90ec6239a966c7af25971d943e15283a5061e72878d0f104494b262f485eb07d14b1e2b192c58ec615da961c40b23b146b60fc92c1196617240d88621076e1e141ff87a90fa246b449c8958a58318442e38763247d4afe3c283fd24414af611291e9084149762e3860b0306497295dc61f0f0a0ff43d983230fa2479e8f3841ea5731fec8ec52b786462b4a95ac17504314ace2e69268a453102c91448e78aee239c4768949121224d44ab894f0f3a1f3c39687be8117442c49a40858116021401552b18f0a4822957c61b0b7e180c8fc48a192922282956c9350f414aae39092a6a55348ac49952a78f161e3c33a52a58eae1e8245ac8b711694a8e4ad88df9252237a870d0e12543177c10d529f80f207628d6c5c7126e21143d081d70eae1d8c8d6856719654a761918422a537060c0eb52998eca1e8294bc5bf0c0a18c294ac7d1245a18c2949c613252306742c0528f8b864a3636287a2a44f1ef4913528b86ae0752316c5bd0a7218b2944c10722014a1e2b585faa44f101c1f483eb0682489a942c6af0d954a0e2ca847ca35b05d40c191ad19654a060c08218a4031a4c13451dd84324774900527f82124402911c60524454926082824290af22ac45989551212215c4839249044949f62b391aca4f7488c0d8890b044a218645b8860a4f318142e0922303ae240c93bc939108949d637d90d8a4e725244a387c4a4e322ac45989551212215c48382250bb218c28f5d1eb0449479e8f38952a46f48dc42b526f8f6e1ed433a526d8ad61ed43aa526b8c4e1ee420887f0a4d3159c30b8580a4cf159c2c0457d887215f2932c68d0e15)) (q (ReplayFast.packedGroup 6 0x18242bb920522161664956537b8d8a41c29bcc45726ef128c27c53758bbe13e29b9c62f221a15da9b8c1c102e54dbe33f886721bd4db61fc8230a6d7202447c5369a38e0cc29b3c7910fd54c1e348844e93d749dc47e85c7260e27aa9b2c61124714d8e1df83f4a6bb02ac075535ba6ba1e729aac8fd26aa4d6c21787570b094d8602a869f04dd4d7e8f68634a6bb165423c535b8d8a1e929aac8c911fa1b1423c85950f454d4e25184f6a69718149aa5313866a0e8a97ec4c30bba1f1294dc053089d48fe91f80cca52f0414973527989421bc427552718e3613da91fc803104548369a984e6a4170114024857ea3c307248d7c0670b6146ae3098640a33b070c01551578a3a1bec26184f711b22342896c4252259455630e934aa2630ec494d49558492455a4a4c60b25f9250e301920c9283186c93c49398c3649c249bc62123c124c6305923e90af186c42b47ff86961ffa24fc629093d0e9610083a492530804989491f8bfe482a48ec6112501245630d9296922709448ce490f848e46ba486c68323550cb6125832c921309248aa48b7848a44c2113c621044d09ce12382728c6b186c31a433184960cc2197c24b065d0cce125833285130924144428584920a12145c24905150a1e1248286851b09241464433884a10ca21ac425086910de212843684b3091412c425f848a097a27cc61d09f115de2b185768ae7158c2b946338c3618ca3e8c61f0fa108ae310822a8447188411142298c4208a23e9c61f0fa51f3e30f87ce8faf187c3eb44ff8c3a13fa27ec61d09f913de30e84f689f7187427d425d848a097212bc24504ad229645b88a491e724244794837921220da429c90910a5233648488cc900724c4401483b926220ea40cc931103123de4a188f69003250c40048bb928622ea432c94310c9235649488d4906b24a441a459b9272166a47ec939126d226649c8898901b252440648d39292234a478c95511e1227e4aa889e915322a448f48c39152230a416c8fd1059206e47e881a913b247444e483d923a20f247dc94111f51ff64a087fc9053250441446559226195247dc90d0ca923e648a865491ef243c32a45e391f6178a47ac8f70bc523ce47c85e291e323cc2f1480d91ea178a2cdc8f10b350036406800c9007200c00653598f0a4ade3d98201256d4d5e352827a8c5b186c31642258c4208929aac5c10c5f186c317457d8b96185c2be47d58c3e1f528b3c03f22cd46ce12491b2a2471a74891513784a644da48dc36d123543e631390f88ea7094c3a9426f849a09ba136c24d04d9112e214844a88a310a422847558ad61d520b9c56d02e509a6126826884d709341354267849a099a320c6230c8116162b385848aff159c2bf45838ace160a258c42d09611136214844c889f10a4227450f8c4a143a234c42b08d10a76128829c8a231894288450d8c4a1432289c6250a25145631285148fe3189c3f847e98c4e1fa23f6c6270fd90d0e12983428fd7189c3f547ef8c4e1fba973c40925cd49b63c5926c8e23094438850f78b9e43da875c62921d54d4e0248096a6a3071c9a7c413046318a4118534d88c616c29a5c2230bbe13e29a4c4a709d54d1e95487a0a68b010c04853438cc61b22985c18526154d0620481c7074d4cfe37884e8a42b1db490a533d8c22497a999c76d26654cee4a788d79212235a90ac5630c22485299cc8ed129d4cde0fc8218a66b1ea430887c2a3f3186c8fc52158f86062c90a51ff8c4e1ee48ff52238c36488a962c5c70c224b128c6c499092e1a3c8c653338c224bf2318c61b0c614cc63d792ae874b06c41d2532f894e4cb630a854309c94c9e3c287a90c221d94993532b8f0a1ea430893298b721d8c993c7a1126a251e4a489470f854c9649a879ca64718840d88224a643182c0c1925ea4030934900531f82ea499a98ec54509c9232649c88c8a637242c92f8855916e215298cc60b0306074c92c925ea57f187c3d992bea62f1e8c499895392aa187c4a987d0912724c444953158c0a1ecc0fd8401246b48d42c5858921e1490e313879124854c4e2df87b3080248d28ebc629082e475a988c7cb0ff143f631490fca61f037401550fd822e43f22bac5630ae94a6e0c091dba3b6108a422c1d925362112986c1810c164c2e3b49204a613182c0c19204a57b188495e53078b321e8a982d1ef11594c0e3058580a603115c23e51fd8c1647f297fc43108f14bbe1c392ef07114bf60c591fc9013003447e88089887102c621527b8c4249ea97dc68d0ce94be60d881d6a3e318848f852f7841a12ac2fd51f18f0216648f883a6a5eb02dc0b152c38c4e4b0a426c9011292213410d52ef80a209aa974c1bf0b614b568f78830a5a324dc94dc93917994a4e08490fa995332a449d48ed921223b241cc8b7107123664aa88d8a523010c0714833a5221d1a0edc833026d074e0ed858b03a54a469158920a49317842eb8218a45f0d4410c51db83ae46b693b88aea2c314a4302861b094632dc417883512aa24a446c890509f2161c3174cb98ac616e40c587690c1615da2bec5670af932de061851f026932d62b391da996722d42114cad8c364a5c91790e699531d1c493c929124d310e19a91e8979b22bc2114ad38812071c5694b5783ee0862569c20913db18a4924823093d716ec94d4907920e24244598422874b) (q (ReplayFast.packedGroup 6 0x54d605380e4aa671d5c2be50e19202234c8f7860521c154c602880550afd54be32f80150ce206843bb9266a6bf0fe438a90f8a51b16fc29c935f251954b62e381d6aa57177427b552991fa4a3aa27c4a30e361324a2787ceaa4f1d44a92c6950eed547e931951f24cd548e3bb869b0afd5486933926302e2547e02981a0aa3b17a42f583eaaa3712b401555198a2614442d695178bee08c265ac5cb19695456436825ca54b4a942c155138096013c2bf5511a54e1fbaa87c0fd020200aaa68c04d29a1543693792ab8fd64aac3f6410388ce040c287550ba34609ea48fc76d123d4e462ff9390aa1321b42195371840a4dc2a83c7a119561f22a5ac1b12969003605e800caa0b240491152e38302181497192dcaa07140c2ad550180860392950d2a109914f2e2dc93caa9ff16e49695205830a4812a7ec28f07c953ee2fa87eca71f1c6c3ea41c5838a4e3a938c52f0946115c93854f98b9e154c24e54f78d8a3502a7ac1f9264553c637d94f0a9e7030c307821aa9e31ebc3e25495896217ea115d495045553be3b29330a9db23cc4a752058c124812a75c7b70fe153a64338822a9cf1c043e24d4b8eca1d8c6a554e1a9c253a4a738ffaa9d30a841568f44a9cf0a9c7a654e19f7e53847dc54e585420abc80554e3855240aaa70c2a31e71537e02894dd8d3a09ba356c5bf0d5943ce0d890f32645536e2eb8630a9b348b431746ad8b72171c5d546ab8d5a1aac2d854d78a1e0c3428654d58d3a1deaa69c2490542096aa68c69905b209baa67c7690c0e4bb2a66c4310ae9532e99c91e2a99332ac8f154c78ed22bca9a3c7650f524d1c3e851eda3da18baa62c5c711fa49dc3d1859903ad530e0518284a9830a3c1f554bf851e0b72a5ec0f51eed52ee8a58888a97307ec308821aa96f14fc31953378c0a4cdaa4bc605292e2452a48d491092952d60c08940a96707ec10d54b18f5210049b292070fa152be92d81d4a21b07ec96941aba21a32e20d2c1ab00260692a56c117220152ae3b187a0a953182ca4b90e2a94f1d8c3e154a5a4322162a51c1fb25814e5607a9394801b030c05c843311860032a50c04d01c5527e057802a80eb245c03a800ca93b140c2ae516b8dc645aaa4dc16109cd52668839222a92f24048f79336a92b4f7c27e54938bce19029a2c06526895246024915ea91f10b42fd548d8ec64abaa03c765280d522e34e8774a91306b41d354878ae6521621784e6a90717fc31754818eda48e2a3fc5af046151f613e802aa8f71e143d054798d2a51de36e867491f323e44608432a8eb0cd4a39c7b907d151c642381d8a8df0c2c1d5546d8f521e143df879d0e5a1f3aa35d1390865504607a941109f551a607a8222a8cf486430487c2a8cb22f421954038402500aa31c6fb17c5518612f886d918621b2a2fc7230e3e19d2a2ec697089d512e3f487eb0e2a0fe4a2584fca8b723344a7545983f20892a2bc4690b6151563bc90b2a8a725143df545181ea4e82a27c8d712b951363d788f0a897238c4308226a893212c89488d9282f505c111544788ce045488a5445a1d2429aa21c765216543a634790e92883198c3bb543f8d36112a452c3c9114a2542a1ed3372877441c318474f8e9e1ddaa1cc0a701c550de3dc87f0a86b11842865433a3de48649c354318bba1322a17c8fd11924d6aa16c94f24c218caa15c4a311e150a6027844ca84f013c34d8450a84b115c9a95391a72215daa11c4510d2e13aaa10c231283f042c088802aa83b0d043aa541b8b3e16b40fa5283919223f494154198d3e457aa0bc59709f1505628d9352a827165427c54118bbe088aa07d22b11b21ea438d87cf0b2a13f2a06c6dd0e19502e217875724c550262d58514a80f0ed43d052eda5da15daa02c7150f9d500e2009322a8031ca43fc53ff809e113a9fec4f725461f3a9fdc0a701cd4eae22b80f527564fe6464847ca7ef071c3c88417074d4fd621781750afd4ea62e287570b0a10bc23f93a908f54fce2cb81d8a7e318fc12153ef8f22105c3f853ed89924fae46a8850a7d3018404953e78f524f4e3c293d2a2ab03d48aa53e18df64f829f2c093003606829f1c7b90fd54f860618f6ca7bf237c42e53dd830a48129edc5030fe14f663d487cea7af0ed40eb93d58b321e829e9c71b0f9d4f4635e849aa79f177c26253cd8096038a9e5ccb90ed24bb29e4c78d06721d529e3c5dd0f9d4f162f087d0a7870a641f551ab8b9246aa9e0c33525b14efe4ab921926c94ef62e393bca4271ea4308876324264b129dec3b5264d4eee46f84faa7731ea49dbc7850f9d4ed61048230a767011404953b1804206829d7c68f21d2198c3ba53ad8e521442907c47f241e15ca9bfc1c326fd4eae42d88dd22a94ea62cb879903b14e9e3d9931f8f0a1f42372c757263d1426372850909614e96230850ea74712ac27352958f0a4a529d0c45709f14a0e3b186c525054e7e2178572a33b07248ce539d821214429cdc1b103f2088a9ccc7a90f7d4e5e302863103f223fc9cad12904454e4e9168630a723442c480863092572404317481189ee1d04408892aa5c3115c970538f838200aa9c6c78527171ea43e853898bee14529c3d2490f854e1637d8744a70702d4015538192961f0a9bfc33702e54df634d844e8117022c2b9477f894e14323bcc77f0cb61de2956c5bb0ec6) (ReplayFast.packedGroup 6 0x421c80583c1209959fe14e865904dd59f621585690b6159ee06a80db0055022e2dc808aabdb462434695ecacf30bd417887f0acef040413e9664aceb41bc83e84c11ebd59ce19d8173837205cab38c1bd00e159be129824f075159b62d3856b06860ea2b35d025205a59a62b88f84accf15c4859566588ca01c2b31c0610086025258fc5370a66147458f56618ac6181c40649c39386271c01546558d8a2f52041c8070ca90206040800101051e7e3cf85890f49022e04587a4a89b0804a26565b87fa596ab2fc78507fe48229d2c1090a924e92b2ec6fb0d8a14bc25184571021596e3c286070ec64822a67c5c7030a533ab2cd3390ae5144e08487290a25232e3d288cb08f1533630394cc8cdb199c12782510cda1cac18855738d8a2d7a80dd01b2ae548163b69204a9e31834a7849438eda250a489c6e312250a061278280acaf0a8c82355858a4e5612b2ac68f10e555960229564a2e30d2c8b853738bfe4dcaabdc40b2af5538e15094e2a8eb102ca3a520383f2480ab0bc69b2c2d594e3549188aaaf1854aab556f815655bab28c04704cd096e122825a921b00ec48648e78c3e239ab0cc5c92c31537e1c194deac9f1ecc1fe931eac9b0cf4936564b86560f2c14182e306ca0b82b24c5b9242952a60c594a8a46b1ea41ff9234ac8f494c113551b8a261444233951aac8b18b429c89052c87249c3a4518b8ace462a284d1290c421ebc90b82010b2223c2058c5fb01621422914c7912451408e3c29022ac83019c2418468a2af128c3069156ac7f0e3c1c287510ee9485699985e1242958f62519044ac77420c20d9062ac5310a421586650cba172cb145639a0ce42ac1aa8fd8ac6b58d450f8763144d58de332865d0d9158d63b48765150558ce37d86fd1419513e28e944ea65b10a4216932cac6317243099262ac5f10b4215854b0212143ab16c429085a18542a884e4ac5710a421586650cba173c2a996298d921252b13c76321ad5896214866f0cba17342bf9263033a1ddab11d3390f815886362898eac3f1004b0ec7d12c37166411243dd87ba17ea974c6270ad210ac535c79125d12986535851b0a5a2982535ca6b0a42297a426c5ff109a520a801d34b220e4b727abc1c70755244e15d870c8fd30abc15482b3202e400c7ab80ab122512b61db952c81ff03fc256850e8dbf560c38486df0fd14e1629b9384ac33184c2bf56178af61142498c5bb12611f2619096168f831f042eb87c8ac2f1bf43a252378c6648dc113527b8bae178493d55cb8246572a229c04f0d2e114ab0acce10ec63392b09c6ef0ce909e61238278a38f471c19955f7abee0fa29a2c151268958460328090ac1f054c071555f8d16557aab0c04d2ac15836349960b809a09aab04d5bb10fd581e8d29592ac0b1b5c14356038e9a0ccab00c2ad01354da63a69368abff206443f55fd84024c8aafdc6932bf3011c13555f785d60fb2afac3fd18e557ce03e95f1903621aaaf7c6cb2bdb198438655eb905203eaaf4c367074d574e15695d29a1f130468755b1ab620c3aaf3c0d9005557962488094abc745248d942818cca0a04015547d852251f2af0c87f2bbf1a9c02f880504f55776433889304be576e3238330abb3218c8a091b2abaf469412f55d58e9a05ac19855d38e9a05ac9b4c68926d1574636a8288a6d34da412f55cf808a0252ae6c11d2b97016c03d55c9a34656b2ae3c5bd1b055716a7480c8ab87209406455c18f5248d2adfc27d270556f62008ce6ab7720148a155b98e9a224c19855b780ba567a197c3c1065d56d60518288ab67017413d55b18d6a1caaad7c6d7051156b602f959eab570194015400b8666002c48b55a980be09caad3c3ff19b1569643195a3a2ba09caad0c6dd0e55567e353827aab3b1c1433a559b814e04629abc05f26ad56662df8634a90716d4a415597909a18caacac061023152ee05194bb0649564e01c8256ab234694144558f807610cc89c80caab1b0a84ac5c03321bd562601c90deab0f122c8a354bba9760a22a9ac8c31039411e0508288a08b115c29084f89f8f045c9734f819f023e547e7834d20893e3e021813b2a693e067c08f8f06a63f1a7c0c34706923e027e4d04706a60d247e450479fa20d348234da98a6636a2ac2c51d0a4636b26d4c5270a7236a2ac1c6dd0e1156060a3855eaaff123c348804908a155f65c6857d171d55ee1f89474aaf3161c2cb862f246e0892a17c5c30d8a50baabbcf4d1f7e0acc81551718e9a45c2abac0490d22123c2275573a0e6406439d9070aae31b8c34c82c10e1955be15f804d01d555b636289baaad7053c0ae84e6aad311ac3634023802a008c0714cbf8d8a32faab3d02f1fba0ab47b25553aace554c7a282a91e71554e1559552aacf3d847ec82a7201529963628a64aacb07940485563803a007c95355618d3209aaaafc86704bd29ee53d85390a66297a53dca650a4629ea9b9c5b526e555761e0900caab720e44855559818604e2aabc5430c81555634e8268aaa70acc7dc5551809a099aaa7c0ad279955360fd8948925747bc495554b869e3ec2aa4cfc31e7e0ac47f451eda3da1e8a971c5c125c5551e01081a8aa8b02b4a8980e2aa871a641345541809606a2a9fc015002e4a9a10fd4e921bd085610a85d9043d54f62df8630aa77180431755398c0214cc3175537809e)))) (q (q (ReplayFast.packedGroup 6 0x5096218972128491efea8980e48987130cb9b87beaf6b110490595132a62015a929d25304495ece37d8611018614dc10d969790a2215446a89512d2d509628c9424af630edc5b0579ba48a5cea93dc5bf07fe1e140d8968f24f623fcbcd90f0af5f16fcbcb52c78c124b1abc6d78d0f814d1e1d983ff268d5eb64a2894f289a521e47684a1290d5eae06f84e8af5310e424c57a78c1248e2bd2c3b721e55e8e3d796a30f855e8619180f52c8d54be013952eaf3f110cb1855cf84fa573abcec5d50f855e6e2ec8630af3317742ea92caaf2f180c3185795915e23f43cf5793830a4ab2bc8c8b511dd5bce3c896f297375e44295853d17355e4654f852315455e3e3e084232f1b1cec3cf56a58eca0ecc20e88af11fa4f54b5285d923d54f562c593d4aea35d448f54bcdaefe0c8c5e6578b8e525ceabc4c95126c95e1e1db92f8a36b15fc8da9266a5fb234c90c92fd2e6e1f02bc2c1b104454bf630692fcaf074b3c10d544981ea128ca24821aaf030a3c1705751915e162cba8577d8c1e5df2bbfc6c50b8623f43d28595251d5df6061821b2ef747bcbbcc8ad25395dde90c94f0aeeb249c42857638a5e5d8a4a4c5b90ed225229f6c0c327da53cabb9d25b09595dc628e8bd8aedf0a3ca8e494983f22522bb6c3fb21cd4dde28d9376aed70ecc66357698d8a33aab76c40b2dd95d9e3628cdaae435c84bab576588625d5a6a8c3ff1aa15d8e30384310d8a23aaba5c4a32e955d5e2dc86070ae55bde0de96f6a2371d441f74d518f0a4af42c5911a9a975d5c6a58d50a69b1e4c9a657618f225d7e2059436aebb189c0df87910776462c241910eaeb71a5c22548eb8b8623aabacc60d29cd5d5e1a28d4b0ed23742baac5c30c0e10c42b9879908f15d0e1d9820107f65d0c2c591eaae870fec10083b321ce47acba888aea5ff14bc97f535b8b9e151c320444fa28e5d0c22748eb8ae623ac88586cf126a4d6a88dd11b0f411bb637684b091c3147c470575387fe4e322c6c0f509461834310820107f61ebc113858d10b21644406575191fa4f52ba7d6590f815d364919384ae97147c27c5749ae6e132a93ec5c924f95d1e2e784610a8e125a8cdc42b23355d1690c87c088df11bc2cd57438d2e0b7ab88c7652e215d062e495132df95cfe0628f6cad331e14b4c54918a8e11842e7949124355cf63628d2ca817208440b47a591fa23243d2940b08f15cee3c884150fe15ce63628748ae0f0edc2e3878507fe5c1aa67d4cf12691636310858ca7bf128c28e84c28b1b128c07a851f27be088c2c6880d10b1040e2a58102ae6f10bcb9ac7572c61474e2e380790d8a07648e9879eae671e4420a87eeae630a847ee572f9a3e4d6469c572d8f521ebc6b146b984f2017435c572b903601f2b1fc38f0d2a58fab94c41d23d65c9e45685e124e55c963fd87eaae47152488955a3ab462052b90c8df11d55c7e25188d911e216349a9571d8cbe19c43bb571b809a5b0aa20c65728815c661db8cae914b229491c57178cba19bc3bb46618cae1982b8ac65d0cca1b1ab89c6ab0d8d5c463b18d4e8ccf197c33386c8a5db16e4976570f837e0eaab86c3ab07461e341a1541980aa5062b30c4a32cc2255a47ac59b11e95c2e1bb970980a209b2b83c7a1126644a491593c526455c1624886ccae070144137570182e20d0ab7fd1472c615bf62e4927d26fa5862b7dc48b2416113ab7cd19d0b615bde232918aadeb1b8c14e44cd849a094416e44c7898e175426652a9a5524a3ab21d64312994c1e2449306ade709f41d652c78b724b1ab78c6970dc21c22b77c69904d95bb63949436add71b8c38456e98d1e510436446618cc21c22b73c5a10b460e9ab72c6590cd21ddab71d6cb2a495b860308090adbf1b145c056dd85b21c3ab6dc6590cd21dd2b6cc69d0596582ab6bc2cd0e1d5b561d183ab03860d0a073c2b901cd5b4e34d804f22bd5b46b6596bead9f1e443f754538f5e5134a29507fa04241fc39a907aad9b1d44b5856cb8cb619a4384544d8c4251326dcc5b90b8636e2b5ac7652d695b2628d953a84df1a6413756c78212444a073c0ab01cd5b1614a83eaad871a7413653478f0a4d1ab60c84725f15afe34a8774ad7b0a3c18a52b78f0a4adab5dc62508c2462a08ac11500555ae68829238ad5b5ab44a244ef8b4213ba9d3c401274d51f618b947d06294e663b1870127315ade38080c509915ad62df8631120623f493b93d6ad67019404a56b18d3a1ddab57c5110a2a11842af54eb8d2a560ca758708ad5b48ac9c6530b876a4c2ab55c27f24dd5aa61268384ad4f0c8c5714cab99561e7a95bc1b1256d5a9620e91eb115a1784a67d21925954c2ea67859926155a8e96b841ea437173c2a3921aad4318fc841511d87fe4af42c5911cad3f0c7404d53df894603d411193df09f140d681a903ead3b0c7c04d521f87fe487cb47d12924565a3ab4dc31d08455a661ff91eb0bc2488281ac63f20695a5e3e294318bae50c2b4ac3430759487e1db921ea617181c98552bd8f0a0ffc21092bd115617844a956938eca5a4637d87c0ad1f0ffc98f85e126455a36817863f204d5a2e856863f21315a2683e863f20e55a1e894922b044e178498f5685880e4c4ab41c5c7076e1e8a68cd0630c7e41aa62dcc5b1a3203d45745681ad021d943b18d32ad0334dc3b48d9ea10f) (q (ReplayFast.packedGroup 6 0x8eac7dc8d9245613ea991c3ff0f521f4c8779322a40b0ec490258f98c2247bc90c933d307648e2c7bc84b128a63d699e9365307705d4c1d55238b9a185ca919268acff0d9415e83d331da0d0c010967eb1e7019404b5577b1e655dc1568f60b1e70acc1578f4c9e733f6479c9576b1e31adca2b587591b244a4c3a58ef8c0214d431958a58c3a1804a1553c79f6242041a98fec82df05bc0d047d78ace629227fc7910fe113ee27e84fb0b2a4f1a114c229044e165c2cc85df0bc213fc95187d6b1db004c00883d3057a0a743348342a25b1a0c260912cb1d711d421958e9823662b429e8d84b1cf0c8c48394b6b1cb0ffc1d8841ca917060c8794389a9160e22c71c6050c6163860ba81d12751637e0c18936b1bb08041fd8226b1b70ffcb4358d9a4de5e6ac6bd8d708020fec6cd58d79ab60ffc6b858d58e36358ac40c8d922526202c69c6030c65504607a912911b24dd41fc87ef0e2a5042c51c60331195bc610598a2a83b1e34a0e4db98b7e36e2269c4d32de153362db94ccacc704ecb3153558b864d52005c24b001555162b39544a50716dc94153d78b8e4f5a896c03b225948d63019234a41f16dc9075811b022139aa04d4090fdd1bbe25486eead73180cb5c9796a80b11542ca94050a295f1e3019890ac3f080491591290f66587ab0dc3ff0e3624e2471c0f511c613eaa6dd7c71215251e4a388ac92a7254c4554939a25248ac3e987d50bc2586a2c9c3ff115622cc49c922b24c2536c2c94f3985623ce2c68cadf00f233aac67c3cd07551df634a877cb19b0a3c19382e2b19710b421484ecb1931ea43e2528ba5160762c63c7293131631614c80b4b187440417d9878b0e714e4c39537591b244a407a8229044e165c9ba58c1836208a2c5fc791082a6114bcd4b7587660edc5ba58bd8b5a0eaac1ac549306962ee6ac92cd1a5d62e630192ccb16f0ebc1d358b5876e108ac59c4ab0169523e2b4948ea917522c1c258b18a7e18d2c57cb030a523602c56c5390a7e2c0ac55c6c50e8162a629d8521160d629e30191e2b14b15ac3bd58a3867e05cac50c7a72f9d627e17a903cb13b09f4b4256a984a65aa2c4dc089221d62660848545312f129c288589587665c82c49c1b10959624688287c4b11f0fecb5248bf907a22fac46c7af31171bf43e2529987664a62c44c07303e9491e3129246a82f236489485e10bba505ac43c4450afd621665a91b10af9620e252936aaf9716fc362985b0a72240cbe59354822b137c26a850c821f043c08a431784fe0c5ac40c0f5282350442cb84fcb0ff1bf41908748b0fb1d8c3ce587b8e5261e62538541286961de20792aaa73f4e7c27452878cea1ef4943587581ea505ab22c6c52c8959c613e9670b0e7149c6c058718afa10e48c6586f8ed25d8a0d5c1ab21c550f6302943ca78745ec9e1802ab0db1c6c6075225880e4892986d4fd013549c60c185768bb706c41da930c81d702b4075459b8a5e49c438d84a308ae23749fe85db0b3561ae93385850b96451ac34c69722bd619e5ae83b5197961960b8986380a206a2c30c07308f9585e0299616b0bf0c7c20f585d90ae107ac2dc5390c69569e1fd95a6b0b305d492f537d8afe4df4933585781de1c54c2ac4072d794c5e3c29316b0a70fec1ff8c08b0a3014413350b58a4642d2b47c8b5306d11be1db81b10b8618843c2968f07fe43c449988412646176c3d1886f08de216ac27c3b3076e2d62c26c3b7165959ce0c99672b0970c9c147830eb093174c0cd97b4a97f0c9ca5f5847a56a499ac22c253049e0eb2c21d1ef2491610617d973ab07f215c20e583d83f247aaa7ec33529f960ee3ab927cb0735a7421156f383925bcac1bd69d083d60d62308512acef021c0e49676830b2fe40c28c3ab067094c12883e4b06360c41db8b36b0632cdc6578bfcb05f17a43f554678f5e519ac16c3f130571bf404d582982ea4cf2c13c791081650dc1d6830107dd609699c8cb8b0474b6424a58218d2e1a54931581f8096068ac0ec3270135238e47188610445606e99e9819a4b24be2c0bc40b066a50dc92083acb02b148c98057b78a465edac09c4e709d6604634b870aa7d7603cbed93eb2861603e30887012fb6603696787c4b0170d141de58098bd25f3ac03c7570b05601621f8498a9335264a5c58038a72149c6d85801888a139abffc76326615ff62a7843909cd5fee3b893c8aff3513425084eaacb310bcb2c57f780c200aaa55c5b929555fd63b19762afe71b1459b408381060cc2bf8c41f260a086abf7c03304b95fb61ff97eba3ce593abf4cc39184210c46154b25964a2c542188b1cafcf4afc5c45673841659caa11d42309cd5f9626c9428afc71d5c35e879eafc34c14bed57df808a068abedc60f2fb55f762f390faafb7031c10d57d9876e2da2bebc5f92f9d223e0c6888f01995f5630497d38ec648e2ba8d75108395f46196883f82d620fabe7c791082a5c92bb7c3f12edd1d563b88754af9b129c2a284eaaf9705d4a625745ae8a2402be4d71918055a8e91c83232d455f1e45a841eaf8b0c8c20f4897885e1af404546478666191c12f483f907e225abe1c31d083d5f0630487632cbd5efe2608b38a67f086c3e080b7267d5ef6345825eaf77030410d57b98e2a5d82bdbc45708f15cde1fd97a2a9fb101ca7e5721863e108aa7ec3f129f9) (ReplayFast.packedGroup 6 0x5a8484659ed915e232493b9903b2064a7acf5d41f093d4ab60c192acb3d308241fc862b32d9565e1fc996c91bf22d494e486187fe24e242ec60503f60304acb44fb90c2257c42e88df01ea1c6c27d54938b9e151ca499434b16f07ecc5b486d8d1610d403bc86d04b501d603b8074b3cf090c11f81bb276967961ff99b4b3c7115c29284fcad6f128cb5b53c5a78a520acf0c7310e763bf2cefc1f924a6107c2cc88ab115a48ac8f792490fa1539e30894e6b3bb1814060831d2ab515d60c18574a7231d8c9c859db836207e41ff90f0a6774cec3e2574990a2215446a89510f8a1f042ee9748b3b3052c1185759afb61784bac56b58c220604b5a52718c1649c2cebc3b727aa12b29c0c8e90bc24e02ce5c1810762672c10a884f23de49dc45681d3025e108ace5c12d025646b621191ad03a5546649a893d127e47bc42388b503020ec410a99cb03a553ee08b87152a315026a7d9408b3ab067cbda59d381721ff445c8436b3a3006407259cf8a4a4e829d4c60f018623820e7d3a902ea074c0ea8799039d48d60fc9234b39b4b3c99a482b900620ac07d5985837610349da538b83f20ffc10d884b225248aca2c85992715556eaad8632a4ab03bc08f92550461512639499848a3f07e4061851f2891672e0948422b39348e44a2894f2252498490b858b2f2d03762fb85eb0a9e10f406e84e6b38f1364a9b59c58d3a0f941b6914eae131a74b8459c384a6093c1d158eb8cfa63aace0c2090f7210441f559498d4e1b5cca4490fa2ba4504895864b121d1f563c287d4b37f1a3438459bd887266ec27386dd05b61c2acddc61708721392cdcc419022e1fc42fa85f90a2a16b411859b78c121d8c95859b58f52479c98f59b383ce49f2cd8d4e105ba026a918d231244566be0c0876527ad66b62ad857d0ab902a605480e4b3571b54cc680a12b2166a601c99a78daa028406899a5a2920a22cd1c25304a20fbacd0c56b0685667eb4e809b06422b62cced13901a129ae3138a6aa35f06f48d7599b8daa5644caf4fb585563ed2bf7d6db238143968728ade890b12140338468a9cb1a24bf754e3849e094418954c78ec61d94633471389be1c4a872c763298d428e1ff81f90f5248842cc91ea9f7f3efc84dd0e5212e1cb484c4fbfa136428c39c90a89f733ee4a7294e31ff53ee67df8fd9054a3ee299cc76326ca4ce49635043a1661e648534fc5a0860d2c1aa8fc4a0873f341a79042ad8b00ac8bd96c48457115c29280f5045566662959880b32f07c40f085b0b32307accc85995806656cc8d190deb3270b24b285991808a0514b70598f87a60d0acc6c685056656223cbc5c30a4a232493b93010f2e4a7ac87c71b321e4f9a950c611018663244a7885311ae4a82cc5c71b0a561ea49c289213117236491593530b2a1f3aa9dc61131154416882953aa1db1ebc87652958b7e4a52cc4c7572669661e47f912904020fec90b81ad316d66162a19896b3070b8c1be82e0b3031ee4bb0879108124b9c10481c70616609c1d5997f866a0ef2452c7af11494f16c7d88fea72716fc9c9964e8b2722ac2c98857245616249e2597d8f0a0edc910547fa8fe1fc2cbdc3b7257d65e61ff893924a165de19a83eeb2eb498448a59738c26482cb7e597184c61c1c170996f81b20384015596d838e27b247cc42511f145e68bc890ea38f191432891c704bd584e2b4856b0bde17c4b0958d1b1a22d92cb5c69108a156d636a95b4b2d312e423984328d931b34347839506c61d4436486ab0b961dea323c87f10ce224c323596785920dc413459658142658e36a828aa36f1a4c8db48b786b222dacb0c48f224d5726ae4825cb2bf0aa445b595d85a20ca2827c019002202527c6c2c12bf53dfe7c68f7f1fb60d447e24f8da09e3e341a78fa0a09f0d641a6904eb2b700640088090a0f305440219078b2b307cc2498098b2af05ac0c659558e9a0cc2ca9c68906b200f412e55f1806a57c403e5951814646ccca7c0fb105a220aca6c011052209aaca5c67f04b9652613d80050511651ea9b8f8f092d65160e384ff328717e4118594188321ca408b9518b27f0ffc49b593d8aa6173c320529f8b8a4a7ac9dc5d3233600ac0448496a747023c2e98617087232d42a79849092e06548cd80d7274564e616a960c8e070aa4381492f82d615c43a6818d125e1dba45fc18d117e10dac9bd93706a60d3482459379f360d1c7c859359fba3e8c1a69050b2673c9c23a9094b26319848c4592f91fe64b638d98fa984f17fc3008605184d64ae62a86fb189957c6af8825ab253183c3088dc6a3db16fc8f65927a3de24043195925a2b609b4349849ab24716fc9cb523783f248dac90d8ef2ab7556c09a51f3a3e649f2c8fd15d109256cc3268330aa6b19f423a80812a6a10cac8ed6090509646e883933cb233253c9309482b22f011cc8ac69304d9644e2b6856703516446c88903d0e6640e2c88c7370e6a432ac87d2a309f924ae30680c3125652e2b84c3832e11643602d802f023a01f2c85c67d04f264262199907917621c2c82c1ed012155de0cb927c9e7355dc79c59038b16165c23e41cf8b8a165c0e7847ca3b317348ec57b58b965ed2375c6eb053964068278fdb068e41a2c7fd599245a593ac5bc8ff1216227c45a83c9083a0cacc5b49538f520ffc0fc9253083e16644a958fd9886))) (q (ReplayFast.packedGroup 6 0x19ac012865d14ce2b7c5408db914da29bc5414db98b9e10a4215854d14f758dc24a4a6f8c2207ec25980c30df627a407287091c11299e52f879713f6280400b802514ce25dc54587fb0a5629ec3ab857d335a29bc07280c31ed129ee0fd936513c2253c0ba8853196a53cc5374a67885219bc32e96192c6269240ba87570eee0dec1c08a6713c225e2533c9e1133614ac1db8d1894cb2a34d2d8cf494bf1e5c52f8a6714c929a61db929c94cf181448a890123de497c0ba9219140607ec21485cb196a160c3ab936512f253cc5394a658b7e271c4b398b1120248644e794f10c0648e43ab857d1379297e4fd8797140217fc52f85270c66240490c8a61afa6273a52fc5ff122a4e4cbff890123de4c8450dc56908562a44d30899a93fb5f3c54849e18c224cf442a89512471276e3d983fd0e36479a3eac6c513f91e5e337865d0f2e27ec3fd87d50eea5c544ed8a651516589c54049db941228044fd87970ff61f542938db92e2a10a421687af0c0618bc47f890124564864b2794f124721f14c4687630de2283c5318a8914da1b14865855d01be602427647d5ae2a10a43ea8a5f0c2e699c4f087af14c229944cb90a7076e286c4ed907b06ea0dcc2c24a618c22245499889010eae47bcc2c858493c327844cd4a5f83f65c54500855514f63be48658a650d8a299c52f87af31491f56b8a87d50c2e272cab68a610aaa432a3eac7d52c4a26023ead7150fa9286eb8a83450eca5c5c86b92af14c927861db8a8b2f96299a4edc3b714425f2c50d47d5876e28044e589bb2ada148486597cb0c2e15523cbd71513f62804214801700521f54d2587970ade5864b1881a107060dec1c0834513b655b44c083b720c9276e4f083b72e323464295852312e608dc4ed49e183f610a4b10899b1fae4244760861100821a2c4f49515086d1e5eb8a866f0cba1dd45348797131e58844ca899b0a461d8c81e47978f2e1b14533944f14c51e5e1db879715064c844f5884e8f2f5c641db944f14c6278411b8adf320601e494e85990f2e22ba81ed0d70c7e4322534d56d1302273c4e383b70ec632acbd349e98f5e187425194ec8fab19ac332872b2e2a27ec5008a6913d20ff438d90c7047240f44dd87d5130140f6cbd973493d369644f483fb2e325e844cf823912f929a64fd866b0cca1cacb8a83bf14021fcc86a8a690a461b1486590a707ea08dc4be85590646185481e82d1059e632a86ac237218f1c6cbf585230d8a435431f90c6afd70ff44b983232fd569ae1fe99b6ae6b266c3088429133e266c1fe8785277e4824b9a8994b4d3403481782a52159699e30b9624b4cb15a421585cd14d5698e2b4842b34c3174c5355a5fac32537cb185a5d8c5608f2ca2c41732894c963e192192649696e3f990f6b287105c8eb81c7328564067e29900b4b308040fd89a2b4af1c6cd0f5a558f5e1844a5c933d0f8a00dc0509a53819a69468a495d0b1a70ff4d2758a58a36629447f98d2b49f1ecc38d87d2b49b07e492d92f8b49717449745467a9561d8ca338934a91f18a4104948ea72316fc9c85a498c265892d19c5cd34653d6e31481c72cf917b62f885ed0b613d0e3b19a1c9e6f3cdc7a182a91eb5400e3029002a7bb0ed49ee52f18b8e0ed49785819b0320852d23c2c924b1691630a8640a75706c49d55a4382ae03a2d20c2b52bf168fe36a9656b233136407254818c066464a40485d8a7e2172c3ec84b29e516de2db86c530f968f601d80d0b4774984c6953bfa71a1d8c9df4fc98b864c9a48bc2470d4e245a7cbcfc91f2d4f16293871b27894c5e3629316b23b1a94c8e5903876e4d628d6c181235910f624e8499087a466a256c84b109e236493b84f90b2e12b2baad1e124160242a95c4570a461c6ca9593b6a6b301e4362853d251e24ec49e86cf108e640a954d61f257e4d6446288e50b2e5d52237c1f908dd1f563c283b725521f52d1cc175312565de97382092ec21ee487a830532ee0fdad1bc3bd1a315f5e20b81c72fae27b2d1ac42f2751686ed0d98eea20f030cc779107042968ce0ce8582a48349049895a318c62162c90b42298a5608a2d12da252b6d68be07792e684530ffc1145a2d8a3a1bec3d498c90e36622c4a25a2b8eae4762a76d4ed29e168a61fe97ea84531c6c27d80f504514a8637d85372541479e8f387d2b44f468c13c5a25a346562aa27c3b725594eee9f384a30e36513ccc5895b023e4eead11c4172d9d68860618f58b43f1d8ca1253ab8b8a01e49d5548b876e522ad0ec1f91261477e0fc933723be0892d0dd10729e55556248855e87cf0f9c1f7525986fe55520ead25903a9686614d83eea7cb01149f258eb806a63aad0bc50b0461685602281a6a91707e42dd948aa66707e499958df8c16637a28fc60f0a3d4bc60fc81b125e143ce0fc90f2b4271224365530789b24c1ad08c69127fd683e03d853d00fd0e761ce85b0b41b11ac3665a0b8492028c02d87fc925f15c4341892eb4130a7cb06492f82d624bc38088beb40f17349315a0582a203a2d01c04302a250e2d00c475006a1bfcc855197807e465acffc29f2265647e0b5991e83c7018c0f18090ac0705acb0151bf814e46facfec29f2aa967ee2b887ff121967e6024945cb3ef13042b88ba2b3eb01441be8266b3e70a7c38759f1853e03a2a6ec37f29b963c613e98f0b3df) (q (ReplayFast.packedGroup 6 0x8c42d59388842f027c07b923e817b182c05e8189042d0dee50085fd0f9a26a41bd862b122a23fc915897714b24ae454883ff0f0a4e3a4bbc9a906f617f450087cd12ee18ac91a92b9141525de48a88ff12d648ac480910b12ee4f9c52e496b844269721bdc5fd135207e43e6896b12f20dec52c899b03620edc4be925d150525f64cd85c708521724b0c963112c228340ba83810eae0dbcbd2970707f225f4548437b93f617f44d4896b12f228043e6822106f6261c8f390a324060edc4fe49878cde19743ba823b25865d8431f8987138e1c544c7944f14c65974536437b8bfa26a4308896b12f207e43e684290b925864b18896102ea0e043ab837b06de0864901884f11fa49dcceb899f081625f6920976092f3088411e496b8bfa26a43e6842912d629445458995151a0ffc90196a50eae2844d198a2092d728042fe89a90f9a088433780250cba007cd248775047204644b58a59149a25c43b180f51efa18fc2958f7a92d708e4d24899715be25e44a4876312d6480c621897c932f03d4337865d34921dd42e8822925d21fcc4cb8f7c942b1d5c3b19a3315bd284e3d4980e9423298454544fb81ea643c27d859728d1271e335865d14bd26b621487570eca1d8c4d69a33138d283e18e99e493ab174411d49959886699451089491501261eb158a7b047525de6219a65143232e4526496d818204d23cbc78533b517f63cb8995140227544bb85fd146a26c44c3842914620edc11b896d14724ab451985c92c3258c44b0838106f614ac68c499593aa4a5c4ca8977048526564ea8977085210249738237141e26542e496192c6225841c0836f06f60f9417f9312941f071c31487b90f22475c31e967c932b19bc32e8775140219ac3328a110e561fcc8f380170052068c214871b27ce283c4af8a4d132a2b7c45a8a689423005c01481a31402266c4bc89cf150614ac0c18a64941f436c7d790c0941b58641bd963092ef275411a85fd151617f44ea89cb046628345288a0f151a10a43fa840925ce25dca7e8a212e2e0eccb2493270eca2a042d9908103ce160a4bbc9771396294400b80251422038c18e80c11ea23d9417983f707764c4a507c9d5141a1ee411a97ce941b27542fe8797046a28d2504c8dd12b254aa4b9d263070615fa4b0c429002e00a40d097170b0517f64ea85fd0f9b1e5c4fb45fd8b7e280486a85fd0f9a296452e86030f522584d338a430a365b24119890125ca25c44698a192d6e4c324b0ca59041218acacb92948f9b43542fe87cd13a625844e98915121622d44cf83b733d210724b0c915120623f4480921923de2a442df862903761734d33967d14ea1e04bac9299142a53f451447cd8bfa18ac3e685cb12c2699c1198e0892c310a4215896121724b9a4b0c62b04851f3631590d50bfa1fd4500929712c2090c2df8a010a5218d447f88d90ade18ac00b802534ce03942ab840925ce42dc7b480ef31f61f344b980c3018229cc50692e529fa28724b9c9bb2c7a26f24b0c2090c56259c4b9891511fe236420699e701de58f44ba9a6732d917f650485fd291e1e9c4b08a4d291a29624b0ca01141e273c54189151202442c90c8cb914262582507ca01291a271c9728a1f25ce4a5c56f94fd01de14a4cee8a0e941317f4a4787a721aa2a444cb92ae92c358d499a8a26909b1ea4a4645fd8bfa18ac30c45fd8bfa43541048a01096621344b08a0894070eecb4249618f524abc3b18a02909b29744b08a891522265c4e991e703762134119897ca3cf29745448a9113a6513c4cf4faf8ae23eba509d2e7252e53f40778a12a1ab18ac95c4a0d941e699c5064a13942625e429499dca18f1d8c3e050b98296050c24b4e098ab629ec1214cb18f0a32c499a4a5fac5a297c704509183f2089a81ec60d34593e9e047910e909b16d42948633121622d44809219221623fc46c857326e61f0c3e0803f0bc217743d687ab0d06213492a904509f2117447c4ef982ea6222760c75702ea4e1a704c429085a154430a84e69b7318142c04a7b8ba610a42158a7a94df1ecc9e94a6782ea1d5c4f04a65940219ac332872b15221c6c7d7863f1f4d29863b18a8094bf037c3854a058f2250424c7c4291326263c4cd89950a321d8c21890b893fb26543b1899a932f2a243b18a9092c71d8c99247978f2e27ec50085690856258c4cb89fd0a4e28144c085d314d663fc4e94a05802e00a450089fb0f2e258c4cb89fd004a007c29385bf085618d4c7f88ff1202274c89492190c4e1e4492b89a3038e462c4e185ff14c127f6b158915120247bc4fe97ff2642281250dc1ad242d28163029393143527f6501860503f6245448091ef043205d49c984290b9615fc2c185e90eae4cc44fe49978f2e258cb158a0492c71e5c4fd8a01085210ac52f8a671c1207ec4cb89770b9e29949748963076e4c840c19319109e531403993d094cb18744be9a5b0f66593cb308974932f382453283231d8268a44cb9a63151929962e78e091b723b041919a29002e19ac012865d143629bc53292e913253b061db977b264138264e589670a5619ac32e8db9137a38244e787090ec61bec86c863f219938262b7866f0cba1dd2533ca5f0f2e27ec53389c7139636e44de84b3085258c4b0c866b0cde19744e79a490e121ddc37d898106f60e041db906694cf297c3cb8a01002e) (ReplayFast.packedGroup 6 0x15b403d8adf152e016c2188e17154208ec070941e800f39d4685876f0f2a39842b38dfd00720ab412b886310d62124412881b02d2063c6f58129039a11ac0038e7d0d2265ac2258053096638ac06681d1000a01ea003c7951cc21abc01c876f04ae21ac40d88c1104a21a441e88631092342c00481d100f6001400380cd08620632004c46b1c560e041b38e871cee0024486924d1d05002621880cd001265520e6c129010201f40e880071c560e041b38e8732aa39da0c7c6af1cea37f415682550ace55fc04d8e7d05c21a34365846b092228cc25d8e7e82d337f401c876f1cea0ab412b886b1036230441287951cc2093c2f785e51d0205a4744818f2b2e38ac0e68e7d097e24b48b38a331d0e11c473f815d0c7e08fc6ee84ed2cc1377631f85f10bde15ac2b485a50b4e1a542ae87f728be145411787f0925b12cc25d8e7f02ba598225fce7d1d0200e4156825710d6230423587351466465c74284b309823a1c741846d8d2a560a0e6c7951cc2019412785f30bde15a42b68049005658b405a418f9d0239d46fe82ad007209542b38deb0252580403d808105c200142358475019a39f4259975a82d33a0473a8d0b02d237ac0e88e2b070258f20b4c1cb1bfa1e54730824f0be617bc2b485670ada0194acb8e2b039a59b40b48e7d009200ac05a814327d22b7c245812d1cfd05a6acb8e2b0cfe37f401c876f055a095c43588c110d224b441e8d0b1bba15842b3886d086e11ac2368471096639fc0ae8adf0186063c0b5816917ca39dc1f883692fd2300c7438759097d59b6acb8e2b00721dbc156825710d620943ca8e610306464c70b962d8e6a0c2c7424d0bac5a37ac6858e2b0ede15ac2b3966d2afe330c73e8571247a3a1ab36ce812c7a159c3bc56618c7e157ab1ec7991d0d58be39d8e82ac5b342c715876f075e16a42ce807303a207d45ac562b8ace013ccb5930708d6589e73f812f0101583e7438e098f323a02685c76f0ace15b4a768dfd007206a40d2804500a6072c6f58e7d0d160974435881b27da385c7048e7d0ede37f43ca8e6104aa17bc2f28e8309da0acc2608d0b05e60b82704c76f0ace06940e5856d035201146f580531cfa1a2ca768dfd00720974435881b104a0fdc9f68e170ace0a7c1688e75025201ec040800508e6033473f84312c551dbe1a2835306aa0d1c7158e871cee53b46fe856d230a1dbc73e8e091bd553b602599129c131f5c741879b1d0211d447ac2b329d91e6e2b591a88f2b0ebc13896270f2a0d141a38e091cf60f3473b4795ac1e218c8ae9627228609cc353805f1d0a0c3470b41a783ca069a3b7c5670ada01141b781a8897f10dc25a84bf0ede1ebc3ca879b11e9565e2b3856d008a565ab15c14b15bd589608e81291c2e0bdc73a560fac1e159cb12562784e20ebc2d385a90755589634586850d1239f47418e8708a637f4ac99621853e5fbab07c25d005a00cc01e8deb2b9a38aab01c0430ad215b405397f6ab9b159c2b6959783ca068aab0c5670ada607a7fdce3303a237c27ddce2d03a237b27a3c05f09ea56b443b882d01f53cf68158f4d05563fea799cf33055a0ac41518fba9e673ccc79e82a11e8d3cce15282af1e65552e15682b11cad54d68a3970924c53b962608ee48faf1a543eb50bb897a3ba26d6cdad0a6e14cc5894dad961e14fc6d64f67aa6a3d9c85d84bd217d141e31285a50a0e17eaa9ad535219e12ec7b65535897213047b455159b0e10c46cf55098a8608faa76c4c11465538e139914d12110f7e36b95b7229a0a221eec3df07b95366017812b00f9523e0b881a28c6b5f1c31a446388c6120c24284e4a8e70824a39548d8c0616fca6c93b8a45b48b49dc547f8ec65d924b6c32112d951f623a8434a7670794ce893b28b270ffc2c954398f7261daa0ec0353215501e01a9534925714d44954a33808228ca9f6c02f2b9909a615e8268a7a31844c64486d808221b22bac5bb0ae94e662e49972a7131a0ccb4538782b664129b9c37507791c0e3428702a6ab0ab4ac44e098ada3822540c68b15014d0e15295b4a2d70b048b5532d86a2580a98cc6dd24c94a8e0a099c6a4e316ec93851978d0e465a92ec04731e549561b298eca4831814c94523f882a5bca91bd62f06f54896165960c8ddb0b64ab040b381661bb28f3d32d06f51e962e187a48c3f538ca3e459b8c3e166a006c4250019436e29c9354a1831ee4c1350b98c3a5c7a85bc60d2731428e2e394069f5f1e44c0b4f7d833a5d72704c5a92cd916f62de985a95231e4c9124a8db09e619a545c6172ff92a2630997409503010421b4a758f9e4a8ccf14a6d8a6a6482532c60f14ca177c2ee980d29e5299630780c309924fb446a85e1129a1f12531c1f92f752986100860330b9297e13f83aa94bb010ca1c4a398f76507251ac0430156583a519c68b2a12096a518c05106ee099a514c0050006569486f487d8dae21f41434a27807212f409080cc94432df45bd8b7316ee115cc874a1f869a0d447f64a1d8c2e621a134c37104d12846aa58f8284d309a4133865900220a72505c6852b15280656d851d15b927f6402827293f7437c3219134935332144cbc7631901265632d9342931f181491b49878e5266e24bed4f134a925de20c8729022e5024cdc87d928fd1f3627684eb0aba122c88745fd8e5206ec20c81173372))))) (q (q (q (ReplayFast.packedGroup 6 0x159c0c88ade831f01fc0b4829f000e39e42b3957f1cfa0104345818f089638ac73d85211d0e15c456f835904be21ac460880b22ce465c259846b0323026482781cb0322030ca808dfc8a430dd43cd444bab2e01fa0f5c1ed2dc1063e03f818f0ace55fc73e8255000e39e40b4807f03d638ac6fe811b00820a7c0ae815b028639fc17082dd1c2e12ec3ca809f1d0e033489c916683d7159c2b681eb2fbd063e0a7807f831e01fc73f8deb268a385c092805b0b4a17bc287844b00664d8c56e8ae110d61484b95418f82d21b2c1938e7480ff1b2c73a8deb00662a5c6f58e1700b6063c3658e75089600cc0b4829f0be617bc2d285a90ff24d8c435881b1d0a39f403f846b0abe157428a82f90462542203fc0330be617bc2d285a900fe28cc0e584b30482156c11882f90a293a162f785a509121a44d09855d0d5214523fcc6cb02c239d20c7c44b1bd600cc740936310d6206c0c7811b1d0a11ac23b81cd00f239fc6fe93ed2c4a385c2f885a71d121fe49ed855c9d0b3a040c78deb0d9639d422581690be2169ca728e850e5a3a2474182d30ff237f4b1287f0a9cb3a040c7811b1bd600cc9b1886b10361b2c73a844b0be616a49a28e1700b601fc0e58241293b0be411853458d9639d46f58033152f4d8c431915d152d063e6f5803326c621ac40d88250d9639d42258169053e539473f818f1d0a4d146f5846b039a37f4ae584b3019a027c70b814d2939572e235941d82c2157a0c7cdeb00661b2c73a936310d6206ca728e7f10c64574ae5941d031d572e03e805b152e385aa72c477268b01f402d805d1c2e0bcc73046cba68a39fc36587371d091b2e9a28e7f0d961cfc74046cb9bd64d1473f812f00664d8c435881b0ace1aa4a7286cb049e0054730805d00fa11ac239996b1cf953969a28e7f0e7a3a0a9a2cdeb0636539423593450d9a3a02a72cdeb00664d8c435881b063605a412a80e11c2e53946fe82e1025201f402e8e612b9646e474054e59bd600cc9b1886b1036038470b886322ba112c0a096011d025394a818e852b6e1cc473091b91d0553960b4829f29c95806019936310d6206c0708e1710c6457439a8e85061609e473055cbac5a39d29a2c16904aa0734a0e82e088974d142258deaa9cb12cc26c8a331cf9112e73a947700664d8c435882510c645740b4829f0bde159c2f28e7f025e1cfc74094e508d611cc73e869132d6112c02784b309d637f492680cd0d421abc002827b1cc15396097803326c621ac40d80e100fa385c02e8e610d5e0c2c8c48e850e5e3a0aa3bc63f1d1150762b3846b08ea39f426b975aa68b0634744863f26894d8e0b4829f26c54d166f5803302d20a7c9a29363a1be095c344867f068a3a1c3cd8e80a68b39fc2f785a510c621ac8ae881b152e385c287805b024a2b74291807c952f0bec1798e852b6e3982333c6a90d9506361938169800e39e40b48033007a37ac7158d0b1cf505a60b48329013605a454b81551bfa3a243338e8105663a0c73d870f0aa2056c0a483f71cfe37ac70b834508ee643404f805b0319199e2f8856b0ad216942ce86cd0cce1fcc194855302b65e6c3488496839b159c0e64ddd8ae2130468b41458ad215b41278065005617cc2f793450122051405a4d0b8ace15b41b981eb34292a5e3fd8e88925b11d4a0e479586ea1f5a0b4c0071cf2159c73d81691d0e0dd43bc41699cea026c15682af1bfa3a0c0b4834506b253b4715416982d21a2473d80071cf20974431884907ee0d741b98e770f2a38aa3f1c05d04e51e569b1932c8edf1f8c3f94007800e39ea365c56b0ad21a34a3b41698ace010401c8e7d08a637f2003c00702d20b3c8dd416982d237ac6fe8039000e342c3b787951cc20ebc2d385a905e6385c02d809f031a4fb40e88e2b06ce192617883a6831b091440a881710ca0974a7286491d0e1ff41b483811cee05ac7154169800e1e5473082f51bfa093c2f785670bca056cacb8e2b031a3a04357957f32ba584c73e84ed1d061a3c260816919dd06363ca8e61000e0bd40c68e84831f1cb4741418d8e5a65747414009808616942ce80970122054c24a40079cea1dbc3ca8e610ace001c00480652b2e010c0a78e2b007a063c14f82af01d23a0c25984531cfa1a2c12e886b11820634219418f829e1e54730804300ca159c0c786cb1d0255fc04d80951cfa0b6c2488a331d0612e473f46cb8d961c4e39f8e7e8d973a2425fc63f0ff5063e3ca8e6100ca010c0a7818d88d60252004c0071cea1dbc2b38deb031a0024740818f039b11ac23a84771cfa5f9473f418f80661dbc12b886b10361e54730873501c23a141858e16831b00cc2b3829f055e3a0c22987131cfa39fc345847304ba21ac460881b086603842598e17027a03a2004cdeb00661dbc3ca8e61049e15a42b6825710d6230440d800901c2385c03480a70056012c715818d03a2589a0c6c5690ada093c03480a70056012c71586af0e263a0c34292a3061639f4b0984350d1e05a62b88e8681c3016c091807c801337ac019876f04ae21ac40d87951cc2159c23580091c56558402581cb32d639f42398e7f0e263a0c3988e850616572c70b40099bd600cc3b7825710d6206c3ca8e61049e0ebc2d4859d02ea07440fa962b1cfa11cc73f80090246385c1858e850e261cc4741400988e639fc0ab85690ace) (q (ReplayFast.packedGroup 6 0x1094349800704921482365ce2d059238ca0a2c6af028900260c6842f016e1a4c00385ef0ace179418d82a30d9613b43ff8df5098200241358d1700a215c46f240099bea130405b800701420b8ccc183651bca00246f747ff816e001c151831b0ace16a42ce812901360b8ccc1836503ea1ffc4058e3d107b15c40e88b6490170a8c01d80a10982694a3ffc0a11d6238c474a84c100111fe68a480cc8d97063400382a30d961c4c3fc836b1c651fe60c6824d0cce001c15187131be204a401d80a1068a3b2474b95af07be1d3443f8e6711262064357913b249a11ac03e46cb854615c4365871385ae026a365c1750b3a16a40fa8567039b3aa47fd8b64831b001c12695fb053e07340c686670d961c4c25d97051d7d1c4e050916711724504ad78ec88d9706340e68687084a1b2c25d95fb053e001c05082490e261b5cad7887f1c663afc1b584911d2e49343a686a112211e5618380b48e2709343338ec88d970634afd81cd0076001c050824d0cce0a7c34384250d2609247198ec906d61b5c74b82890e9a21fc290c8bd122210cc3509568831b0734afd829f000e169c2d485211c660dac0c645219d8a15c4050890d08a322e48a095d0839b57ec1b282d70b4e16a40c6c3a90d2609342d385a90d5e584c0b4c309074d00268b388b90ffe4504ae88eb0800f159c0038e471cf600240b495fb322e55fc16a82d706fe0dc41be83651cfa37f47418e871cf238accfd8e7682d3001c7238009008e39ec2f785670bca063473e81cd1bfa114474381691a160dc471596ef0ae23a0c27684c119dd05a60038e471cf611440b48e8688a315ac2b3869d06fe1dea0e6c1cd000e391c8978e7a839b001c7238009008e39ec16a94dd1d0e3a041b887991cf106360038e470012011c73d869f031a0b54135418d8ace001c72391450012122c34f9419008e39ec2f785e509d60b5c13540099cf6002473a80071c8e07340038e471cf6063473c83710bde159c2f286930a423a1c897920122b65c2c6fe82d71cfa13b47158e83098215c467741cd9d02202c74081cd000e391c73d818d1cf20dc46f585a50b3a4d8473e849b08ea1b2c3ca97031d0e114471546cb9cfa37f40048e750bde179474184ed0562343a228cdeb000e391c73d818d1cf20dc49b08e7d08ea159c2b88cea839b002473a80071c8e39ec0c68e7906e25344b17418d9bd639ec0038e470b5216741d787131c5607d40e884511d021b2c3fc8dfd009a0b540c681cd29ba2dcc1ab8e868ff31b2c2288e81000e391c73d80091cea1fe49b0880b85ae58ba3fcc0091cea37ac09486cb08a23a040038e471cf60ebc3898e2b03a216742d481f50b4a39f424d940708ea13045b98e8306ae1f5c74346cb88a23a040038e471cf60dfcb1e44519bd6001c7238e7b075e1c4c71581d10b3a16a40fa824d0bde15ac2b485670bca1a4c2288dfd0d961abc5b286750ff20dfc74385711cfa50648a2913309121c1427547f99bfa39ec0038e470bde1794900915b05ae39f42768e8309822d82389c5670ada01441be81a88d97398402e802f001239d409483af1cf6074403d88150d961c4c73b8349323d1c4e2b5856d0b4e16a4c6783428d9739ec0038e47068a0d94c8f8e7688a3001c72399391cf5112e18496128323050cb70418f8ace15b42d4859d035207d20c6c5670b4a167424d849d09b2506203fc5670ada618a004c0071c8e002403f414585ea584a03fc0071c8e01fc92c8e7a80ff3a1c0a2807e82d3382473c4145800e391c0288e87146209ac73c86931c1101fe0038e47028a39e403f8e810d26659c73d407f9c56001c72381451cf244cc73e857100fe37ac01885670b4a167435e84750936344c0b481cb031a37f402686ed04ce3a0c1a2835f125e39da0c6c5671a2617bc2f280b7031a36ac2738161065106360638c1c82d316942ce807f0d7a126c6f58e7d08ea17bc2b385e531a205540b08dfd1cfe139c25d8daa828b01fc71585a90b3a0ebc0fa807f1bd607440038e470ace44cc73e857116c901fe0038e47001201fc73c80071c8e57e4afd869d2c1d01fe0038e4700fe59441b88e7a80ff001c7238009859239ea003c007089638aa003c0091c2e00f40c78e8102d2001c73086a500be542c9b1400780fe056c0038e7903da02640c785a50b3a051402484950be616a4178823128ee09020b4c0071cf201fc0f680091c2e0634743803d031e3a040b482550322010c0a7936310c645749ab96111cc100260c68e87031e01fc0b480071cf20954030845103da1b2c00481908d9717c42d382f705f61fc43f98e8888a3001c73c807f00c200f40249387031e3a0473a936308a258b4730419185ba1e54170418d80fe06440a1818c83d70124c34418d832205a414f803d031e3a0433f835904be21ac460807f031a07ac73e919708e2057473f41eb80fe05a42f985ef0ad215b402484511cc2093c032967b270506360c6819182d20a7c01e818f1d0219fc1ac825f10c645740c88e7d0d9607ac7304451831e3a04352807f0092218c8ae816904aa159c73a91351c2e1fe4228848b0e251fe632f86972c060b820f5c18f1d021a940f591351c2d07ae03f8049000e07ac73c46cb80fe01240038e7900ca64120c8c169053e00f40c78e810cfe0d6412f886b118221a441e807f0ae2459c8cb846b0966) (ReplayFast.packedGroup 6 0xf06ad786a72c110cce15180390666218c12b4333854602848ae91412b5e0ccc738416980160a8c050834502d238cc7178e3f06ca56bcb038e2682d3002c15180a1068a00dc0b483c106be0d8c1ae8ec91c9a3b34ad786892bad0f06005803702d20a8c050834507820f1429083691e120f1c72d4521854602847648e4d078f581cad743c586da0d9476643c1801600dc0b4824f050615ac2b4856707820f141b28ec30d5e1a4c00496130cea3af4a0c870522650f1600583c1006e05a415180a1068a17c42d383c52b5e21fc433839f0fe20a8c1a295930fe639721e2c24f054602842b585691cb23bf4ac986af10c6450414486d10daa19d43468f02878300dc0b482a301420d14198836507821e6475943c18cf656bc43f886704be1e6472543318f323aa20b4c2a301420a0c1a28ea11d2e56bc43f886702d23a54ac98e4906fe3a8c198838b8f323a72198c37f1d46093c35786930012584c74c82d7226505a61a2837106ea3924751868904bd002e15180a1068a002c1e0816900720cc47198e3507160dd4720868904be218c8a095af1c7e0c247148277061a38421c5c33102d2095419582a301420d141c5959310c645748a095af1c7e0ccc714824f0d6a0f1c1ccd5d11c790cc60b48039054602841a2816b066256bcaee887e86630cc40b581690072002c1e082a3014209241a28399078a3acc76f8e712b2609dc4318e212282595c32987fd045e01746fb81ed028608ea1e2c3c10a420f14755830d1c350f1601c82a301420d14ac98863228205ac12483c5347e595c32987fd00ba191c70f8edd1be607b40a186491db6199c00a81908c933b8c9f8873f1db1191e186876f1c490f161e28e688a4305ac15183452b2609dc4318e651cce21241ba99551ce50e66198816b02d200e400583c105460d141cc8eab1d760dd49b48ee087330cc418483991d650cc60b4803904aa002c1e0832b054602841a2856b0ace0ebcac9838b10c621ac8ae9141104a56bc19895d10a420c24b5f8f028a43093c76f8edd0d6a0f1e2b5856928f10cc605082a32b5e5744144864b228639c47348e6f0d2a0cc408f83c5861a3852198c2a301420334259958282d30d140b48e2702d60f147228647100e0cc4328864d2c12595a1e2c1691c4e00dc32483af06560e2c00583c11c9e0a8c05083450ace0c2472c95af10fe220c40c883b104a0f146f3812903a20204066995708d612cc218943f1ca10f1601b82a3014256bc4418825049e1d5c1e08e4f1bb20f141e38283016e17cc2f785690ac2159c2b68065060e02d4709802b023e464c02480cd0426394425984c1096a12ec4798e53129e05743e38adf164a24c40468aa482d3002c1e085210d96202c32485210d960ebc005832b068a169c2d4837f02d20efc15180a11c7e3c240b58795051256e443f47958daa3c0c16b83f48d9719241d7832b065d148615180a1068a56bc43f8893100a1b2c8bb8e292baa1482365c0a1054656bc441871500160f043a6826304c21e5435786cb05ae1cd43988efa8f2b09340508283049202dc2f985ef0ad615a42b3856d0cea584c38282d730d238cc75d8ebd006e05ac212880900b21e54015474d8546026a365c7351d85192615180a1068a192436587ff2b5e21fc44188930e9a38c4754816b06fe655475a474d904a0a8c050828304920c6c05b83450ace0dc41bc8e331d9a00dc0b5874d1d7a506489984b305c6033426b812d1d7d1d363a68893084a44ec40447ff80160f043ff837110173aec1848ec88fff002c1e08eab06123aca365c64900160f0472583991c9d19263658e451c963934713837502d6396c1a286488d970cac1a2832f06e20de47198e671d9a05ac324d955100e191e43a88810667595c3259142865f169c2d483a880170a8c050800b065e0ccc3238e311d520dfc3658eb48c8f0dc41bc8e330d963b32199ce4b1c9a389c1ba82851cb621fc449932c865f002c15180a1068a095401c833302d60cbc7184333a38e191c145432f854602841a28e331c4e0dd401c8e410d12097c196c33310c5002e15180a1068a002c324832c80170d1415180a100160ccc43195931c66389c1bf86491c821d341a29171065e38a41848e3486674504142400b80160a8c05083451c7e3b240b587ff1cb2564c431914110920a2c32883328fff0a8c050837f1e121b2e9968649900e220414245219cce39cc1bf8e448017028415195af10fe224c43388850dae0d142908e330c9238ec35195931c4e0dfc720867b0e9a002a324c893068a19248b48e408c9315ac2b3911e8a43028415195af10fe224c1a2832c831b00240c680070d26148414f826b00a21b2c43986488d9716742d481f50ace37b4745883d1c5919262ce85a90d260a7c135805103ea1a1c2178425016e17bc2b385e50d9615c432483651d523fec59e80c1018e2b7ca4d8ba28c9316a42d3864907511b2e349826b00a2379471f8e330dae0d94717874d0c9238a402e891710f209ca324c5a70b521922290c0090a42026c16b82cd1d191486004818d013614846f682c91be114860c68009013602dc2f2842f0bde13b42b385a90b3a14840fa86cb0ffe3a2c7488fbb33ed1ffe05b85e5085e17bc276856705923b14cfb81d11d5114861be836b1d8a1a1c01d80070142130436a8e970e9a148443f95d08a43))) (q (ReplayFast.packedGroup 6 0x2f7c20b81c7046204441e487910f6a1d4cb8080130c9a0eac1798d05046a0244bb58f93202e346478d8181025e2a92326c64d1a09194617d864f8ff65b3a326c23507791926c08870e8c8f22b420f44bf8f220ef41d343c9838e041411843c78ada66821e0c6fb2c8653c21cfc40d28410cce1998ee51de50dc61dd81f482d308bc0a5823e80130e7c0b48009097e06360c687310e7a3bd20c6cf030e6e3bca004c009000e0f240c68213858a026a0c6c18d04fe0dc41e3818d0012001c37182510ad615a433a869525bd0636733818d068a0dc41e083c90426095c431915d02d245dc8a186a51df90636004800706e20f1c0c686af0d420d141e083c90426095c431915d2286399a290c56b0ace1dd2226c4c11d790e7e76983c902d20024003809b058a3c2c123c7311e0d084e1b8816904260dc41cf8169048d0e7e1b88009073e001a1e4c3710012001c14f954b07320ab41b8816904250dc61b883c887173b0c75487991d990dc61c58009000e0dfc1b8844d22d6148477d45619c7a3c142b88ee88a433c143cc8eb0889b0e2c0b499e087170024003838b07920af41bf83712bf61134158809a889b16742d481f5016e08442b38e3d1bea3ba4782883d1d610f261c583c782d23b141e2c7311d910e7e72682c507331a3444a438b80120d968b58006848f39643988e56831b09442b585690319084e72c87351ca908462f785670bca50648a2848909d5063637192fa82d300240038213078205a471382ad031a38441a2825710c64574ad483011c5106360048305000d05a60048007060a084c1e0818d0012001c1a28169053e08441b2838b1c2639342908e49058a05ac72b811f013e091c40f80cd097a394c25f8e5c848f017c123915d0ffa193c89a438b853e0d1412b886322ba2124ad48e1d06ba0dd470c95d51c450d9614f8e4b1c36017c1cc421182d20a7c10983c1031a00240038211058a0d941ae8375060239147398e631c2a39bc04f811f116e218c435886510522124412881b11124cb40668a27096613047368e6b071601246f4830300b645d473483fb01f10e2e2b3844d08d6122c0708de882d3084c1e0818d0012001c0b48211068a0d941ae8375060239cc73195d31c890d961808e6482d3084c1e08009000e05a43748251068a0d941c58e4d073e38721c5c0b7068a17bc2b585690ace17941ba838b073e396c72a86a90cce19d4aa58e570d2213b46ee8e50873f017c1568399ab4a095a1c5c37506ba0d141cc4365868a1a941c5835d06ea0d941ccce131c32574c7114365878a1a9489a887110ca4d5472483651cb50e2e7268e1d055a095c8d1913484270e2c1b8837906be002400382510dd2084c1a2830506023a5c7668e331d8638741b28e668717002400382510dd2084c0c683450ad638c47578ea92cfe0dfc18283011d2a3ad470d8e6506cb05ac9ab913d32a9084e2b585690d521a4c33a42118602399a0c6c3af0012001c0b4c5a70b520c0418183aa80170fc404d4009871605a4004800b068a06341b2836907820e641e3836904a6199c1b282111cb61e6472a421186d20a8c05083450ace564c431886910d621948ae9141113a209444482850512192c36c86db228608441dc83250396084cb0a8e728427046c2f985a906160e7c118823a84231584191841b0192084c10883c9114623cc6ed839f1bbd0f1e0b4818d06ca0f1a1ccc2a30142389cac9886322820e6472082530cce1e6471d418d816e0e2c1d7800905460a0c18d8345031a0e3c16e8e4d2b26218c8a09a3f1d8a074636e91c0831b05a41b6838b075e07441418ecd0c8e3af40c687991d85191e2b39419228a135c244846d9d8a1cec761438b82d20e2c236852186ca0d74725446d82d20e2c754835f1c990e2e151809b04aa07440b48283063602dc16e835d097e3ada0e8c16903a20d941c583c785060c6c05b82e10e990f0601c80371c4d0e2e0b481d106ba0da41b2825300120d1433383c1006e0e2c7778ead0f323bda1c5c2530cce0a8c05085670b4a1674096873f1caa564c4358825019a12cc25d838b1dcd0f1633f867b1cb50f0671c873f1c750e2ec34975b009212720e8c1d11d7e1cf47624333897642ea0e8cebf02d2094c00486670e7e3b0a0b4c009001638bc74b80370546028414181691c920f04435882503a2464c06880c91c3212cc08d812d1d360ccca8141d1854600dc14180a102d239241e0886b104a159c2d2859d03a20e2c74d812d019a12cc25e8e9f30d25d6c00a80490cce12721e0c3452b250e2e0e8828301420a8c0b4834507160f0434b958287833924ccd8e9e87170a8c141831b016e135c198c2e10135074614180a1054605a47248037068a3a64345825f10c621ac41288c110360744751833114660334235811b025a047c74d8e190a061574199c63f1d490cc625984c108da3a7a0e8c425006e159c2b89167018612ec56f8e9b02ba052c6f78e19341605dc9f6416986e20dfc74a8ea302d23a640c6838a82d300dc2b39419228a12cc2358169019a208c40c83311bde074404043318ace55fc1c54169825a04a474d848b1bdd002600582a3014205a4199800906ca3a841e08e628013002c74b833302d20db41af82a301420a0c2b38e671d923b3419883df1d8637c4004957f1d790cce0b482a301420d141998e591c8a) (q (ReplayFast.packedGroup 6 0x23f465c8d5d0cf631bc3a992e51abd1d4e3dc8d1f0f6a17a43f48175046a4f5c5bf467b9a3e184497881f916fe4ad43a6465783024f5a326c09117a514060f38f7e89fb037c27641d78e52524a083c091020e30520b6c7291865041e083973303ae024433d87b90f6a17a43ec87dd02d90c5e348868f24c5075e18b84fd03ae19ec1da87b90c0a06049118941120206c48f792dd18f10c5e27e867b03ae041c0488da3190a08ec3dc8d61030206c40fd8a5914aa1edc2fa85e90b8e0ed42ed87ff21e6367c420884307f2172489491ef2d9e088c96e82150c7e03bc30780b71b2213acc10870b24de0c9c18b44fd83ae19ec04887b50f7217a427e8d611b4607ec20b85c725a6367c3f497010c9913f63dc86052a0a47bc96e8d6083af02445cb4107820e1f943f3867b01221ed43dc85e9172e05b63a9874d1b3e062c0eb410781221ee46b081070122368c0e587e50fb619ec04887b50bd2189c3b785c923561fa43fe8657304213f42809557088605b2280c1810fca202430792dd109e49dc6cc85010bda06b43ff48098e52371227ec5e90ede17240e587b50fd21ff4c1086570fb613f43f287150cf602443d3862709e220248de880b1b2205b62e485f50be217a487b84ed2a26068400d816d28ad202e0fd860f2172212c96e48098cae17c42f4951f24c6006c0b6843f28ad1ff62f4952f12c21f943da877724de547c359816d0bd91dbe3dc867b039606940c0809103ad13f633d81070302072c3ed80910f72145c3b784fd0a2e1edc2fa85230a5614746df8b271b8e20243fe8dd090132a2ccdd857d01be47023b7c1070fb61dbc3948dcc8fff0ed4a9647fd8b7644323b7c5170cf606040e580910f7213f68d581a503af1de41f996811f41041e048867b020e1ca43f387b903ae335c1da92e283af1ee42fc81ad036208c463c81d72005041e3dc810703ae400c6b041d78b8218143dc852709fa35ba083c1d70b8218143dc810709fb50ec96e410781de170457f810718f206c49cb41d781de1ca438a853f0b8206043dc934b200623fc4818d6f11b249dc27e8597076a075a33dc0911a6d12fe009809481230244663867b082e1e443dc80910f6a1e9c2f484bf046a1d4c3a68cc5255e1d8c66144bf8cf65f5c33d85f9046e071c20b82310f221ee41f987b50bd212fc3f7876f0fd21de485990e505f60c8c81744bf8cf608dc3fe81c7082e02443da87b90bd218f43ff8a99289e2b7c25f970123691ffe33d81c7082e17e411887910f720fcc3da8323309e0ef480b82f32da91ff633d8791082e17e43dc809107e61ed43d385e90ffa2cc41db87ff046e2abc4bb8bf10a5668da3ffc5e90f4e1ee43da80910f2219ec20b97d70ffb08d43a98bf50e9a4abc3f8c76317e519ee33d8091179d19ee3fe86110fe202443d3867b23de228490c90ed2fa61f0c3ff81cb24be52e4403c16b006e20fccaa47ff8c224864be987ff168e319c1db923131f231a23ffc61124325f4cb8c823d31f22de233dc7b907e602443f887ff115a19ec20a9089211a08f420f87372d411ffe3c887b50f7217a420a87530e9a1de4661876321151ff63dc809119751fc63dc809119760fec62246e986923e8a048c7b907e6024437483b3083a22b490c87650f8222bc47e867b082a1d941d9879f0e5a42223cac7652596253c4a5884711fa4f5a3b7c1c70f6a1ee4b8084be8dd31dbc04887b90dd215bc3b683f3077a1de43ca46e98ede0fe43dc87b50bf21fc437497010ffe65b43b786e90fe21ee43da97010ffa1ffe3da87b90bd21ffc11e46e98fe21dbc1fc87b90f6a17a4326823d0dd21ffe3f48c0307f62f12326c5f90c9a65b23f8c76f01221ee43da87f104420fec0fc823d10121ed43dc85e90ffe06043f48b868fff18443d392108fe31ed43dc87ff100e1fc4404d7010dd31dbc11e879107f21ee43da87b70bd206942e481a507e60ef41d381c30342547c022875707661ba23f8c76f0f720fcc40487f0900f1ee43da88070c9a5c043fe480987620ef47c9480787f217e43b7996c8fff1dbc1fc85f902ea06043f8996d0ffb0fe42fc81c704621dbc3c880910f720fcc3da85e9077a5b5418596cf0c7a46d43bc87650f291fc63da85e9047a2d443f4c5c923691dbe3c883f901221ee41f987b50f4e17a43a9876f0eca1d343bc8fa10fd2314411a92e519fd1fa63d3894303161f1e5da823517b91e561d990688edf02443b283fb0f721ed41fc87910ea60fcc2f4874d0ef23e843b7818b17a11dbe3dc8cd28ea706fcb8081e7074d1d362e691b48dd33c6c83491bd0eee5ac4347869520c23f34832906708ea1fa443646e5928e4a72368c30b1fe91b2e30887a70bd247bc90c82190dca1f0a350d93d047519460289914812302443288c5507f61ee466b465197be1ee41f9809118aa0ecc3288415077a417a328c949195a1ed43dc85e90ca237442e691b52e0210540f391e48ca3252468085d107661ed42f491b503ce194233dc7e70fb64232328d05f0fba41aa0f8c1f10c9f079c8da4091812218ac20b85f9038e08c432887b907e6024431581c7082e17e44f6864f0f6a5c044bb8231079203bc5ef96a71f0a2b8c67d818b22c23404a918cf28ca70b7c7dc809a8c9f17e420b81c704621e441d6830b0c9d02460488d050c9b105c0e38235097d02462fc87b907e6) (ReplayFast.packedGroup 6 0x1626191890683ff07ec876861126ca4cf4a5c922f100d07f60d883ff0f5263943ae876b076222ac45688af244247ac8948861243249dc2c4878903fa07fcc6098c925164be4369805b00624daa728c201264532ce11b8ade92bf4ee41db8cb312bd393e03c99ed0845392e0fc894f10a653cc56f8da12e3208e45d74e4192e639025bcc2e705ba6084b75459b8b86166a4b9d14712e5234630985c921d20c5c5bc44c38e361ea430686fb0946622c4688945098539262009a4e9c8f0f6c1ec8e45816617ea720d5312a6a5b0cc354e3f8b925b8cc108b789c775dfc4a596929c731854923407780ee2a02013c027002a465271ad61909b246aa613cc270c61344e68990071e6e0a9c7e84e319fb640b41568f629c5f159ca8980ea9a2f345c8248fcb06aa4172374c6e920a1345e68b8fd3069e4202716c4750d7138ae8178e259c4a4032446c0fb105a2232714d00d2e6240ba286c42b085a14341bd433b867645ca14ec0ab0539389e3b48c3a9c4b0a8c7b24e239e7a388c71282a31ec138968058e2385620a947a244c78a5e10c42634dc79e66371a53ac71b14e938860df81f50b420e9a70fc2a1055a3d2270dce1b1f85371e6e38e1f05663ed270fcf3505523d023eed9370fba3e0a010c0210026038a70dcfff054e3d4270cc0112a8d385e79f8fc305463ef270ac1e5008a0682709d3c71c260d541ab8f829c273e6c1ac8fd29c2316a42d383a69c130ed40c085c7303137f618d9549055e0ab47b64df789e605bca4a47258e4a1e3cbaf4df380e655623a4c53f0e9137be56d86fb15c537b6a61914d2b5128a6514991c9bd70144b80865b04d922960fd88a49bd317e48eb4de7837a626a6f2c33504fa0e8a6efc60329e214cca16489d8a6e1bec44e4ddd894e4c726edc6052f765f0ccee81f701de4db26ecc6112ee537363dc83ee9b8f3ccc7e08ffd054e3d3a6dfc6090f520edc3c293289b57030c42988d7279e53ca6c6c6110a6e030c37d889d29e53466302931b21c5345e1a3834b1fd9344e79b82ab05663eda687c20107f660fa685c1c7082650825d1c19719692e56308943296f358c494d927c964f4424a664b258b8a232493b93f308f52a5e208947295170db4b614a278d0600ec219497d81ea31ea4bbc5030ab1251e16691329287017403e494181420a9c1ef46b9805e1ae248ec617248d245e30b934891e70deca86872a916f1a6416b916491471814c938214913b177c2f0933b099122567c78f26912707ecbd948898ee6499a440c54b273921e6b18979f087e156243ac7b50f6e4914a88486990aa5e22424c53931c25f2a41fc1fb0c225e0c9b2483d8b92547a41dd08d2aba4142405ccc3188a3d0c5ac47e599564d923eecfd306923f2a3a9c533220a53c233dcc7d13d231fa326d8a312f913ce00893b084ab5ac4b7f41f1837e041ec7883ac81231ee41f9864d020e19ec0fd861101221ed43db85f10bd2189c0f887d90fba09543f28a19142e13cc3a685cd0d9605d4b80890104321d4c42a895126ca53c43ab8d2f2f3e06fc40544f38fca1f6c0fd86110bea1e9cb408779101248e48578ecf1d96251431f823911e2427457584f30a7a34c4a1a8d2c8fcb18443da85e9259a59244a78853267a05d43a68ce084ab1934083867b03f6184404887a704aa20f441d87e5043120f612a864d020e19ec04887b50bd218449669649129e214c96e933d172605d43f4425583e21f743ec864d020e19ec0fd861101221ed43db87b90be217a43138b711432285c9608d3304aa17243f481752e02086442a895126ca53c43ab8d2f2a3e5e7c0e1880b8cea1ff635b83ac84ab1fec0f8c7b907e61934083867b03f6184404885f90bea1e9c2f481f10ffa202c2d18255107634d43a9861b12023b448f79219101a08f4121821b0f8a02dc25b86f11a5e13ac20b99d8907706049728b9484ab0244083864d0cf607c43fe81fb0c220952405c7fd0f4e0244083864d0cf607c440481fb0c221ed42f491b502ea095610c91ef12021d4c32681070c2219ec0fd8219109e49dc44c87b907e602442fc876526622e543ff92f1076a06b4641835b082e688c118825504860c1409e814933611ff63d38091020e193433d81f10ffa2026b408809266234d2404c8090b725532404d2e51b39140628099008ffb0244083864d0cf607c430881fb0bd21ed43a68175043247bc48087530fcb21544a892cc8ea75ebc69a41f18f720fcc32681070cf602442f487530ba219043f287fd0a9a150c40485e90f6a1d340ee87b90be2189c3c881f090135a04a2a47fd8f6a1ee42f487fd0df642b4b7194428ffb1844c5d9649129e363442998290e991f9e30887e68fcb17a42e886410a2e08e40fd861115d61f9469787e7a9e61bec06196968fcb17a42e886410a9a34b43b7c6c50d9a429a3a9c64d020e19ec0fd861101221ed42f4875316e24b0469991ab0b921fa40ba821910aa254491c94f10eae34bcbcf85510ffa688c11d47538c9a041c33d81fb0c2202442f4875321ee64f43b7894f10a64b7410d8b8f01862a723b7c64d020e184404887b92d2662ea3a9c7b90122041c326867b03f60fcc3a9891d109e49dc47e99ae8ea72e343b286c5288a42ca0f8d8f10e9a07c4b8083a88cf7041c326861101221ed43dc87a70bd2347c3b287c3129e252c429884711da)))) (q (q (ReplayFast.packedGroup 6 0x2b7c1918657175a277c650820925ce65dcabd863f034a35340c099cb30823e1a32bcadf13be195a361c53d0d85195e5b297610f22102c1db929d115e23f493b8a770cae29f60e392e714f30c2c1de83aa8caf319ca63865694ef102c6288a69a9fa65da532cce100ea299468140dd81ba45ea532cd0125861fec73f92c30ff62994677823714d22d94978880a94d353f45b2969d076e108c4568a47013529965b292c30ff6154430a92f1198606c41db97610e4207e4308840b066a53f4b4e8423115622b4457912923de49dc9cd821b10de03bc05b807302c60bbc6e685f73025277e110823a80eb334c03a8ce103f6183c4ef8adf0186086c8f788ad112629a45d649df80ea33844ef8dd3046e29924efc9df044208dc73c49df93be39c45a849dfae32314203accd300ea34024eec5c700f24b8203ace7313ba36845d78dd319462a145438075196527767398cef1d02338456f87910f5e07ec53e861513ba3a0c4c389df0c3a14ac1918a77253a0edc5b24a77882e071c30888ab115a47bc90c821b0f8a02dc37884eb094217d42fb88f127de08c417d8e8e93bf2e9c53b8a7900e927765a889dd13be01d253ecbab14fa29fc03a4e83882e071c3c8854d0c7e18ec8eb9a230bf2685c2f64e819cf239fe11b8c509cfb1844c468e7ba5ae5c8273cd7d7193d39ce6708e71ae322d92737c59527f1399e3c683a69c9f1ef4d0c86749c97481c9d34c998f0a14dc37d87a90c1a4eea509c1f91425322eb0f987c94cb35dc6ea8ca31c9653c2525c6fb0a6e2992524c5f50bee0fa2523d21923de5d6230fd2450c3d23ee07a84570a4a512a27dc52b09f522fe9d3961f12ae212c4a288a103fd11e623c8c669137148cc55485d8c2254ec96797ba8fa3081c6854479978a2d4465193bd19410ee65ed80fd81fa33bc3e884790c560ee43e6c791082e06ec3fd9a2323ae17e40488231077651ba1dcc3b90c0a393a1dcc6051b3e1ebc1dc823315be215c48091ef24324cf4a5c87c502ea02dc378862b0466105c0dd87fb1ce6688c8eb83bb0bd217d42fc87cd09d6140c11846818ff6475a1dccd9f0f5e292c52381cb0c0a36841198adf0a7e215c480921923c61f1434086f30f0a53bca4687590e321cb447d91ed11360ee242bc605296d2026060831d2fe111e607e81fb0c0a33bc23c880910ae3164650885d0f5e54ec56f8c8b129d20266cf809b0f5e54eccba894e88f303f43e88c990f2206fc0e581fb0c0a18ac3fd84791942245499887af298e23fc4808e670776227c8f7921907f2086c3e291e907561fbc05b86f105ea592a23cccef01fa1f4440481bf1932072c0fd86051a1e0fec738898f075e497c10d8adf02ea00dc7d38e6f068a631cbb48ceb300611e2404cc990f2206fc3158a49149a32046cf87af0ff620241dd88bf07f247a41d587eb0fde0cdc13e827f24de0c0417a99709cef09f43c884ff2cf262fc1809970917f072c3028e670c6218cc316858b0a7e360c8ef8adf02ea3e9a42bc3fb10ae60da23cc9151206232447e88ff225216fc30294592af216640da84790f3a1a1c45f4e75a5ae54ea739cd3329de367a4c7c1fb0c0a0fec42b841f1ce2086c096811f131d39c642591ef22522404d184e6f8c5639ae04897ce9cd30c140b14c998c0a3264727d3931a05326664093151b41322e9308c8a8fa318ac7348e4f2446242c45a88ff245603f43158cef1cd6326420981c70fa236843d993b727a61c546ca8e6db132090a3e8c7d11a0532666518c810f660ff4c6987d32f8a326438a989915bd1f4647f922b0f660ff43e88781316d39ae91188ff22524c5492b8da09c9f03f43158e4f1cd35f5cd2e4e6791fe240444f91ef1cab48640ff4e4f8c0a2e4c9c98bae8b7b39545d740fd8c5633bc72780fd180630442df85bd15be62c447f922b18724ae461d975327ce2f147e38c2e8b7b18ac6088233178a16f447f922b18724ae4ba98c3a8b7b56642de8527183a49fc61740fd81fa334a4aac32329b652da07ec6051c9e18ac4aa8c5125ce08cc7e380ef15be14fc95c80fd33ba4c347e3823315be14fc97380ef0c0a18ac95c80fd0c66242c45a83231ccb398466140fd9cca365206bc0d70956083407e98c49ccb3684731d92f0c65322e31686331916149c93f8c989cc30ecc2114d4fa28244b24aace4f1cc625546218e6092ab398c0fc86050c564ae43fa87790b7e24544808903121647bc90c88fd116a353c1d98cad0436108c1ff8a871baa4a64b8887870f0642cc3e0879f07ee19e41588955051e404a6a7cd4f246a3532731c62b122a240490c8d9f257236843d492e51a6653f4a9d809a9cc3340491a8d029cb714541bd4e53b476253a727c62b1ca6393c6014e538c5618147298e5b1aba0edc48a88ff1202242c9159219116a69746ba84232fae35dcc6487312771396e3158e4e9cb3367cb5a8d329caf149cc7d4e559a9e5ad46ea4e538c562e1c727cad334b92c9606b930e900f16b49da4789af761784a9d476b87e20a3cce046c1818208520bfc32101823d2a03ac3b7253a22bc93b88fd115a48648f786110f5e1b943ac925f29721f140bf817701721bcc36087612d0616643c3807510dd1b0636086bf26d601d40d9886e8d874a744588835115e49dc19180791c9e4a7c0e98139164a1b0c0d781b302fe674a3aed5291411) (q (ReplayFast.packedGroup 6 0x61147388a0d087263c41d6836106c649f20cfc19f14390686a898e35004206827a1c6130b92159c311979f2a423b9a088d2e70222042c7e3837b0412104c0e387910f725d8439290c1308265dc7a18305067e0d0468d8efd03413e0e0df8791082a1facc7883ab07760242536c07914d93d5e2b38cb50e9a1d440f84f4f86ea49f27a5c32702c53d163c886130b92188c3f48f430ea248fa7a1c567196a287423496f89e831e44bcf8a391d6539268778e489e6f17243098641046e104c0e38791130e475c7ad9845012221d43b98878930f1e444c34a91a5ce044408582090826071c30985670c460cd4abb87710ee62a42459c0c30a6e183c94e88ad116647bc79b4f3d8c2207e41ff92030f521d5c93e817523b93cde6d593f504293cd68f79219043260ec3e04f338c22031cba497da9e571844c9f983b2405191e1fd98f90c8d119e71c846722f5040e2a886130ace129c71c810304162c94c00917a9e370fc45bc4f0988264232781c8890ce91876894861d0b22485a685cdd306f64b9c10485cd1d365bc450e8d0a9dfb544ca9882e08a33128c28c4ef986465fb277bc345077e53f419a969d1f1640547a880372fa1396e215842d1cb521d643a92aa9deb0bec81c4ef38b4216bc74889ec9ddf184cb0c81f52416120c04a4ee79472101c548ca9107cd379620399c31bc9229630888a487cf1ef41f386749c9f18fc84b4de59472101cb428de504fe45ec7274ee5a88e45ec71c4ee3af422b7a770c30305c5393e19a9685080e093c7274edf95be686c07e4edd83620ec48f545198a324e8276dc19b14393b3e8bd802b052a3732408c7411022248c2ee92729d971054b9d99c3184d3aeeb268eb3984e5d7a757c5672ea9201e5ca88428a1f103408b88070a1d3ab68f7921923ea53ca755c8d92e953a96c778ea1220e24042178175243266242c14e9d8412103474e4ea3b1de441cd0d8ea1120205d42f0842f2432601c3e14ea181864384c774e9db346508274dc1950336507a2efc5670bbe128436585fa9d2b11042c1489d81862274bd94e918bd607dcc234e8f8ace60848a94e8b948e22b4b904e898a1e0dea533ccb514ce15f2743c24f04a20c3a742d1510e1536363058d8c9cf710bc73d4e819df204c273fc37b2a1d187630e942a9cf712842724e798eae4822593c0c3164d247e594891f15e92c9e59382149a930fa48e483ee9a8b47541704d2bacd24092636c32318da34ac0fc83fb150e5e840618d490a86351273ac52b12da1c6cc7d882e9ce706ec738c413074e0eac19b827d33d539961ff99de9013202404d4e59afba4d6a3bfc5430efd24c630589308d831b0404d4e55822e625a498c931270249c26eac209081a53026e9c11733093746176900c9b9308dc5a44dbd8aa25eaa6ddc41332d936c641680f89b1b47eca664577a99615da6bbce7b2a7535d6104840d13d935ce04891d69acb111c27244858c2a174492f94b302ea02dc0fa84eb0a8612126a6d12931b9346e383959c9a070ac43e24cf7a11a106c8354cc380f214947954361838e105c3c88c9f06c20eb2534c41714d1144e8f792190a2532ce2a1934899531a5c24c4ca188464c14990435d86ba0eb264fc791082e3d5a3f7c7fb0fdd31de208820907dd1376021904f01c9134626884dd0bf5319e00d81b928ad316664790f71929309e394837b24892ebe567921515852eb675f8ec30e723b125d5c32315c12e9e96787c0923f062c48f4b878aa26912440c4a10e5222025b2c8ed096a15ca5a8c0790a4a04da536c3b123591e5630881810f2901d603a8a6d16a208d4670823918a22b7c1918b651a06254c6804b6586465d8462187150e523994455999919ed2d465368ce100ea08e45a8823518a12d4656f83230396334c1fd841f115622b444f91ef243207fc6804a8783f20fecbf84a6d99c201d41dc8a8716a22b7c061832319fe29b40778b6525ce31425b2c60f0186245448091ef2966334a5a8c23318a12a1e67083b9150e33fc68183ff252a3402543d2b919a633fc6ef8d0087730ee467f4a858ff6688a53fc6c50a7a32a43cf4a77afc25c82532c1172a2e43ea450c1fb2ef91e5e11685fa8d872104421922b23de1ab692493d28c6b045c88a45bda53a4c146c6443b8b9e153421d45138c221e2223cc40f0a961ca428985ab286d10ee24e84990b5610ec922975e80eb01d431583b90ff611e42de8bad0c6a3754cbd927b1aea2b4c6504635975a4b0c6ba97192fae32822dec0750c561fec1dc862b0d5a12cc6138901148e48646ef85330df64f4431a87a70d864b0c2de94fd1a351b0e6bb91d734b911e65c98d9f1cb2488c4809219148e53c404d94fd1ab901d603a8ce10f961fcc3c28479175a3744cbd83b71aea487c65092e7046e3f1c0778adf1b920c8c9ac852b0e3636ecc7d90f7105e32dc677447980ea33843e587f316ca1b0c3d487850f960edc3cb847911422b7c12192a106464d64677895f21ee1c6c7e38db0914308dc450447988f253f4b4e8c591cea108a450d297193d1b0e3618b8707fa593c4ab91ef11423952361c7a90f0a65ec1db8d730f2e31dc11b8adf25424d6467790f71ac9195e29e8a091192277203ac07519c2299456f86570fe62ebc6e98dd5150a2a1c1db8323084622b48f78d8d19de43dc3618dbc8caf4b0c3fd840b0f72) (ReplayFast.packedGroup 6 0x1d5cb0c84290c2617244448ccd0aa660d44fa8ccf19a25e6c37d96910a3a128c3d389451de223c24c2d27d0eae586421485c908d61b14b7e879f002a24d4365979a8a271e5428997191889144e1f980910f2a348c62e86fb03f206c46ec81752e7649f439496e30a261474b454441816617243118567088208dc4c28aa51536299c4c3879106c2071cc7883bd193d2616220823715c6110411b83610f2a2b52220c44116d202cc403ccd72e323152220c23b138e02cc2208807144208ec4c28a6716bd26162a886130b922e044c284390afa59dc5d1918d095655aa510c6c508d608ec2a898c7082a2d6c5a28b630d9a0fec85a499b876e12cc2b78cb5087215f40ba8383141a1d5c1c08b9520c23f34456972100ed21e647e94c530761e7a403cf8704761054403899b10f232d421c857d141a1dc48d899c307465aacbcd499bb18e148c4cd971919a1266ec638c4e900f0edc11d8551100e21e465a84390afa28341c0906290f3312cb8c8ccc900f1e441db85c9033e184411d85510c26188c2b3846b2efe216c457884f08460c6c3568c4703f24e6c10d80ef016e058c04bd1e1012d1ab64a5884f31e9110654686ad133621e43088551318e11042918806933732d4533817516de2d240fc8f9290f32e045a6988f16e5201e5a78b77170a0fec97946ad8f2a201c35683b70aa2631c22085230a25201e3ca8cb50afa299c0ba875718ba201cc4946ad9a425c6463045139a4a5c64632444187e60ef483140b38882046c11d80b310f2144c3f986ad144226644cd8a909443172430983b7116629cc5388a908d5b184c2e486ad174a2dec4c9c3b311651ab61db8991076e1e149ac86130b9222cc94e8daf1a8622ac456935b030248ac8f786ad1b89264630985c9116633d243cc5130fe646ac28b86110646227467a87a910f2257c4c989911521257e3c28611076e108c4af88ad115e486447e98c90e5a5a0a43cc6110412184c2e486230ace2584a978b75253a1b9445787570eca5dfcb189521107a34ec21f81c11dcd144e2e487f32aae2a6428985c90fe6555c87b91ab0a2e184c43c8b7b17522ecc5cf83b312e75dfc50448798c261724a9783230a261fccaab837b21ee08241db85c710f21e149ac8d3f1b6a060489895190d86675c0d687571e8521e61918d5514da3702289c7f310f225cc28948338d8a1c6c41993e68a273e1c2e4955706f643dc10486130c46159c2048335095a144c1d793410f261e341f34513864646ac28b86130b92108c45688af0a265dfca7e8b6c92e70c8c2e4955721ee46ac28b8613076e108c45588ad115e144cbbf92e729fa03bc688940f1a2921e619185c90fe6555c87b91ab0a2e21e44b99a2f144125ce19186110c2617241d987651cc21b9445787a92efe2e8243cc6130b920edc3ca8423115622bc915977f1a7a4f9c6a04441816625cc57180b312e608ec7e380b30fe646ac4b9823b14ee15641bd86230b92184c1048e8f0a2e2a9c1db85c70f2a2a7c5768cb10eae58c493e8879088232fc6f7968a997f0dcc6f24b57ad1a5a2c578c73b214d2bb667a86fb1d1642b41f88ae8954f2a8455184c3154d2a7e5788aef09862bd253bc7f30b9243dcaab8a77154a2c845948b15076e1d5253bc7f321ee1724aab8a770fe61724aab8a9986f610242568a9094ef29dc54c8aa7153e0ecc7e44a77876e1e545788af515da1d563aa8a0892e71fcc8d586130b92188c2b38b87327a152c0b0815714ee25cc5ab870f0136371c7238f3896b31bec7994b578c26172478d4a778c2638fc08883f701363ce412ad36134bd044630985c90c46159c14797811dfa09549be86690f7637da059c0b3047629a4059823b0c26188c2b381110fff08243dc92e701625d82088c23b08221ee410499a30c261724311811082df0dacc3540b3816605ba3aac6130b92148cbbf40b38ffe102c25687b9066a1e443aa8479247e3acc1bd80b30ee60834abb47ff881612b43dc83350f221d544e38f872f3512b6ce18e35306505be5ab8f4116b22da4bb0872108f20edc961863f16b207e430985c92a5e25843dc86230ace1ffc6a38d43197e1474251860f14ee05d46fb816f095a026ca898f4a8fff06c45ac81f903021ffc42191ef0432183c6794b5983f23d145ac83b308f23e4c0ba927d2dc60ef45b08f4f16c53e4e3b283b30c2208645ca8855115a24d44a8978e9e8b07e41db92f1036237640ba8cbf8c261fa41a0927d2dc61e4420597610b9254bc4b087b907d248fc8bd97b511a20ef465f83a320ca59e41808efd07ed3d065ab8f410b92184ca9789611e8a05d40b78b690aa206c4c498841108644a48f7939b01de171c1db91db042a0c6c97a416f89e6184c2e4920b1c2a05bc8ce833f21813d060fc86110b922584309952f1e8a05d410c885512a247bc456884f11fa3d04c2787572f1d3d163dc810324fa510406b8f4496af08dc7c98c54895b03bc05884ad16ad3e4e11b8b450f2a3112760ccb50afa47bc90c8ec08f2b0edc3b28795030217845ca8dd9126a4f52059c6130ace188c2fd80b307de0fac1b3c36706d249f27c3c7732f3d177e07a861103f24a7445588ad30ea505c8f785df0dca1d5c7484f85a45663da7a7c6fb0a3a5a2271ac3731e9d0fa63dc840f1b9a47241f443618b92067c20981c70ace188c3c889871eb6))) (q (ReplayFast.packedGroup 6 0x47a2059c36103e21fcc8d58517016608d411c86130b9206fc571832307d207e423791d9033a0eec3ab961903ea10bc039848b2732555c0ed8229345236d46b7833508fd076e6e081db1b9d11be059823503e21fcc1b0823915c60fa48d586130b9211bc2a6935b0a1208a46a389931b8914266aa83b3132111be059823503e21fcc1b0823915c60fa48d5851703f20c8c23783ff1cca107c9298175115e162cb0c927d11fa10bc3ab947b285e0ecc69f446f9aaa37041d9846e87d306fc8d585170c26172465383e923b206741dd87572c3207d4217848b2732323caab942f141232721f4d1ab0a2e184c2e48c6b076622cc2378c5886c307c43f991ab0a2e02cc11a82390c2617240df836123b206741dd87572c3207d4217807309164e64aab83e9064614240fc8f3d0c8e144c6b88d6903b703d4a1781da8a270cd4676847f8d8a170ca17847f10b61b3c8f8893b0f39142630991d90eae0674b0c842f0c22312ca17894b23c6315a1f4c61107d23cf458b8b230d8a170ca179301129623149b287c30f822c04a0b86fd29fa316a1f4cad1158e2b2ca178a0886c318440f887f32356145c0598235047217241f4889d06c23cf467a955721ee14241d98cc88a133cf430985c90c4611bc2ef8db686c318440598239046a07c43f983e9113a0c8c8d585170a1243dc1b08513076631b4d148c5c8a274a7423788ad31f231c2284c61119ea318c3d483b30eca1b921b0c0b3047208d40f887f307d246ac28b840706c205d4284929d08de22b46308765172914261d98c4488df184c2e48bcc86c3184411c823507d222740df86130b9249f43a687570f1a1d441b083a72aae0ebc67a87a90dc90fa630983e91e7a2b921f4c61115862b441d98765264e478c2e18945158e48ac9ad93e7159507c605982390c26172431185670f2229ac32780b307d207c411a8239012211bc191851303f618741fd841f115a47bca79850919e518760598239046a07c41f4846f012217243098c6b076622cc2848c948a2702cc11c823503e20fa423780910c26172469483b3116614246b6446f95fe2b3c57983fb07665db4ba1861d307a22bc3ab860f0b3223f4b188b1d251e10e458a41f1816611bc28982390c26172431185670f2229ac0f8864f833a0eecb0c941b1efa482c8f0809483e363e4456823503e20c8c3238e61188907c604881bf0ace1724535879131f224d4c7b912903f608d411c8623082a5cec28486b30e5207c4b7b864f02ea4cf47c9885515de1ab64a894f08c9f172493e8eef0eae0ebc9ea92171581144e0598513033a08e42e486230ace1e4453583bb037e506c8f08eee8a2711bc30880b304722b5c289889d199d16f605684e68b5f393c8534513816611bc04885098ace17245358791082a5cec3f586b30e5218fc0f88cb5087215f40f2918c83e306fc2e486230ace63c40f88c672e1a44dccd9446f87d202ca220c725081e3acc33a85af053607d41ba836307c90fa6961863f037e102c3c898452ec208d411c98fd3492184c2e486230e520d84c2496f722f60fa41a091b51d66079418b980486c306fc30985c90c46159c0f898f10682193c1d540b386c21fcc059844116d211bcc7b922b2c9e2daa237c6112356145c2e48b8b1e7a372454d8323113a2e0c87b9557170220cc5c2444186c21fcc05984410a1211bc1db997b195e33d465388a1046e2ca2237c509076e184c2e48d6d1afa11bc4598afe88df08dcc9e8c7908de359a284c3b72356145c30985c9170e43dcaab850932f637045e68b288a132bfc6b78d7d0cae359a220c3b70882142419185bd12be33d2284c441076e46ac28b86130b921424cbd971919ea53c44a5977f0a2608dc57245138d423242284c509046e2b5a284ccd91e56311a220c3b72356145c30985c9170e43dcaab844106464a744af88ad115e63e4bbf8d6888830edc220997b15c911065808af90eaa2bf21b0c50916d202cc28484410c2222742898361170663e445697b125390d8608d83610475144e308889d06461ab42898b828d5b63e44568a8d2539144e5b783b30eca398445688af172a23f40ba879f196a5b7a284c441023608ec1db85090a262284356836119e51ab61db929d115e21e4362927711fa22841918cf30122184c2e4952f12c21ab43ab979f2a4249b4bcd46ad8b8e0edc9ea99d7226205d465a8d3e8a2714241db8441023608ec05986130b92144c4598d6c8a270d842e383b70646184c2e48d29253a672ca8c9131115e5dfc9ea95331acd14261db8441064602cc2de8423115a63e466783b708820c8c21188af10f21b1445698f90f2a02cc65d899b1999110622080b30a26142411b8aa1154a2a6c30786fb29e2253c42988d7267a05d44c39619154610bc9ef45098a2614245b4461daeda5d0c456875723de616493e45098a26110435698f722521ebc0fd861104762d145b0861d0a1263745b184a101de152c9d646ad81662d6a289c4410a2608dc57180b30882144c11b8ad7076e63e4456842331ee1ebc0fd8611046e261c56d8add140242e4356873510f1144e059880704760edc05986110a2626140fd98f731f222b421197190f5e0edcc958c4d0f8a252c43c91190e7e1cd4c1a90b9189d26163c88611076e184c2e48415188e18840fc81b11bb205d493e88890ee253ac4c2927d0ee2) (q (ReplayFast.packedGroup 6 0x4b9c7e3810b01de04e40d78ae3027253f404d80b300ea182c2dc800d0f0a266c0608423129222b445788b123de234c47e88350d821e8c09a813102ea060c2b886bd0a2e01cc23b937f13322ea44708b9f174a173c21e41af816601d409c88db15e6288c0d98b7a827306bc11c81af001a08d409c8485336e0ff462344858166314209cc00d035e08d424283af037e17443d486110f0a236c059840718a216e43b199b703a64cd4992841b02ea253c35e81f5106e23b40398573085e311419a94fd25b22b0404d80c10272145c238849518951216059932b00e9074e2dc87630aed06be0598075289e2d1411b800d016601d43b19335129e20dc3c287a90b721844992932b336e106c1fe83f9289e1f2c0e387f32ae6299487b81af15364a845c141afa5ce03bc54a8b63196e5ec2006c1af047200320d7c1af0e8e182c24281f903a62da2242c1af18aa08dc006c1af001a2b8a0e9c18324b616e40c19786835f00343a381d3090a06bc11c88a50f22105442e8ad6914b00340d7823915c906be24281d30e8e513c0d78791082a2d6c42ec1f90ec60fecbea88a52ea2251419583af2252286c1d341af835e1d1a242c1d30442003446d848504722b94c7e8ad49017148cb9c448583a608843a3944f0ec6182c2dc89df035e103c23c92c32ec218f431f8715090a0cd4a7e969d16c6026c37e87c1129e25344a888ed124e22d42b9889b0e86108c2178b5f0d7a0ebcc11448591b602cc405446391fa16da0e9c00d03a608d411c8ac083a71d1ca27800d152a08dc5a2400d8646118c0e98747090a003430581f919ae0fec54396472f42030c0778cfb289233ca006c48508c6074c0fc87470c162a3c6be800d07f62a1c5d996470186174407a8cf51b9e1fccaab448588c6074c24282210236236cc7e8cc6890b3424231c1d30e8e261c19184850b7207e43b191fd02ea046c4ef85d10c16236c4f58791037e4ba442e8415197607c41dd91e907560cdc19c89e30136333c13f80730f221054c2287630c2a346c73b87a70bea17b43e184631296333429e928293d71d8c08d89df11b602cc3dc8c4325865d843bc863f0e52330429580f5206e61047bd49e38dfa2e9c3aa498783a61d1c2428cd90646261a4cdd4fd2d3d261e3a381d30b7207e43b191fd02ea046c4ef85d10442236c05981bf10ba33d43f990f72aae261c0f883bb29fa6274827832902323dc407a8cfc930f1fcc3bc94f70d9a435a42ec5b90ec647f40ba860b1d5a53cc4568831109e215421188e912a20ebc2b990c703ea12e46f946e5af2a108a242c7630c165f54b9b883f128a047c6a641d38e8e074c24286e518aa0c8c11a885d16d20edc650485d971228dc00647818672346a1aec35d193d1b9619186e511b631ac3c08c4316a51e0637289e300191b96191823511b629a4511800d16f512160e987470f021b942e892e90f2206fc11a860b11b61054c22889d188a311c62683bb23d207ec3d797d507560cdc19c885d129e09fc04d88531cee346c2fa84850bd91e0e3bc83f321651e063a381d30dca08d446d8c4318891b96a278b45289e182c372889d16c11b963c08e83082e071c3c89845289e1d8c30585b9130e0dec5ad81fb0f5e5f5441f885d0dca253c05b83af11da327c1d3857304fe2a343c1809a9307432c9d790d08f070ce42178d1b09d11e06a27860b11b60c8c5348983113a613c3b1860b0b72252421186e50f021e1c3c188ad0bc21eb493591ef2216486405e87150ae6431c53f86f911f1074e0e9823518ad252696887a083a71d1c0d78a8f176606ce191800c835f513c5b5400d876e060c30585b923b6108c2cc81af036622b445792ed23de442c93b89eb0ece08542ba81d308ea003246dc0b311b6252403a48db816601d42dc88db068a266c11a8239175d266e1a280b30ef201d41d98769031606941de8f9891b70ecc0598075253a5e4465c4747816601d2361c71b0e8e248446c922b2a55128e3c284a30e361474361952d0b2e4d4c9fe984311b5264e1fd8a609323010c9d9446388c2118a4c2c04f3231257e286951a92a70aa4cd548d78cfa51f2462c14d2a0522ce3dc8c7691430dac6f5488f806645fa43cc4c1144d217e09d8a5c8793104c1e4485b86da5b322bac60b0ae9203601a9388900f19fc9aa45918b9a3b6a113c04f260d059e3d4861107fe4e344ab92190f8a201c31081f90f0a43c42c8880d096e254c4ae885f044e047c8f78219006e0ac404f99db02ce5a94cdb888e839f170c0e7483d8c2e66f2419d8332785197e32f9970900f18449c547fd8a4a4eaa3aac61114c5193e30985c905ce0b7c05587be8c3b0ecc1db8b46895b184cc2484073492188c3a6861d0f1a5bdc8bd43e78c2647643b88773033a17243118567037e0eec19a84ad03e24c4c1f3920b00ca45ea323c7510e991876309961924fa1d3421f874f0ea235222efc0ad0f7d162e65a83810af9144e7c385098412184c2e486230ace0cd40e38409095a0f9c24fc7bb2ff511febf38bb288df071c1d6806f31e200ac086849e87d3184c2e486230ace548441e8a392f3e082c0e183e6820f184c311961924fa041c22194412dca0dc21f3c3e70f261ff21b8c20d09564a1a1b0c613107a082c0e18f42820f184c2e486230ace49f43f48a1d0f1a1d448ce810683e306fc1b841db882a) (ReplayFast.packedGroup 6 0x7ec90c88ff113e06cc00697cf0f4e661cb2586f10f8a31522bbc405042e06d42c3891512024864302810b001a06fc1dd8791082a47a41d5966f067209fc66b97cf0f4e15dca538cd28b6f17a48ec453b8366003411f4405842e161c30284050a764e4c0b38cd68a77101410b95a70b0e245447f8901243247bc44f8cd90a763422202c2170b0e18140d98c572726311a10bc405042e0ffc2c3891511fe44a40fc83f9036a240c47e890123de18140d9810b001a1feca4b821b02ea02dc0df83bb24520cd48f88e21047e056c7d38d0919da16dc77b45978eae1d8c8ec8074842f085cb4e81b50b0e245448588b5120248640d9810b08460ebc04d8c55037e48a4a9d87a90366315a202c2170b0e2454b47890a844b035c0424217a9fa06d62c38915121622d448091ef11fe236489486050d861e8c2029315131e0feca59925f242e637401b8597036a3324048973b0e2a27cc4f7985f044a505410b44058d86101465d422583f2245447f9129044a06dc0da890123de1814a4b821b12aa00dc04f882a8f471b0c0d98c448d87003473584050b0e32b4ad38587122a2404202921911fe48ac0d9800d0f46593cc5c86c28f4706cc62346c39cd6329a202c6c3080a00343fd92c31992059c66346c3880a00343fd92c30b0e32b41ff8915121622d473083b3120623f448092190d86342233cd5270fb910160d98c45001a4ae42c383b303660efc2df8405264e3152202c587195a0ecc48a890311fa240490c85bf0366329c4f289e7080a19e497246c38eca5e322c3c6c30b0e059c0068d048d870034682800d123e161c08583bb037e229462184150f225f3cc2283ab0f6a09fc2bb8cd510ba33fa2c3c1b3001a314a29dd7d503fd06ce08581b30b0e1b0c29d860527261bae1198ad68d87245429d86eb12024864302939313ee335c4fa86c30f52629ca53875719a617349348ea5199d1bae30293930b7e32ec66b83b3264d14ee29d8233122a242c45a890311fa240490c88ff245618142df86eb15c659cc6e9837b046606ec3d498a7142a529c3ab8adf0b9a06748ec85e91d3a01240f846eb84661bac1d98ad48dd708cc3c287a308462b8c39a93b88a7766140778dd30dd624544858839116a24048f781bb2d3e026c2118ddb075e14a429d88368dd753f43c28dd306f6661448a890311fa16fc3758cc7140e5dac9e5947b1a021d5c2e68e9b1a16160c4cc8cf28dd72454480921911fe48acc53876527ce33022c3c1b30f96042c11986eb0b0e24bc0068ae119aa0c74d14492f88260eecce1829f046600346e99985066a4c4c1bd87f52dce2b8417986c303e2030418e885f1ea11bae1198587001a2b8404d94fd257633522c3c00d0b0e0ecc6624587801a4afc66a800d0b0e34149958cfe8b0f082420985870ce2670ccd180270bd21d322c3d98501de374c119800d1a1649046828ae10f5200346628cf919e24b2c99389450b0e3aaa0c9c193066e4dc20d9c10b001a06cc4c38915121622d4497823312721bacc4a8ad4927310642fe8915121620e445a890123de18140dd8ddb063a5eec294853b084607dc1d7823101de20de41b85d319d124be497823315c924be48a890b107222d448091ef0c0a06ec6ed831d2f765f0c294853b084607dc1fc83af046203bc08b88370ba636da375c4190776670c2fe837b03761e4473880110d86327c13f91e90672310c14f97cf07ea17e42bb926f0dd608c413282f32c7e3ee248fc92f11491b0e1dd8413037606640c98e73283e67ac2d581e52ce10e7e104839e8367042c4c38413037600340d997cf0bf2024411883bb1272327a0d9c1b304662b9448a890123de18142df8cd91a12497cbff892b266205d436180fc8367661407781b31ba608cc48a890311fa23fc46c85bf13362ba4594897b164653f457a891f25322b7c2ca8d0b26ee33d24cdc1b3261a66140778dd3122a240c47e8901243223fc46c85bf1992342467e9799253214a4a094999885e3a824c3c10b037600344528419125e0eec64f97cf0bf208c449cc30b150924be0068e6a91b768d4d1948a5801a341a41bc0c11d020852404c03f125d1ec607486172a891d1ea2e82e68d8733d43ab92b28cf34a643b288a70f5a1eac3c3879f0cf21f02360c61723b119e633c89108aef1edc2f49a650b9a067478144858c2e49a492395230f1a3d5a23fc53d2efd10f630892cc827314dcd10410b801a042c11e41318f5254ea085c131027218149c9810b252e2d6a0d7c71b1cad04e60068b668263003411e800d2fae06bc006813916aa2e2c5d889151b7617ac2098605120247bc92f81752432240c0e3899d133e2ecc09894f124725f5467a875700ea32d42c28ef31742111486d8421875e39c20d7c1af0367003495c41af8272042c94b8b54827300344bc413197162ecc5d894ef16f9042e006824281e3182c3078cee817b148c059c6c50d850036006810b02ce02f411c83ff016601d4a458b68817b0034085816715c60c8c05e800d0216059cd148cd6817b003408583ff03f21d1c30581671012236ca7e8a23144a0c8ca7e81672ed60ffc0fc92bd1aa2447421081b5036e1d6c3b388ab115a48ac49c968723de4c7c35180f1017a1ec49b5410b8272315411a813918aa08dc09c97d9016601d409c800d02161f2c23f997b146e06cc57f410b8412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c40ab8ee094272ef46068c1517f6266460b4a09a9e25294afe4a078c1a6322500cc7d0df632124fbd5f5192d27d64fa8da693e733d44f98c7307fa31f24fac40107fe3582175c2eb05f20bdc178900d21623ddc7fa95e1236527ce1ff84011ab127be4f790b1249e1b74853872b0e7e152c84f49ef8e6a493485348959eee22547b249ed93da026c37f8c2a93db1bf4a3149eb987a30a46028bc7133230fa4f3c70f13cb0a7cab88699201a560c05090b10192267e8a495ae86ff1bec6c7437d86fe0df4c35470b8cb619a438549638f0a1ea44b1499d801a183c3088d90933700346cf8cef14263202477c3210165087630592c711de23a442a894b043a1784a5349999c9653c22f1c5630aea39ec2f147958ec62e4a3c6cd5d0ec63582279c00d190a20fc63741a1801a2b140618c7c82230a7c19441078f2a1fcc4bd8107039604440068d35034213cc0d2878d1a6513ce14f8255133106860e5829f001a2bac27980c11f463d940c180e91a6618540d047958222041c0e5897b0fe606047d1899b001a1e546d1499b834a0a7c12a84f31333172430991ab170e055c0b085da89e70a7c0d282551fba46ac28b85c909e600349e68f6501821b0c1598b0d161643dcaab90ad0c224f945818b0709ae64cc38d84571021263e27484e70bee3a124bdd1a70221176e14f85da92ab1e4c52f492f9cea365a0d0c5c903412296362932490633f641a3904c8fcf05c4aa04783b39a1d523a6c6fd0dfe3642361c00d0182031c58245db9e72538429dd821227d11be3808f6c86c307e407a896d105e20c4c3a91ef0baa5eea088c09b08de041c361853b001a044469b83610bb601d21b0c111030206c40e581f9001a296452a83b5256e1e14a968f231ac2210c3ab91ef06c208643078d90822306c40e581f90442003497892c12e5e34cc30985c904760c9c3f991ab0d422e1c2a581571c7e0442361c6c3020d191e2e6864724cd041e083853a8bbf159c2ef4107820e11ba256c5c90c263902083c00d020e2dc40068d3703f208e457584ad2f6634ba256cd371a7208e457585d10fe6555c27d8d3086bb22746ac4107923e1fcc4c3810703a700346724107801a041c0e996810f05074e0fc800d0c2646ac11c8517114a2bdc3a687e71ab1041e308810700ea062c0e9410783f200343098239020e25542568b02820f07e4083861312aa12b44bd41078ba207e4aab90f73492184c006835d125e25541fc81e7147a041a4c3c00d16b91d360fc800d0f0a1d9449789552962079c65a8d56895b184c49781e70e9a19c4256497b801a35fc3b299cd29e5255649785c3075e4c9a49cc3d107aa0e9a497c61106ba1d941fc93350aee253c0ba9232923f003467348a5ac3e63da42ec61505a20b3c659483795b201e466d482ba6b216648e947efb1aa356a3d1d45b26011e360c18fa28987151c2308e59328e3da2251c51d098511be237800d0f1a128c6d18d350f2b4ef46d2478d801a317c64293bd190d128e00684a300ea5a040c1927111de442c409893512624f5c69b44a3801a1b0c2518d370c221fcc8d5823715d62274697854321ee34c432b8d2c89470604361800d0f0a0ed49de87f3235608dc58593591b0e151c87b8d99094636421a0c78d06824d02361c00d1a72369c2c3c76503022e5449a884327ad11f636285c30a7a1e1453a8a0908ae02cc464812308f911be237853a8aef17340df874d24ce1e343a883a68a770034671446f8a7611bc0068c4888df00342378235172d11be11a8413046e00345bf8a9d001a2dc421e894f11da32e45c985c90c26159c42981fb131626340e38623267a53cc0ba8b8f24fa1fa45338a1d0f1a1d4488b937108dd14ee0068c49001a08d47e38b9716e22e645c88765266a251491593e6880b1cac281830e86bb1d940dac6112561059e37d8b8e8217030c66e400d801a042c0e5823d036a245448588b502ce042c1db9838836b003408581cb2fae003408581cb15a60edc0da835d32f639f46eb435d801a042c0e58ad3001a35ec0da810b076e35e43d48d76842f013c27241b582ce042c0068d1d32f634320b3c10b0396003411e810b02ce00340e597d715a6335ccbd8d0882cf003408581cb047a059c08583b724620fe448a890b116a108c18d81cb289e01d4480921923de23fc44f8605001a071c6dd81b515a617ac0fb85f90432086c0ba80b706ba085c3d793650f8a1d5c3788ef327921614b25984508520eb413e827f33d609842248d44842f042c1db8167122a242c45a8423063648c41fc800d0396513c03a8dbb15a60d7412181051d0e17acbe589f7042e33321aec10b076e072c00687fb07e60ef48354217acee071c6dd81b50bd66754cf5416782ce003408581cb040b5f5c11e416782ce042c006820532f6341a102d4fd001a33520b3c00d0ff6042c0e581670122475c11e4167801a042c0b3997b1aa61e546eb4167801a042c0e581671af2375c90f8ad31949059e08581cb001a1e546938d5302ce2b4c63441c1838e105c3c8835c836b070410289ec83675314427410b801a042c0d985870c0a245448091ef036a085c202853b0aee497c0ba86c3077606fc20a879107563e9c1fa97cf0f4e661c3fd87ef0d9a446467b989e8d8714ec193810b036a101420a879123d2161c48a890123de18142bb94b3016e) (q (ReplayFast.packedGroup 6 0x1cf485390b1249e42b2230ca091e4e00bc0b7811b1532081a14ac16f064e28220b7cbdd02de28220f5ca87097642b40f5909482df0a5455b829f0ab2081c1df8a9f09ba29dc806816f1eca3e3c16c8f771fba530c43f886708c2122c53f416f94ee156414a8207156e05bc05b82dd0c6e46ac4f544dd956e05bc1038a6b213e18dc26e8f648c6f0a3c05b8a9905ba00ecac39094852b05bc8178895213e0a7c2ac8207077e26442458491212a18dc7b2804301ca027414a900d050a21fc4338b5705b227be12d8fdc8c6f15640b7902f112a427c4c8854706f6081c7698ed7016e047c2668f770c6e018414782e305ba1a64023917b22a526460b7902f0ab22a6c7b2899115120c8c4f74a9b82de40bc2ac8207016e047c7bb8061051e0b74023809492ef1cd4853455982de40bc793855901d23d940948aad1c56559c1589571215915667938a9b1eca1564235829f02de40bc10383bf12ee2adc147900d153e0b647ee803315423ddca9b909504b657c4431800522824642550c0e12bfe530a54fd0ad0df62af2230c5cf213e190428e85e72a3a2ae423094d692ef1564235829f02de40bc1038ed31dae2254091909f1eee151c31b80a72a6e039484a828f001e012c02681191f463f7416f820922a21c2443686952ccd156614f8207077e15642788977156e2ad4147900d153e3ddc053953701ca4254025843115122b7a54fc05b2986028cca7497782de40bc54f829f040e0efc0918f77014e54dc4bb80e5212a42c40268fdd04b6218c8a0828f2c0a403254fd1ab213e50a444a9095156e2ad42188ade95373c9c0b7902f040e04a40178a99853e0efc147900d01420a148a480c8952b02dc85682e7098218ea548cdd11eed2a1e25e84c1213e122c84a416f82de2f7252ecf770d930bcc7fa42f18d9241aa0b7ca09040e05bc15d82f1080e5472178c2f11e4e29742e7816f05a63d941668fdd05764034050829f040e0efc320848b050a425443f868b10ce5622178c16f059a3f741698f65057640341038a912a3a0be41788a86952329742e7816f05a63d941668fdd05764034050829f040e0efc320828510fe219c44790a7091229fe12d909494bb05bc1698f65059a3f7401c82bb201a028414f8207077e29fc7938aab14ba047484f8f7712ee2a3e1798a87a16225047fa4a8595562cb403c8bd494ff02640f681e520d63e8c9cc83532eb60a1484a955f10fd05be1038a7714fe11ac5438f2702de0b2c7ee900d215a0a7c1df8a84872f0e5c2d8416fa01a42b414f83bf1eca0b94050802f32c621fc44188bd104a21e453890951eee50648ad861305ee0f94ce2816e950f11ac80690ad053e081c1df8a871f1e0b2c0218f771fba0394051995b32c621fc43381ed03ca41ac7d1835332bd2a1e80690ad053e3d9417280a132c621fc45e8879212a5064ac391aa94ff29dc80690ad053e081c1df8a7f1eca0b2c26e8fdd1e4e2a16019890910fe219c8c74a7fa01a42b414f80b701420b94cb191471106425441284c1347929de1478206943712f450d4a73a1620c147bb4a71813e04740644a5d94d6286e0958ab68c77451c84a41fd83fa478c96b98e4883f107c1918ce2883f2eac58442eb80865b82103c2eb143608dc52e902f083e104c8468207064629c2103c41f0826071c7698ed7181a2acc29b909f0c7618dc103822d022e1564536934d222242c2103cf770462048c08f82071e4e54047b2441f9e6e2f5c5ed841f17bd297652e822f022e0bec84690b1344629b45f083fd0e363002536d86d182d297611a81c70826650c118908d14da2972538cabf07fa2ac2536cbe107fa2f4252ec5eb06362cd452e935b181a2acc60b8c0f33163052535c5370a5e2ad250dc2eb180a286c1198c13167e29accbd8c3e94d737a41e44a1b980a0bac50d8c13048617f461f83fd1e11298eac28db30a5e370a530c52f1635286e2ad909f163e286a52fd7ed1869297604c88371e4d22560968127025e225251ec6c5177d28dec298bfb0802305a513c3231555284e55980f5181d107e37d8763215a5b4485942eb976a107c1758bdc93d7506484a803b0982279c85642eb84720bac4f58c07182a0fec92549eb85d627ac50982ea944b1d8c6084a139da210548468a1307f62f42509c60d17f60804b6789e90e52303a4f5cc0d13d6492a175ca09053e08e45099853211a0bac8178323157e2adc55e89991561288e2af909e94372c6c2ad8dc30a56427a504c70f13da42b2440c7631955107e5da8a090476107c11e8ed11436288c5998b41040253c430689e9128a2cec440944c944706c4b8c83b7180e26bc4d886fb0c1a42b4b9483f910ea1a5434b90b32c6228863b18c02943b53c4a52925694372ffcb8c8b3894132ef411d8c131da2303460a8bfb0c1a0804a7889e9128a303ca26854b094246ac94989ee93d70fe41fd8afb06465b3c817872905f652f46b545599622156484f441f93d6107c11d49ef981a30546088c0b0df610c4856975b2129107e509841f30a62f2c1fe8bba883f284c4f78bcb17822f245dd94f10f5240f44a28951178648ac45a854b0fa6107c39b909e93df27bc6168c41181228245a149ef9426423450d90ad0e1e0c9c817866117ae27bc35085530bce427c949851d0e6e30cc6008e511675286e37889ed064e40bc39e8731213e) (ReplayFast.packedGroup 6 0x429c073816f0c561b6247ac16f118318ac2af44dd9e4e02747b290ad02de1374244863ba12a13045eb421f813a3d94856846b043e23d484a40e7a15a40bc5a280e70c760574793463b8a2e039c04e8f65215a40bc15888c10c7611ac462c14b15f63dda31dc09d1eca42b453b863a91833d9401790ad205e0ac47ee998d0d2321ac4128a7102963dda073d02f013a3d9485680e7213e225425e8ab681cf039c793902f013a3d94856816f0c561a441739587212a2a9c2af469181ce3c9c04e8f65215a40bc158816f0c562f8c543855e81cf02747b290ad205e0ac40948a1b156e2ab484f84c1152a42542448af0813b42b40b7809d01ce05640a8909f0d22489458746919fba1a44154900d05de203639790b081cf0274856816f0c5603a41658fdd0d92039c84f8aab0a6a2f5a364c0e905963f7415c900d053e18ac7938691213e282c431914114ba03a414f82cb1fba282c431914122ba0ae480688c521626524364409d813a2ca40b7409da05e42b4793880d2ade0134806809d02ae2d1204ec16f0c56039404e80a71eee048c02d9343156e220c41680fb09e2146c2ad909e901b3c9c81790ad1fba00cc1578a0b10d6230440d880d02ae40bc588846b040f0384103480d9e4e42b48178fdd055e282c435881b118200cc0b7862b01d20b7c05580e5009e4254406909f0e6242c4a81855f1eee11ac0704b578e6642c214ac737052913267ee902f0e1e18ac0a985170de202dc14f82c7201a2d5c85895030abe3ddc235848b01464254a69886d1466218c2ff94832282240414488d30db613225abd55512ed2d5639b90b096a757c402d8206969f3f74793805b205e00cc84a993301c257c440a8e2922ba4d5c39a8b4d9fea0c04858470d9fba40bc34682270e1a503484a86e321621a2c8068e292bb25632561c03310d6206c07087351eee540c85844a59fba40bc34684a513230a7c4c844a5844e4254345862b0abe11ac28b80330de202dcac5886d1466218c43585ff290645748a0881b120203844698f770992540c25290b12b5e56dc58a900c81cf010c0a880e7201a0aa45a490a713d6122c84a8ad715852d2624889ea965342b4817862b16522d1639e909e965340bc8568b2909222bc2594c1530abd2c7602181532bc9118629f8460962f1ce484f4b1585fe3fd2588d02f215a427c406909534222c0639f90a694bb56d47bb46919fba2c0484a8f270066282c435881b0a7e29743488b0f8e72429a52ecf2727fe11ac03e805b00ba2972580cfdd1e4e11cc25c8a3295ff0bd48584afd819214d40684a6b805e209440d8a6b01912bee0178a71281603824a1cfdd1eca3c9c017869708d62be44a1812b213e140c244867f214d2be67ee82a7122640324a1cf650c6e00bc064882310322be47bb82f312863fd257cd90d1ec9087e793802f08d63f74159821f205e04a4505886b104a2ba640d80c9000a01f210fcfdd05663c9c017816f0c56087c84f8489214e223c435882514e23ddc36cc8c51585087e7ee82b30d0a3c9c017812b097a087a1e1d00d07862ba2300c73521610f0e33e80a115aa12d4300803b1da23b548c98823103e201445e914126ae10d414495af29863fd4a4186d9216223fc18488f10786423257ad02f1eca427c57295711c552b9625d812d00762b9406986450cfa207c85391411f1a2b46823900c954f11ac543868305622a9c5728ad5023e427c0508f7715a24032579c699059a57e2577c68302de18ac56a872d013e42c44628f7695db201c435882523262ba639a8f772162051ca814ae5807604b425d946b01a52b8609089e695b71b5cac8825a95af231417a8f771fea243c431825a95ab00eccce843295a312441828acfa14e2b0e39690b09583206439a807d01c242c4368c05d0da23dda553c03b0562130443c913901a52a967b2902f025200ec7ee956704b657c443580052b85140e31b816f0c56140c853888f10c621ac8a0882514e23ddc46282ed216256bc80645038c6e05bc315868d1226403428180c9151f208c433958a8a07046c08e855b1eee140c5474aa3825612ecac748f591ea3f72550c2f31eed11c62388432953f403405095ae953705742af41eb814200ec09681eb13ce207c853914115122a66ad790b095233d9401d902f02de18ac7ee956704b621ac41291931eee07acac0909e83d704b40f580d295131aa48904a7f9eca00bc81781291fba559c345821f843e034a53bd09f005e04a40b7862b05621304069881f10521cc4858855509e2140c7bb805b013e03ea535c00529b11186299846093cf11c44f34a0985f63dda4f5c15f0abd279e25d867d2b1d18de050809f15211376315855f213e04ac25e84618a722c3a16ec69727fd0a5e23b8473214e684484a4295aca642c2103c13d1eed05be0b78bdc83d712f425d90ad33f242520b7c16f052e2824103993d0aa6184c0a7909f1eca07ac5eb4207852e05bc103814f1ec9081e14b8295205e05bc08d82070c6e137214bc295205e05bc10383bf1e4e1184235993d0aa617a42f586130472282414f8297027a036c7bb828f201a0fb4a61948f10fe3e8c40c803101c10a5e84f8f27205e05bc08d82071eca00bc39e90ad0ab2279c14b82dc8ab31c24cdf8ca888c311842ac8f6493231c343718e288ab305bc14a902f02ae137684f873f0e6e))) (q (ReplayFast.packedGroup 6 0xe541cb90a708ee536457d86d0872f02740b782c7205e3c9c07386ed1eca00bc259909f025e034c4118805103e45041ca8397201a411c32584352b663fd221ac6a90dba1a64126830b249e44041e1c30911e50e5e163916b02dd0e567b28f27216256dc7fa8a9f216240bc793909f025e0b0417f8f7702c6625c27a8ae681cf027425984d709be42547b280350252034c411881f100a22f48a098eb214e46e47fa805d2b6e42c4073900d208e192c13d40e7860a3ddc02d80e685bb1cb485342c7a15a40bc578816f205e0a5639890b103d71a4c439416f9e4e40bc04e84b31fba00cc0b781eb1eca559c53f8129212a034c26b8823103e427c43388052282562c32186450e6e42c4568830506023ddc89a8ff483d740bc7ee80330966137c270909f212a04bc3458473146610cc71488c3103a038403e8f7700ba2c520b7d02f215a3f741578f270066463c39890b110c645048ae816f1eee016c9a180e7201905be7ee902f055e3c9c019918f10c6457418587e31fe9039e18082731fe9027604e80e703d62bcc0f5809d01ce0a547b286371fba0b7484f82c7072e0e54853816f054e40341768f7702422b8484a8697281a42c488984f502b62ae20b7c39705ba427c0b7853317c50e5616e909f058e11ac7ee81eb013a039c14a8f650c6e1a34aba8913212a40341538394872f0b7484f82c708d63f7404e80e703d60a547b280390c6e05bc14f8afd1046219c1ca90952aea460485343958d1612ec56a42dd9fba027438780e702de18ac0f5809d13d6122c84a82951eca18dc14f82bb201a2b5c56d90b0852b0b4cd0241eba05e07ac85382950e7e427a14ac1eb214e0a5404e8699205e0e541cb846b01ce0a54ac39095013a0b747b281eb214e145c817816f0c560a7c16083c2872f039c0b7862b15350b7616c815301d107ae14a902f01ce02747c695fb2aea403414f82d9212a3d9416e909f15ea11ac0f542dd813a0a5407395fb05b23d94aba9095007605bc31595550922046c16e4295a05e0e5c84f8b01072e427c817829501390e5e7ee902f01ce02740b7862b09923d94ab38039072e124457690a6872f05bc073809d099267e45489094843f07b412140e7813a039cb6b821e85e31a64166940d216248940a090a7052f1ccc84f421f81ce3c9c04e8fdd05e2427c14b8f650c6e0e5c853821f08d6250c84a868b15450e5e79382f1213e0a5c7b2812b01ce027431b8fdd13ce081c84a869715f1087e346928512263fd48068941043d0a5e178909f01ce027416980e9027e0a5c1cb90a709321a5ca068b56872f3ddc84f809d02de4714858911309ea14cc6124297852e0bc67938fdd0066039c04e81411eca0bc42358943212a1a2c28182a715f2403434a868d05da42cc8538f77321a205c43288bb32961da446b42f181ce05bc315941c840f00ccae2888e8283056416980e881cf40bc178909f16020bc484f902f013a050479380e7040e3d948178129005e279404e42f19e4e40bc1038f6501ce02741cb846b05e255c471588c485e33c9c81780e7040e3d940178129072e10d4853846b013a1a641ca8129005e02740b7862b053e0b041788afb201a207c7bb80a12282540c54c443588d6145c7b2809d0de205bc35e84892ae242548068e2b01420324411881f117a450482395af0c8a10d4a418905124e1d021cbcf27205e081c7b28129005e02740738699228e0b7485399331582208c1788395a81a1802178c29f05820324050900c85bb3d9404e9571201a38ac05080c9103e4504ad7821fa49e42c2103c0e72dba02720a0d1c516a9039e8178f271da63b5c7ee80e70236087c2358141213e081c7b29567154a29ac84a886b100e5624ac990a70d12123424090b30dce3e8cc9a835320d60e541cb42079e4e039c10f814108d63f7481782dd214e12640278207053e4d7471442078066081c44742dda05e0274346899108d63f740198ed31dae0b7484a82072b16095c34490b30dce3e8cc9a835305e1081e435881b040d0b7608d8b52828311ac08d902f1fba00cc04e81411eca559c55290950912429c4038ac110d6208c5744141a05e3f7401981411eee038440a881722ba219416e90a7111e4d5c39a8b4d1c510b767ee82270e1a425414f825a843f087c84f82c782de0b1c29c816e852f427c793816f052e0b1e2998c18843f039c793902f1fba00cc04e816f0c56087c7b295670d9a429c3488806843f046c79382dd02823ddc10f8b4f214d087e02d82dd212a3f743868555053e0b1c278825b201a218c05195ea81cf3c9c8178fdd02de18ac0738f652ace04a455b84a508d62a9484a821f0a66427a10fc46b0912087a252c16f156e18ac55a852d1445039e8178f27013a05bc074829f01ce11ac252909f112a14cc55b44a59fba40bc31584a5043f429c561888e81cf40bc793816f1182427c44a829715690276073821f02b642b404e8f6509ba427c25e816f0a7e2ada10fd0ad09ba427c587863b043e137484f90ad0d261cbc43990b08c7742b404e8f6509ba427c25e816f0a72306226ec09d1eca42b426e86d91fba561c31d46d982de18ac07384dd1692429c04e8f65215a0acc36c846b150e122c57790948db318ac4f544dd81ce058404e8f651e4e42b447a846b09ba3ddc08e8ab7005e643440b88210dfe29c226ed0ad09ba) (q (ReplayFast.packedGroup 6 0x3e8a14bc2f51fea2c5c25984d904d724b484a424585ea3fd435282ef201a0aa436a91791411069e85680e7000a0274354817d1fea069c7b2826b2242091400280e705de403415580a1013a12cc01783dc84d7027400280e702fa3fd40d38f65215a12cc7ee82b3049266a48064249800a0bbc07342459e4e0e5c24784e8834f42b49128fdd05de403415486a905f63ddc48788631416096c7939961212905f607382f50009039e002809d096642c416080e715e63c9c0be90a7034e3fd414b8f650c6e00bc49695b7212a21c426b8821213e04ac06541a782fa429c00282c101ce2bcc79382cd013a12cc37691331eca4254c9986370cfa563c08e8aa082fb001416080e715e63c9c34c82cd2162027425992251eca09ac8998637005e014484a8fa302fa403436b81a71fea017412288712b6d09161248425229622ec400828d22ce05ac1df90b3123641420d3d1b9058105f6073916b0581039e16090b1000a02747ee82c70576429c0738f7705da1372073cfdd0576429c0738ff50cfe091416090b1000a0274259805f2b5a21c441088bb08e23d9431b803905ba032cae48121068a427c26b9095084a2a04400856f02ca05f47d18045034d11c633f84b309be138484f9095008211c2073d0b10576429c7ee82c70582027407384dda01a0a9c7b2829789be0a5a16ed0a7013a12cc793811d072a11dcc9984d7213d0aee1638fdd05760b048588005013a12cc8dc8ff509ba40341538f6509be138484f909509c60b7479344e38d16010402e84733212567a26ec2c11fba0aec1cc44d580b6049407d44c9890253a4ac442dd82a20ca2163cfdd01360aee16090b1000a0274259829f05a60aec7b2900d0c6e1b5ccd28480858342c400290ad05820b1c16e900d05560aa47b28fdd244a129225ed04320d5129656790ac85bb0a7c85684a52bf60b72252d0ad1fba0acc83c8f64858f0b0485890ad000a0b1c252900d05563d9491282dc894b3c9c85682dd000a0ba47fa809d096648947b2802f05da3ddc08e809f0196577c41142c79e4e42c48568fdd094a3fd416e90b10d4e42b416082a9201a0acc7b280330d0a027425e8f772b9256b443884c9212a136416344c991760d148568685048a1b4c2598425150223dc2b7875f0e9648f485944bd85da0012252d0ad05823f7415480e720190b0685890ad05820b72240c03923310b0685690b1000a027425982c1244a1a4c7b284811e4e645cd20900d014256bc441882501a2033c01b803b02363e8c84a97092afe123c30b91d90131120600292251eca0274259802f0902123615a809a8903669c80643ddb4a20342160d0b1215a0b047939705058f1cbc84f42c19fba1a14858800500660b047b29a251fea0bcc0738f77201a578c53842c18d0a42c4002809d058e4034160825f80661a1425982f31eee46cc43f888510ce22f4407825f0e5e1c0c1a2909f09b2425454084330eda11ac87490b2858f1a1407382c1b44a3fd2073c2e9000b40bc002909f16020f741608005213e0b1c073902f2bf60a7c16c924f1eca11ac2478ae521290f76002909f205e2c047ee82c705820f7421ac29f26310f76817809d058e0b04002909f09660f7480684351eca00e409680d31046207c433914121be1914b2b44358d5212cc2709095146611ac92643dd8582001484f82c7205e027425983dd1eca00e409680d31046219c40283051eee0c044fd8ff487bb0944354868d0dba3b4c76b84d509c61c441ee830511e6440492742c1800a427c5aa902e800b0b1c0738005008e1a641608309853e09aa160c2c7000a1a64073809d09be3d9426b9095007612cc21a90b10dba0e5c853867d0582403405080d115aa208c40f846b100a4504144864b0612450c7fa4309808e093403286b5012a0c242a288f28583039c00282c70d32011c160826a886b0b1c00280e7013a137c7b284d7212a00ec81784b3086a40347c68976886b02844cf80d0800b0b1c04e84df09ae4254ab380051046219c4f74005800a42c4163809d09be559c7b284d7212a00ec81784b3232603447bb80a108690016163809d09be559c7b284d7212a00ec81784b313de218c435915d104a464c0688f77000a028480682ff2b3e3fd2163d02f215a0b1c5784435860a403219ec48f0d990b1e07382c7215a40bc19e8b45072f1244544433da05e42b4181c73121610b1e856902f168a42b416382e71fba40bc157809a858f42b481780e7013a136484a8af11fba0104856902f055e05bc7fa918f10c645748a0873121620b1c80695d1000a5692163c3052b523dda0b7c0651639039e817809d09663c9c0b782c701ce0c0c84f812f0dda3d94712833d214e11dc1ca8f7705fe1ae47fa4395805e027cc86940b01950cf6793809d205e05bc16380e7053e0c0c84f86ed1eca00bc712812f09660cf47fa805d0e6e42c41828f77013e032c4fe8822867b1b8c34c824d0d5e10d4900994d22661434b7a82fd0cea0cf452492c909cd0c0e34c824d013a12cc26b84df212a3d94712803502521b8c1ca90b1060a3ddc02d809f0196208c40f88bd105263ac85386a901f613c418188f2872b027426f8f650252135c84a80350e6a429c8dc8ff500ba56dc43b881b341a01f2073c2c702de3c9c817809d0966039c84f812f0dda3d9401780d31046207c40288192282) (ReplayFast.packedGroup 6 0xe96559814115390e7662483a519950bc600689df16550b4e3b1878284f301d460842458c12529a0a6c00d157e2af40a68a9282b3171c1db81b1108904fe006813e829b36fc56f41418ec624c209fcabf157a679455440fb8c121d8c2dc9022800b03ec0ac800505da403479382f31fea09148588141213e04fc7b289411fba0b340a483288283091485880fb000a0bcc7fa815905da40347938141029a3d941948941059a3f72122c0fb05f6001607d8f271eee0bc484f8005214e2d5c16982f505de3fd413c900c800b0bc484f8f2701f63ddc1698005001a0e7485884f5048a2c24583911331590916178909f1eee0e7485884f502b203ec1938245000a003466f439d9e4e03ec7bb82d3000a00340ac9319064e2b621ccc53316090bc679380fb000a3ddc169800d15b2058407d42d38d92056213cc4770d4a016c0ac912b0d7209e443b8f6505e2206c7ee803300f903ee7938159205e03ec08d8129024604bc7b283991eed03ee002800d15b2338c07d82d3213e149c0848cde85a70014006814b15b103ee8178f27000a00340ac8f7700b603ec16990a70e6a42c436e83010d6a18ec34c86ed07863d94712872b09e2138a169c2d301f73c9c7bb805b205e001400681591fea03ec85393570e7e1cd43528877213e42c4342881b053e18dc26f86ed281a3f7434b8033326601f207dc1592ca603ea1ccd09f09be08fc08b855a81f740bc7bb90b102b23c9c091805b000a00347fa95ad0e6e1a9c43b909f0d0a206c416829f09120e640ac900d073a028c26f80fa8c773f748178123000a00348068e2929760c94322863a8d93049408e909f02823d92348c1b10b824e5a271c09f111a45d2169d1b902b103ee07d84f10aa904fe0ac813f0dda0b4c8df80e91fba013c25984e32129050626f81408d0b45bc13d4637853e3c9c7b29567321a44ccc994279896611dc02e815904f224b443b909510361384a6c8f64891311ac24480e1006a42521cec005001a4034712863687370e6c1ce467d806a235a1e1c6b5049e1ca41e142df85be2722325c00d15b1190e1a28276860736a453142df801a293a15ac42b085a3a22156ce4d1d1a0ab4700424984923a32154c47310d9097e2d481f4848b1a34c4c97232bdd0566856825f205e056412283010605097e0ac82e904890566002800d215a091480686d502b2097c8179a690e7a1cec398909f214e42c41cb830b1e4e0ad47bb425f82b24034856824515fe1b54396872f214e427c35782f3244a44847bb8f6508d6122405182ab212a0a2443d887882b340348568fdd0552056416f809a82b340348568fdd05520014006824501360b946718aff05521cb439790a7213e05bc0ac8f2704be1b2231dc88b10ce563200cc00f0032038a31bc90f22d9180621c91268a0702ac15f94a0852b0b2ca504245848a42b48178af1048a0a547fa42b5824652ea14ad0ad205e0a54793970516890a56366846b215a40bc15a809b052a40bc8568fdd05be00cc505886310d6457440d95b701c229ca15ac29f05620abc7b2960d1fb9078ecac81e30d550ace02396c284d70a7c0714245848a3d947fa90ad056618dc1358f270a06057c58b90a684d700bc08d8005001a338c300826b102a205c41088bb10f24254899829f056a4034050890f019a3ddc299814d213d18de7b28ff5215a0014321829f056a403436a863b1e4e140c85386a522f23ddc39686368c87026c06086fd15c518ee002800d06522b6414f82b5017204748068f7707be18de17d90b084d70174135460188d61dba159cff5048a3d948568fdd0566026c172998d10c64574176860100be3dda300c2ef2b3e42c2281d70503d6203484f44a58bd2458a122c245057246ea122c4a5201a001400690ad0a063f7416582450e9a026a281c2a9303912968568503201909168569225214e091425245039fea001405b831b06520a7c1658fdd001a338c56c86050a7e556c451890f007a218c8c744dd9ff63aa2240c15100865aca238c53d1b5910ce0a8809887bb07bc0ef85b085bb302c6068c11284a303a163d147122e4512160d04b1faa0d347ce41c5838a08c215dc0472c210a5e8ce83a881a713045c740cf8efe167caab4003819e000c069426b805e01f2124c0091c01069e7668ebd0ae238ca0bed1413291039e15790a0819711ac2399a112125027612d9092800b001407381a702fa07ac8538af31e4e027425986ed1eca18dc01782f51fea017412484d7213e04ac23b80cb281601f2124c09d0966001407381a702fa2bcc79381eb214e0bd41358ff482fb3f740d380e7000a0274259817d1e4e092480682971eca00e415384811046219c86f825b0cfe4254853848f249d0a5e17a8ff51fba0b4c17d8f772632429c3528471320e44aa0becfdd01ce00140d3809d096605f47fa8297213e092480682bb1eca0a9c2408823100a1f8a15dc05d006612cc27090950d1611cc21988c3103a01f40928a08852f3f740d3809d0966135c26f90951eca1a2c124900d054e2a3c24041a7813a001407390ad034e429c1228f6505ea3fd435282f51fea0bec7bb82ef201a1b541559178851b201413c4245848a3f74177900d0daa12cc14b8f2705ea3fd435282cb22664254b6c90b305ea3fd4177900d34060be47bb80a3225621c48a588bb051a459c1df883b1142)))) (q (q (ReplayFast.packedGroup 6 0x252c47688fd0ae61e7c21786bd0d8a1264605417f944a2acc194832082530d9c39885e2823f18e431e863f0fe602c408f812900ea0d9c0bf85e287032e3c2c58b8c82ff04a439880748253050419483f1074a0b3c16883f10ec616e4308889d02522dfc5c793652cb213a2094c611113a0b3c16883f10ec616e411a83811ab231bc42e84e909d607e46ad842f094214ac2b9987511c9047e31c863d0c7e1fcc058817f07e204a403a8367023e2bdc22085e3a7ee08ea220d1d9033a1d5ca0d84410fc9047e308889d023e1e042f187570fca5d9c2c58cdc8bc749f40ba85e28f032dfc6ac83e90b16355a2f1c611113a1ebc99e884f10aa25443e286f120361af4a62847f2af9047e308889d046a47640ce875703ea506c0d684410fca1e7c6ac8c6f126624d42c581f9225247bc6ab8223043614f408f901888831af4362849d19b504a605887f30c7a18e40bf83f102520e9657b83a507031cbc99c412981621fcc0a087630c7e18f431c817f07e2184444e8129070226344c58b7f04762e3c3f281c1082e071c35e8791088e1ad41d3878120350e060f881298ec605d41c0821d203e04a478f417f8c46026c1fa87b90bc61ec40bf84410e8729a411d444192de25c48ec819d0ee61dc422045e380ea1d8c0a0832118862a72190c09b0dfa0c8480e97ef203d1606c7b91290a174e6c27bc0ef1e950fbe724940287d314f403c8f1c8203178c2c040dd971e227454e40b189ee08e40068b2d0e821fcc27b88f701620fbc1f9840b2ec21e443a1863d04720fdc06f8091138e154430a800d0362035c1938725051e058c08088a117b654bc1f480dd0a16445c8ce84451dfa139c68d85f7223522860069205179d1d0e47b891687df08e4006984d0472245c1f783f1001a5d8438a88a1165e0c7c37e8423115a22c490c89270f821d0c3b186bd2fe6279459e48a187e200342e381b12d3a108c8ed88ad02ea486445087570ec649f45ed48a1b0561f021f7c239001a25da058c7410fe613dc47b88a1001a08e431f863d0c720fbc0588b2c87df00345eb40b184720fccbb0840b01220fdc006862308f20c9c147872106f626942b3952f01625b8c77e8df72dfa46d4b3b875122f60fba4d2d7610e421de45ed86fb26161d8cbfa8bf117da14742ac90cc914322844d283b7001a272611c8b2c934b0fc400689ed2ec21c5423c969d084622c449387452ee22f5a450c239001a22844bbcb2d12870034b8c8bd0914308e40068bc111422caa06ec9e501ba446c8d448f7846e13de3a087f311ee250c4bb800d04762aac00684f707662f3a27bc79107e6102c0df98452ec21c542e892e906460244259800d084622ac45688af11b2442c90c88fd134a27243b297990f821e7c35e86c50e721ca44ef911708aa13dc60d89e58a9a5ea24efcbc5333230ba4e4cbf31772159c2c891173332119c5f849a5801a18242dc8763258e0914a5585730f821e7c3d687ab0f0e00fc34186c5134a23e24bbc94307e61fcc20882350f2229f4bb0494392861fcc178c791239e0bc24a1c7f314d223dc3f9850d87ea07043c88417038e230c223830b0f22071c20b81c11186111c3ed8977049e3a0c15a8942888f093c741850d088d267e3c881c1038e105c4618991888e1f6c4a18977a7920ce41ba83a69287105c0e3830b21d639da223c1c71d06185431193ef328a18f42f885f50bf21ed43db80690d6e4dfc68d8675094a139422395e691ef1d0447b87f187e61fcc00697610e2a2aac0068bd706461fc4ba64941801a277c30e8bc112374a7445687f1a432003429b96932d2221b43f848f78e821fcc462c79111ee246c178c2f10ba2231248dc8f7239d245e0068bb492272f04a788bba91ef003411a8a69165a23d445198b491eb0034456921911ea2ac45ff85372d2221b451048f5915a486400688f3a9e22f5a46bc791118b06fc0f8841511870dccaf448c18dfa0c7cc2f92530bb25c9a45dc00d063e0c8c55648a3801a289a43dd21910da21ea450c00d176a28745e84895801a40f411a8fc71675223600682351671222e0068c2d17de2adc1d8929d11564b9c7e380ef0fc6309243dc00d108a5a445fc876d187521ce006841d08460ffc1918abe90db1bec97e486b8d8a14bc1e043db87b63912430c2012f4107f61ff81fc8f931c6c29587c8908b1bec50348218df6208241dc6fb1042255a414d7c50df622b4410d219140d07f60fe85d91db9207e47e86c50a7a5dfc713879e903b14ac9ba4819801a3be455e480d881e3732400c23715791f8e295992c8ebb30245fe8c010f0a1d723b7c00d19ea4afc5ff40b18ace0fc43dc95212a3e082c6e680b1056e0b0c0b140bd801a2d0c59b8b3b063e02f23afc00d157e4afc5584741801a2f7a2f1c84f10aa23a42f146e78f0a041c5f58b350dce3032398c19d03e11cbe0ba81f08e233394473818317a51c363d48785299e4a62381c00d167a69ac59946ff801a2cac6df8bc48dcf1d94851860d29911b663068cee8da7003436481f102ea067447386d1978a283c5f246c9801a2aaa35cc00d15522abc1ff96a48d0b00345e48bf707fe0ecc20e88ab31b6615c4304341868246a2322c00d09c6122431b8be08c7700345f04637801a1ea4cbe83ff176912261db800d188212245e444e3801a2cb2244c1b12d310f0e606947f1815) (q (ReplayFast.packedGroup 6 0x11548aa8c0e8257184c11c8beb182a1d942e889b51372188c2c8812b181615f421c89e5196a5b94a208497062e06541b8919a8257184c2b38ab3136a26e429e86c508fe1e7c46e894b12663b945598c0f1426673ca0b979c8117016405887f3023e08d45de823915662fac60a87651822182431f863902fe5a4c12287c1181a17842ee86f10116302c095987b181d04ae295987512664f540bc879e811714f4362808b0f3e10bc49984e530ea129c6074059823e02c41fb8059047204ac69b8b970b8e060431f8237190a4be47048441108104ae058811f00b208e409541878b0e317a095ccbd0b0e2d7205cc7151021016608f812b00b20ef2035d68100ea24c4b248b7080b304ac08f862b12f60fcc04880b10c46174411a80591a6e2c2c64281f929fe01d42b386130c7e07840f3927d2c32191c3f494410f16665c03585df1b225b8c29b80c30a3e3d4c7978d99069a5aec1638f3a80d758642b38a5514b2164465a860108ce361c6cc84690a7a1b1407a806b1ef101660588ad9023e18ac4bd83f30256024405886230c7e18e40f081e70372592403a85670fd21e2cccb964900ea1fa43c5874b24fa5104b8e86472c3269243b28611046a1744311889d00b231f410a80b930925bdc8bd90c082f31cb447140b991a235fc8a3853d0d8a3f8c1a6905480b3592403a96190ace1d943088591196a18042338469037a016403591ef24322e543e087c3030e05e437c86f30bc2086c05c82b7147e28ec6c0936b0a561afc4be8f78856f14f43628f29023a3de20dcc1e70c22188c44e8d2f0372159c93e96190fd232d43ab842f0f1634b4ccb853d0d8a170c22a88ca83731844b40877900ea0adc0dc921b112e5d1a0dcc7792d02184444e8d2f046a317c50c8a170ba2188c698852b01ea06e47bd86bd08761274392865b0cd211941b88118856f34b429e86c50d9a432210ac1f90c2222743098b950432216449a884f0f3e4f5423f86bd28d235fc90d8d8a837b216449a879f27aa1b1463d8d8103f251a20dcd68100ea1e7c4998935282e04e690c82448257047c315897b07e602440588623025606e469b8b971616060431f863d0c7208ec1f48d87037a04e44f283410af906f6b408779034a3e620dcc1b915d6161c54e41b9812218fc11d82090c2222740dc85870eca59245c780750ace38e45c8852b20ea51040de81752c3232d4300937b171906f683a8f1d1f2a2e542bd893520da142c3cf8475171906e6308889d1a5e2dc40a083e900ea16b46968ec1126904ae08f862b12f60fcc04880b10c46174411a81b91a6e296452a8b0b190a07e4a7f80750c2618fc09c8591056e04acb72944102ea58640fa844306e504e658585df02723642095c61303f217440de884f11ba086410a85d5016e0adc1908f1102563e52190c59114aa29640ca857b09ce12ac253993b1b32361c2959450856f159c2e8862324fa15f4bcf81dd1b0e5c4c29e937a837b184c47e847f0a16361a0dcc0b1023e18ac4bd83f3046a17441fb86230c7e18e41d282d105920adc575897112de2b14b2481f900ea0d6c0ba927d2c32191c0fa8f972dca510434d81bd03721bec1908b0486b71d943088b95043224d442a879f12a21b14b498b030a162c1215bc3f707e60b3c2c79a4905921844315897b046a1744311889d056e05d493e96190c8e07d4b8e96e528821a6c0de81b9064234bc7c0853d0a5635fc6c598491d9e0bdc88142b78c22227415b82cf05920b441ad8c7d10ba31fc2958fcf0bc641ca1adc611113a07e410c884f10aa226447e847f12a216b43b2835b0f3e1f0439c85e39eb2254c80245ad9a5e142c696458fad021de478f907502563d721d2cad9074a692430882350ba2188c44e858f02ea49f4b0c864703ea1d5cb8e96e528821a6c0d681bd03720c84b71901b0d7a43a43cf984912663b3c89483f928b231f2190c4450641163e308889d0b1e213c4a58219249207e43e1876518bd163e47e847f19b63374285c57d2fc627921d2d6810ef2407c78f812f20e90dce0de81b906430dc4015411f823e06ce0588ce4823f02c408f81b306ea0dcc93e832106ea0dcc93e83a500e911e6b1192c4836702c40d98bd2864302c46088a250c1218fc1904441a25202dc28541b3888201d41b386130b92159c08f87f30162188c31f8239046e06cc2c7837d001616b43dc83f11c5e026c3878d1307b211e41ed45ad8b8e18446378d5903f2693437d817524fa1d5c3e09507128a252c89488fd23e21e7c2d686bd29f25d9a005cb4b171e2dfc0fc8b590015163e0d9858b0b1e332c1f8809b0dfa178c0ba927d0eae1f044a588fd2ece1e7a2f1c5c70c22693463d86c5298a213c4a592492a75163e4e3858b0966262c5bf83810f720fc4362810301362e4437e852320e241cc392924c83670d9c30887af03f663dc89481b316ba171c356817524fa47cc3ab85e312961f9447e86bd0f4253e490d858f0b5a47c433d46adb0364cf463e88550d5906ce2c58b5d0bc649f40ba933d2ece06ca2f1c7572ece1f92220c11f01620e9611c92ad16b904a611b8b4a823f02c431f811f06ea0dcc93e812918222894304832182fe48e43e0982d17f505fe2dc832082530dd41b9927d00ea05041dd8b5c823f18f431f87f30162047c0948c11144a16e4304817f07e22fec91c8321929e) (ReplayFast.packedGroup 6 0x77c0f287912ec2102c2bb83ab05ea1de461c8769203d0f7611c861501b21fcc04883f307ee04cc2e880590c4618fc0f681e511460f74253885d088210a4024847f0ef2127c1d98765203d0f7611c800d07ba1de455581ed001a127c1d9876520ea14ac5ec449f801a2f3a22ac00d0396115411a8bca88ab111c44a888c888f00345e0903d1785087629b887a834300345f8822917f104ce11c80d900b201cc1fb83f30fe608d422381a1182a2c2c6428d9103f2147c061853729e6366442888352ab204cc18d80ef081e1ca4b5e41a197a61fcc11a81a100ea184c0ef81e50fd21e2c22a41a183422c1457598252d2506862dc849f18be06840c5821c893f292c9998d2e888f03641f987f3046a02442e880590c4618542238d37182a296464281f929fe01d490581e5093d111e5e9861501b21fcc04883f307ee174402c862303ca111c4b88aeb2c922b7c905849f88fe0f72223c05903ca111c65a80752c9232f2223c05903ca18fc30886150fe608d42e88623088e129c2208429085e012423f968100ea592469686c50a7a23aa23fc5672a46491c338878b235e45ea223c07307ba5a0403a96491a62317c696852b03f2111a1eec1e50c46159ca9196190cc61e2cb2083dc81672f2c5e180b3177d036623f800d01b22f7a23fcce501b308e43f98c43046a0362233c00d19de2b7c60e832310d5076e00681df03ca1e440ed8bdb08ab188cb0c93990906462a0edc00d0c121d8c22a40d981b20d9c0ed87f281b3119c06c8469801a2f6a233c0d9001a2ed43b180d90c12003422acbd107f6228cbd140d997a608d43f9805901b2115403a819d2c323df49cc44558ec61154232c7630b72158c308846506e62c149b2883f0df6253c5b2945288cb07e4bd98cdc88ab068427940d98fe6036403a836703b5036631f86150b2e0fd43f985d100b201cc22a80d908c911561b9845506e11196232835b18de14f40fd844688cb07e422a8d570a7a111a22ac5b90ac618440c0d365107e251405b944d24f20602223c6110d8a4a0c907884f129610bc99f40d9882a022404681bf07761e44b3792e923d20eac19b8339005612ac06c844109d6120c68d85ed0d6a13fa1aec00d0c220d72220c4e505b6139a1f4c00d13790e96640800d17890dce57b800d15610dc6562800d15510d6e63d800d177d0d06581800d15690c864ad89270f9108665cc8b97171e2e442518b99172e2e3c5c68b9334ae2e420f0c7af0ac6182412281810de25fe44a241818f5e158c3048763048a514ca43894e81632a745cc8b8d17222e6c477406da85e249202cc0b117a6060411b81e100b202c43f9806d19ca086462481cb03f22a341f8809b028201d45ac8cdc84330adc10c8ce4856f072c546422380ea5a04d0e4219875e050403a8f8702031ee424f8eca80db02c467280b100b206040f0863f0c7a18e43f98101046e0ebc0a0807518920fcc1fa8367133a01b40ba927d2c3222243b88429082a3b2c4fc96ab074501b63c881f9126e08641fc884b33860e9c1d19129038601b49cd80ef056a59ec7a54101846e339462483f501be04042c08cca820307e43108075343a04043d7878c83c3060411b818100b202c43f9863f0c7208e45a581e104460fc45464223877e08e45a581f9172e026c1fb86fd0446002e0058b8f0f2a2e9cbed42238dfa1ee4308898d13160ebc25982230702040c3628b910a46115cbdc8810844707e44c6898b0f2a1f0419a840b2ec248a44a283a3035a070c0e4912904462c9407782f502c507865cb83af07e60fd45bf879103c22e3ca788945129e44a442988ed297202dc1638367056d0b1e30880750f2a158cbab84b52899078606f81e106ce63dc89482b789ee07e4848822307f252220f0c7af0c2201d43ca85630b725eb4a534181816206045e941b3913a2e3a080c5630c16060c080821905b6212c42788f111d21284a4285748303060402c81b3046a2a320d9c1e1036508563d9878514de1f3ca7d8b9083c3060411a8059075e02c43f981e1153a29a49fb8af706ce528c03a41e18fe6060453480b100b2060411a87f30c22227431e863f075e0fd420b81c7193e4fdc3c88f5b3386230c1b3833900ea05042dc876316fe2e3c9b2883f088e253c05b86b511da346c9cf41bd86ce4fda0c0c0b117a602c467280b1037a060462441bd81622b620c0c1f90c220604315897b07e6024402c83af0162188c31e8639047606fc3c89761127207d438a81750432212c427999911d24b1c03a8567222e17ec2828cde83731cbc4f04181847618f446b87f282ff1d54bba987e82f32fe41da8b4282cf2204122412b989256f4665411f82ce2e5a045cb7f08022d2a02cc0b1023e01645f5808b166a1fcc04883f707e630543b285c70c7e5e4c608812b046e2ef40bc8c0b02fe303430686fb2d26541c4a7894b0b2a211c47e92f90f3e5d840ba86bd0e2a586490d842f22ae303a0bfc5c70a1632d449e81752d8105e63b289b513721b143cf89351276486436796930f82303437880df020613a4607842f2f6d04ae60a8beb166a5e4c60885670c7218f431f87650c462acc11d882b181661c43ff408b816201642e8811f17d61fcc1f98c15012208d43b28bbd04722acc04586130c7e04ac60685372d2625144a5912911b223f423f93d50f3e302c35e849d2436))) (q (ReplayFast.packedGroup 6 0x75436285230d9a432a15bcc33001a36620eac1d51b0d0a5e642800d179108ae00591fe844701d461c41df89121c446d341d9882a21d20d9c0790b8a0edc0d941d5ae32359a0e2c75525aa25b205cc6fd017105fe362817e816368bcc964099847602c41f98099017b002c05e41c38b4247fa0d9c53d253a4d643628e6f115d02f6d11994306160702058c09900164b0a04cc00b017a026467380b10132002c87b81b32e5a002c87b87850386071413c81d503b22e3423e8b9083ab0dcc0ea8b0683b3076432b8cde83b3355c6c081d59f0a29ba0e2c611294e05044a58463171902c61bd8099001643dc31580b1182e369c5868b991b12366c0a086c5020e09e43fe8f870a12321a058c099001643dc0d9837b001643dc31580b104f208ec0e18513020d070e6058b351566195c60740b18f52239c30494a7128a48ac9dc8a6d020e060c1f880b1013506ce5cb8b0b1b32195c6c340998016026405ed5570b3e18d411d4099801a002c87b80990a2e06cc05e81c3076e2ccc95d8a928387003495f875c836700346118b43157e30d44ee83b711be233a05ec0990a2e002c87b800d038602f43d4800d001643dc0d98a93166e11f459d41b380161e1411d85c9001a185487b83b7036607141a08973157107161db85c7001a4d641918bed0eca25220d9c37b0a2502f600590f7001a070c3c281d507e200340a681b3017a2cba0d9c00d0389026600590f7001a070c8d5809903b206440d941d9801a01cc0c88b431876016460441918f520034381997d1b7e0ff46014099801a070c04c81b3114606441f88329150a3c620eac00d0f0a053403381c59b7e0edc9ac8c1c838731046108b41157a195c61941b398462d0c55f8cc318690646c2783bd01f663447904187801a301c620997b168105665858d611b0e36644fa87b3040203d438d8a750b3208aa099c6090db104a6b3795ab052d040e2ec860919463b8c6e540dd8f960ffc1fe89f718ea40f463c40d9ab620c52049c7a9001a024c31b8b2a81270ffccbe84e280d712245a04067801a2cf459883b301f5018e00686d080b3171c1db97d528ce253c2cc9470803b08dc48b400b80b208dc00e800b122d01663f9805907e6102cbb0879101b229f411d4059803a00345ef87f301b21d0c00e8059076e03641fa823b00c6019c47a88a30845019e00e800d12ce1fcc3c88417038e230cc2289910381018e3f980d9003a016411d83b7253a143447a4059826600766728bd30016036402c801d07e6018c11b81870251018e30887f300ce01ac2e4861312c254bc0c380630b0e2bac44e8d2e80cf1fcc308898d13162d2c54e806b0366018e2e485670412104404886230c2a482c2fd84ab0322071200ec01d046e002c624401d8fe60364311801d07e2026c37e80630e1e1b0c0748e0b01ba050c03a861306ce08ec10488b30c7e65041ed4063803a0fc404d86fd0fe6036402c86150206050c03a85c92416162c9f4809300c6019c88b87e1276a08ea0a1c76308f1040e00e87f3001603645348b4a803b1fcc06c80590c46007406e814100ea172430983dc81bb184406e401d87ea1fcc00580d900b21854081814100ea1724905858b1f0e024c00e801f00c6019c88b87d90fbe1e3c3c595631a3612a4377863f058613aa081c7f3131a262c4cf8b4a8017002c0068bdf0016040c1db81b100b201cc4378813127e210c90c8159001a050cbc68765179d050e005810300b201cc0ac814307e25a720a1c00b1286040a099c00d01b22cb2081c0d909c6002a080c60d0df606c400683ff2e520ec45e740d7845230ca04bc00d15720c8c099400b97a6088406c805900e607e40058b5d0b8e088c0d8823b02b6057404b899d295e05d49cc927d2c32123cb719373151a406a04bc05901b208843f9800b07e60fdc5ae85c7044606c411d81430c261724a978961241601cc15b81d9108244a4a7a83f9051e612c06b8065005645ec19f8dcc80171fcc0fc80d900b201cc311809707e21ee404d844102b6050c0ae863d0c72053c15a800b0b8e06c40ea80750ace04044ce870f06fa52bc6e3817504a20f64444939924fa0f6c3b8945f2e45040602c81b107e2026c0fc80730202339437e81de82033e1c2e3884303b20ebc080400b87e2026c1df81f9044218845cb86fd00160fc404d8b970dfa262c02c815d02860ad431c80730c4612cc0e181df02060e044638b910b861b14c0a41c38966026c5cb86fd0c2226240a7815d00e61e5403a87c10ac616e44a2894f129647f447688fd031215cc217956b0bde1284253898f11e22e4433b87ab0f5a070c47c86bf0f0e1e720e1c5232505025e3f981f901b2016403983f50882056c0a1815d0c7a18e415a8b5d0b8e06c40ea80752416025c4ce94af02ea22249cc927d2c32120c1ba877119ca1e4488b81c3199663dc89494f507f2670c30f409780b201cc5ae81f90362075403a858b00e607e40d881d500ea18e431e920b0ace188c3c880968883088406c823a87bb1e4475741df8c223cd20eac5bb2606060c0ea416d8a5647da099c00d14be300206cc133001a036402c807307e61fcc11a81df07ba2fdc6158bc9076608e455e83230a6e108c4588835026e03d40b6976087bb077c06c813304721fc20efc0d907e61fcc099800d00b2185411c83dd157a2fdc19183b303da) (q (ReplayFast.packedGroup 6 0x24c009845507fe0c8ccda4093801a035c14b40638126018c0098cf5001a308c61d97f51881018e049800d00da046c009809700c602c404c8c3908ce300a04cc00d0132308414b8c070a624aa2058c23500d9018e009806d0016025c049800d046a018c2dc860701620fc406797f50e1a2fb2067cc2130de2fda031c00d18723074031860d0b860fc43868bf2812700340498be0817300345e082291849024e006806d0026025c04980b91872300cb27977712ad02e6036800d023608d404c8c0710322f2204cc607001a1d8cb2d965f1775024e006806d012630e411a8063074a0fc41ff96a517e5024e009806d0016025c08d83230a6e08d40498e590a8e3bd4a494093801a0264049903d052d02c6006811b01d2026c4f680b08133003415b97c11785025e0068c2b19de04cc3b1965f046a2f02036c09700da2cd45cb801314962e3a036c11b0476025c04c806d182e01e65258da680db1e1404c806d012e004c00580f519ca5cb406791ab0c26145c05c80ff00f218342e386c529e24c944a78847119a073a07fc60d113a302a07ac0b30172033c8d585471126326460740b986ba2fea059c7851ac230540fd87b329e6212c915931f0f9e0fe40e38a650e360ada04cc099012f01b404b800d16862cccb2789572432004c59c88451681025e009806d076e1dbc0058187012e46ac28b886d2ef1025e0c3800d03222f82036c06d002618ac04b80b30dce25ec60b40b38026046c1f880e900da026c04b800b01321c0405840998026337204bc06d0c56025c4bd8c14812f01b408d801300160fc460a8d91013603a4061870f0e9a3db2036c00d0236004c04b806d309e250448d888b1671025e04b800d013102c6387973e813330cc5a08fc70911025e009806d06460034c278423115648ac04b891b27ce30b204bc52b001a2d0462080b1091101b600683230236004c00583f113da1c3c194903e802b0c8c40e9250802701b400580b900da005400686150016004c2e886410a2e555c11c90f701320d045838b0b0b861b143088597012e0dcc0dc936500e61e8a04bc457012d0266059806d002a003430a800b0026174432085172aae43dc07a809b07e202646cc8d5b1b0218442cb87af13c2170c3629365264a05d44a7859503e22334c30409983f217443118099001a174432085171b0e355c3088597247228144a240f5801a0d846cc817f1b0102e696183f28167002c00982350ba2555c87b835b0d8a01b43118f830d9a3c0204bc3f1081e026c05c90f880db0054315897b002a004c11c800d15b2005400590f70c2a004c11c82350ba2555c03686410a2e003404b809b07e203d42cb80b31b36635c0da40b3801a5cb430881f90166170c36284fb1ac64c949b28599272a251207ac1591b4d02ce6c484fb1b0d025e00680971b3636642cb8782812f003407a81c51cea369a036c00d158a0d6c63f8c8708fa1ea414b40158c2a002c00985d10c82145caab8235047243dc00a8ab3177a302c6078a13012e305c03680910f224b0c47d820117f501b600a8c15002a002c00986150ba2190428b8239156608d45de90f71816555c6078a13012e305c362862300da2fec10080998f223e0c2f888fa80db0fc4036809b124261fa04bc457321e3052036d37526be666200ac06d0c2a002c00985d10c82145caab8235047243dc1f992c3002a025c55e86b9157d025e0d083b310e622ac457922b012e5d4c40f8c22812f48ac46c8c21186654ac620406d802608e455580130c2a002c11c806d012e1744aab86410a2e08d4191879105e201cc5ec9411105e05b204bc06d0016004c2e895570c2a190411a823921ee188c51e82f11f065c14780406d8c2a002c00985d10c82145caab8235047243dc00a8099033a586493e842f0eae01b41f88a37012e2afc60488611869025e51b8785012e08a49c78ab5285e2562036c0150166310455f8c3518462fa437e832300da202a059c3ff117604fccda80d68133005404c80b315be30ec1148c2e816728dc0498c41157e302408187632d45026600a83f10132024c31d409998722b7c0318c3a81270ffccdb80d7157900561b883230165004e009800b01322e1c2d985a1046e15448d58615130e2cac59a8b3d16821d8c304965f168647fc1fa8b3301be0782009c00b0132004c1f98b870b4208dc2a891ab002a47fc00ec01d04f201d41d28bf3187627044e281fc803b05043048763003a06c49ee8bf91b7e2faa00ecbbd0dfe2f2a00ac2232586077a009c00b01322e1c2cf859d046e15448d5861521ee024c009800b013208dc2a891ab01fe005413c80752f920e9200ac099001603fc1fa80df0aa200545c385b3046e185400e8141177a07845fd401d802a1d8c04c800b01fe0fd406f90f70aa246ac5c385b30c2a003400e81e118022ff429186c51305007600e809881ff024c005809903862e1a049c015013208dc2a88092819f09e40a08bd28127002c8d580cf04f201d40498c3a819f1d8c0679a1d01fe1c4460b40ff812618ea067c141177a024c5e54015801602642a891ab170e088c2cf859d046e185487b81df03aa004e06784a701fe1c7c3919115138e04f4be684e72846192434b801500260fc4937820f1c7107560058099046e2e1c2a891ab0446077c2d090f70456075415b42c3982a5c6460341d5852e) (ReplayFast.packedGroup 6 0xda48ec967b24de3674a538945129e227c476964b28fe1c1c6c740b9944a1b0460640b38eae1b044d440b18e02031c308862f1202234c90c943129cd0266308800d0016031c38097db301e214442a85dd11aa254426587c1085e1d5c3b19a331b39024e005823e80f30a7c1fa806d80164ae2009c611002500762e58e94802b6244bd7401390ae24048f792190f11002e058800b0132005403a91ab0a2e184c009837d016607e4006899d003a64f42a5816102ae1b3466e8ce52ece01b477f83f1199627a466f401d8016026400a80750c2617248d580b30442004c049823a802b007411c80b90166026400a800b00f21d8c2dc80990c1602cc37d8a4b0f8225144a7885311da15cc305856303f25f6c10d809b096a0fc4a26837280f307e40068a5314ae2c2c28f94f30a6e0adc4278851119223a446a807903ae361a05cc01d013202cc00680131b221d8c11c8b0513c6026c1f88464803b0264305856f016607e400680150026002c05e801d0ec6687408f87c1128a253c42988ed2fb6086c04d82c707e22dfa00ec221001a2e5c0c198df003a0fe43508791305d02ce04c800d016601d405c8c48816702cc11c80130132003405982371696003414b8a01028502ce04c801301660dc40068c7d0c16227414b40c588321ca408b9408817b07e40068d9125822e3a05cc0151c6a06f204cc099016302c41f9409981ae08e405883f5002a002c19380992356172430983671c6a055c2a5837b082a5ccc1d199c310ea0c04c1099831111026605c8099002a004c0058791082a5ccc3f587150e5217a4c9e80bd0586033c06240dd8e525cca06bc0b9044208ec0588bd301ae02e400a801303b6231206bc7411829033ec1880bd2e32300cd0f8c00811b0eec0df8199011a07d2062ca2505b902f65a08b3d1676687c59b40b9817202cc5de40b9922e02ce05e80148163002c96180148133004c5eb408b8f5e07ec478401d801a0a5c00e8d8680d73bb478384c11c1d019e1fe882880c70314237401d83f2363200ac015123e007200ac0150c560074083801300c6019c11c800d0026002c03a91ab0c260df428b823702ae0584035806d07e20e745ae406d81361c3c3808dfd206901ae0068cdc80cf1ea44ce862b020e16e447380fb0ec6529c4b18183075e06d44a786bd11da15cc217823907f200345c7947f171a08dc2e7855301164f0424a40638f0a005400e800d0026002c6c880671b3e46ac2a9854b046e08e46c38219056e018c14b4067803a005411c800d0e222e5a00ac01d001a005456c40638362166a00ec00b002600540368099019e01ac00e91ab0b92184c28b854b0aa608e40318cf517f2308c0bc8e3a80c7004c31586e709c602c40808446803b1de4033801d2e2208e40314067847202e200ec239003a019a035c0b300d5033e55f8ab30d722af204cc06d002a08dc0098ab7157e2acc5578abd0c1a1c342e38235152501b604c806d002a004c00580cf2356184c06b854b0aa603746068a6d181e597460540dd8472191206bcab715522afc559823b0c1a68acb2f40cf813201b400a80cf04722aa455f8ab32f822b7a067c06d0c8a02e659a8c170e22304204cc015013202ce11c8abc813301b4035c06b182901b600a8013001602648d585c90c2608d41be8e35046e2adc5598a93076e1d7c7e983f100da690c5568f5f0e020a9c83e853b2011026611a8015046e05345594097830e3052036c0151001018e0d28b43030a3ec200ac01500c601b203cc6c50b86030c3078431164e4bfcbb284c7098a06240bd845908b61d9c3ad86f5310501b660b801300f2364a031c0150016004c03191ab00da1e143158107181a30545f587a90c1a1d948f1894524564ee404b8c0b0b86229204bc54714d901b6036800b00c646ac30985d10026024e0ce961911125bec2e881f080c7004c03680150132024c03180cf01e2035c44e801301e235846c395150a6208d464293a71b562572049c62b2d02041c6068c151822181ca6583c280c7004c08d801507e2026c04986c300da03a404b823500c607e44cd94f310aa254485b8ce4812f33bc11a80968133004c03680150172026406780d701e222746b080b303f6322c64240d79ab2364467793bf046a27ca067cc0d17f630546088607144a478c11a89452c3e2ef205cc0150c5625ec5e94099802a01b41f880930026046c1f8809b0d86002c07482351336025c031851f03f253cc42a8951216e366472c94930616280a031c09b0026002c642899700c5025e6c882d318f9024e009811b001603a404d8c0d182a031451280638e023dbc7b696db01d90056005806d001a018c11a80931796004c67a91ab0ba2005404c8093001a004c67a8c4117f20ecc48d4015801a31044e985170236151c61a886d0b1a00544568c0907f221cc1f383b317f1024e03680630ba2004c049809707e602660ce939903e1025e04982350236004c04b80990162183405c9753043a255a05cc00d177e2ee42e1870c8163003460c8bc117de170c9a34099846a174400983f1033a4e643694097846a00340098c2b052e025c1fb8bf70d0a0ecc18d86552239025e1df856f0016072c08d8013068a0fc41b3819d01d2026cb7e80c5005a3d54be88f3081271e1400582350c2646ac00985470172024c306809707e6037473c91d8812f))))) (q (q (q (ReplayFast.packedGroup 6 0x34041c00b19c5004e00e8013012e02940418013052e1d0405940b99156164c894922b0bb2175cb0e40b394b2295460a8605262a07e46b083f12ce6026c48a8901077606fc19a91ef266e086cbed840702ea03046c896e703ea089458540a5819e020e00e80130106025e6d3800d1881020e04b8083002616fc052800d180e66141198dd301de2af415b98b10fc623fa052cd61182a0fc4cc282331ba6026c0778b0b1cea0ada03ccd61330a374c0778078812f020c0058013012e2b4c6034097801600345698d608107004c0e98083182a16fcb27895d24c208ccc588abc8107004c00e81d3077e025a03ccd9f278a366200ac1171641004e0098079010600343d48603002a1bf404d83f117a1020e00e801300f2020c00987a90c06005495786fd0df6026c1f880f70f1a03cc6ac4083810600343d486030f0a0054a9e86fd1206029447e80c70e765a0a041c7a90c06002c00a953d0dfa1bec47f809b24560fc49db8d590e2a39b43f74079802603ec03c83bf00261ea4301801d1252020c2df9295255e1d4c05989f281071ea430185bf252a54f4957875307f223fc3ab922b27ce02e43b181bf0b2e01d42f586170462045c6c54079802601e459a85bf0ea62e3c98a8b4b038e1e144c5898d2d7203a43ab879502ea0e0430b92690b0a4a342d08445084101e600e80130016090c30185c12f2e240490c98c90de61be447f922b23de5ae43a987a9068a046c3ac93b70e2a1c6403c8c0d313229b203cc89f0b82180c30d807903f603a432683cb02ee092c0414013803a18ec00940c78b7e0edc07f4013803a040c08081cb0266305c009809b0b7e321c37e81f931c6031c4808d9324321f043b1811e820304cc3018c171732026c91186fd1202240c0a0801523de486452388c924ee368492487c10202364a099c3f11ac5040e00e8103182e16fc3a98d9326625ffc08fc5970c2e3682081cc17173216fc05d922326621d4c07489031b26232493b81018b16185c4248d8881ff241cbcb40fb8c064e4a07bc3f117f503a6c8d9796817f2e3c05f8b8c811716fc074875701161e32009cc171732358c1f8809b002603d61198b0c81e7185c2cb40f1801630141f88be681db16d4ae340e98c0647e2063c6fd018e14cc9f540bf90ae18bc54e852725122e4205dc5c1244624048f78753017603f205ec1d901ba0dea05dc1fb1b71029659783f11665022e0ce85cd346649a42178ea11ab101e6213856501150076005801d017a01e4042cda3001a30f203cc01d017a1d0400e80bd00f2026c14b83f1001630546b080bb082a0eecbe78791037e47a42f487a70bea17e4461832b066e0da48ec8d9f0ac607e43028a5314aa295c52c85bf0c42638c47f8901113e23c48f783cb014a1b6c99b821b05060a240c4817b016e21fc40181b7324603bc07980f7016a2c2c6cc80850e52506c28a40bb852e002c4bc401d803a035c05d401d81761d0430180bb001a002cbd78901243203c405f8c43003a03d4601401d833a17342b385fd06f610640dd800d0c4e26bc1dd81c10f2247a473898f106d2007205fc0f12f5e240490c86030176003491c97d50eae2f6c00580e8817702ec0058da300f2026c3b58d5f182603ec6ce876310d202ec00580790136304c3b58d5f03f6368c07682331612294452794f3017e363a07dc0bb0016368c0768233161217f46cb81bb00f2026c3b58d5f0f5e304c0fd861101f6363ca7980c310a220fc46a875711b503ee0ce85cd0016185c65a92690afe36143ab8375085e170c29284570f8607d44a78073119a11ea05dc07901361dac00585bf0176305452c8a551ac218140fd80f10bfa08cc15b8b0b0a5218bc48091ef29e6364405fc1bb08320eecbe78c9f032617e43da87b704fe09f4118867505e60bfc32f40bb81e217f41bd84190466180c2df807901361dac00597971202234c90c80bb06e6356c05f8d5d01eb6284a5340bf945a2fec00580bf0ee61fec43a40bf833a1734d199269085e4ea46ac40bb8b7e5e5c480921911a623fc46c889f083203c411985fd0376180c03c809b00161ebc91c94a7002a1d5c3ac87610de203fc4db8c11156626cc60785cd033a4764d19852924d217a42f5842f181a5c9411888e10dee12dc07780fb2a6e02fc05d84f901ea117422f820326d503fe301921924721d5c3d791ef083208cc0dd800b03f64cf4a5c8edf02ea02dc2e69a330d963a44b92823101f603d607a824d04a20b8207dc2fb0ff61fb207ac5fd06f606ec20c964b02e65084130844905c20a4ca9f40f180165f5a076c00b2fae02f2074d80923b102f605e80d72f5e240490c80e9001a002c3c881bf07765f3c20a83a70bd21e9c1b491d9048a2f6a074c0bd00f2035c4b58603001a2edc59583f12f5e0edc5dd890112161ebc90c88b5002a5f5437883a5253a0dc400597cf0bea17a44d089a30ff60764489844309f9035e006800b17b9033e005823c817b033c05e80790136024c19383f100161e440df83bb2f9e1054c2283ab074e17a43d3827d06d20cdc8ec86032f5e005495788ff0de21d8c3c68997113e2934100967b2c95033e0058979189102f6049807901360fc40058c831abe25e410080790136002c609861107e2357c3d78a51149e0c9c3c881bf07765f3c20a88c31f4e0eac1d385e90bf24dfc6c2827d04fe) (q (ReplayFast.packedGroup 6 0x47347dc41c38eca1f020dec617304106ee17782ed1cb506be7f690d71ff2404c33f8a28833f185cd034193821239fa0c8c5492c51062e0c8846114c22c4a089cab700f22c6a05fc5cd22b654c4b619a068153184c2e4800b0152004405f40a98c26002c311864f01522de2086d6ad3171040e9c28bd681ef01e408340f5a54e4f8a076d22d122903a6293853f157102fe3df8b78815302a474740bbb0665b12058c7712c99023629980e88037006c25f408b80260cea041c047008a056203cc07921aa02fc0068cca80f3020c0068a5b00f1020e0458083017614fc6e986050c6623fc04187cb0176003403c8a45330a03bc0d7408b8f9602ec00680b1046625ba041c0bf001a28b43e58079817e02ec314800d016201e46b18da704125ebc48091ef0106159c2e6808b1a724b9492480ff0f4e10240ba848519e9022e041800d00f202fc6b180b1023618ac3fa808a8107003403c8da7017e358c05d8da12c924e4469c8175037610241dd8335037a03da03cc0b10c561fd403c808303a602eccc28dd306f63a6c07782090b9a046c314800d2f5e4bac47f88d9011634c40468d2d196a03fc697408d8ace14648228d2f0942185ca9187bb0bf5022e05d8dd306f606ecb39839f0b220234009862b001a040c2ab909e810702c405f80bb001a3584b9692eb0116347a03cc0b10176003407a8dd306f601e40418d9f122a24048858cb9011a34da041c0790176374c1bd800d25d6062c0468d3280f302ec05f800d00f202ec6e9998501de046c00681030c0a03b431888ff11b204343d48082821b00346ca80fd26f2360a041c605010618c207ac0bf001a35843c6972d255d02c605d800d01ea02ec08985cd037600340869985081a374c11980ef06f62c1c585891525d63a6c2df88ff15d62364b39839f033e2c1428d851901622c0c04d976f2f69044e05d800d022603d20c5c7a90315044e05d800d04662c2c4268ade821b02fc37580ba81ff1814751408d811a064c0dd841301fe033ccf585ab011259c2081d8a9315d02fe30285bf001a02ec08981c3017e01d4086862f120248640fd81d502064b340068b0b34363642081c1d50b7e00340e1810315d634bc4958d3683ab18142df800d0176044c0e180bf00ea0434317890123de616465a410d8a7e073c65a8591032a043205fc103001a02fc65e41c5827200163fd8004822718ac366800d2ece0efc09c81c4821b25bc29381cf021a2c1c0899100821b145c29f8527039e29ec583802b021a4402081c0bb001a040c0ba819d00ea4ce467241cf8a7e0e62081c0bb039e174c0dd81cb0c0a00341dd8193011a040c48a88ff1202227c8f7921903aa5ffc91c81ff00ea1d5c1fc9a331d2210a4a1041d58776040c6f3808d032629643e8802a839f0034009862b2ece1b340e2c7fb214d0536129824d0299070e11980bb8c5602ec12141c18ace24720c5c083122903a67298844817f062c68c40bb8c5602ec05f80910d01031e082840d062902fe3158dbb03ee02fc911890123de181494080bb001a32f205fc105001a2e6405d8b710c0a18ac94b8dbb08262dfc2f581f70bee1ecca9e94ff11fe240c5c9922b042a4edc53785170e2a2e449d28515280a2a345c697670b3e1e9205dc1c304421814315800d017e170491188ff1202240c915921911fa02ec5158a2f1ac25f5c6b192950806229c9dc946d0e321c5c3b08759122102ee05f862b1b7617dc2f597d70fea0704009800d19ca488c48092190b82181431587af293203a49b280b701761f1400281750eae1bc4121858524ce0c9c0ae80490b9613ac0e240bf8c5600345cb8b7f2fae2e6400685bf0c0a18ac05f875311fe48ac0638242838b451c3a340bf8c5a02fa0e1c2090c5636ea0e0c00d19ca18ac0e0832900261fec0ad80048383026c4c39223120247bc90c80130c0a18ac00681c71b7635d40fb87fb2fae086c817972d1a0506f619c8e66837304741ca41b788e62a8a0dac00b0b5d06861a888088333002cb454191823611c20c4c01312f5061e0178a70830b002c3fd417f80263eba09dc13b05d505ee009923a82f3004ccc74177802651d20b9c013235105b6009838c82b3004c1c7414d80260e1a0a1c013070904fe00983f68273004c1f9413380261f5a098c01329d9047e00999928207004cb544101802644ba07fc3bb1ce503ee00992ee81ef004c1c440f3801667ba078c00b2d19033e08b837b283d02362e9808c818f2e3c53784131722151410a40bfaa7202fa05cc3ff017102ce4e5800d14a102665e5800d190d02161ff9294810704e4480401d9c36387c70b40138016004c042801d0016004c0418da5001a30fa041c083002603c405980cf018e0264079831f33c90266059800b001a07e409889450f0a024c91593d901324f9c38a8d8f3132365a067c013010603c4059800b03962f74200800d019e15bc45f40f38016304a078c00b010608f2059c00b014b320c0068bc681070294009800b0106031c14f83f5330a374c11980ef01e2003455d80b31861020e0528013001608cc041800d25762aea078cc13125e2c22067cc13277e3672063c00b01e2003404d83f11abd02ce19093e6814b004c00580a501662b4c60240b38016004c0528c13167e1ea41fe85c7336e0edcb279317186e255c60f92190b16211461440a58026) (ReplayFast.packedGroup 6 0x2c25381c107a20f54105820901ea07f48c284e70a8a08fa0d5c01703561aa436e8013004e1a344ca8674849701b409c4245b15a63a458441ab8356198c8c441ff9f8640841a3901483771fdc0dd8fd320123d7c83780a1050a4694a6941bb8fee08fc08d81ff068e414c82d81bb2001089651c813883ff1fdc0ff8fdf03763faa10ec00d01fa52a4624420f80162ed45e98be117be48745ee41fd8fee345a0d5c13f05ae04e4009800b2ec21fdc0d583cd2a4a345a0eeceb91cbe0d1c75341ab802e04fc0098027001606ac68d86af03b607740e3823c8357005c09c976100161fdc346813f05ae004c01386610e121ef437081ab0c321df468b83d503ee3adc75c915283ef06dc2fd8f0d06aa39720dbce5f06aa3c3a0d5c0170d1a1c2437081390026009c33087bd00165d843fb813f05ae0b1416882db0356345c19f81b7047e08f40cd81d6836f004c09c800b0fee345c19f8e1507aa159c2b7813f053e18a407b92e70bf615e40fb814b036e07f4837907705523c820dbc7f703fe3fb479f8fe11fca3c540508687036d07f61aa90c31ede3cb486890130d1602840db41f7802e004c013800b1d36090a0f0cfc320420d5482041bb883621f20d5c0132dc50646009800b1a9504de72e8fc31fce17ec39f84cf1fc90436165913281cb2c7c07285270a562c6a072cb1f163214fc6e140299fe240c4496903a804f00a40138a1701ca262c1da89b500f252d44eb40e5805229540148a17004e07f49758a5a8167180c2df870c8053078409b80270c0602cc00689af021a25fc2e083b10c62639c47f890b12ca44a445a8423083a0c6c1fc8e87005203bc08280e5134207dcbc2410d801a0944129810d134222cc11999851ba6274407789bf01d2398a086c00d0c564ae405c89d081cb0944129880c816700344e680e50166039401381e10322003408689d0832300341fe80b313a10396013824d04a6039409b89f1041e0ebc1df821d02723f1209bc00d139904562c498b081cb00344d040b38f22093c1298417038e0eb2054ca1f1421009e05482df004e002c0f0824d04a65c747bf40a983c2094c12682df00165c74c80406384a2093426694e1013500a6128824f0cda04241874025802e0944a4f401f9a6a00345fa4017822a0dec33586650cba1c2400b801f0d8e00945208a59148614bc36286fb218a00a48694025801a19743328017003e1b1c08a866b0e120dec4e789bd0df626ec01291250053152c3fd401f803e06441bd40258cca1974363956d21a5005e32e81150cd61c2400f80170cde00940149a4901ca098405987fb015200344e789bd135a377c03186fb21b226c404d94fd0eed02a600f802934921fec1308017004a0454072865d0cd61c2452c8a4327c226e2014c65d022a19ac384801f08520094121800b0b925864b18896121ba0e0c014824b0151045600f861734ce0dec312842d0ad210ac08a85c90efe4454aab89c70fe608ec3ed8796822b007cd33861706f610a4216811509ce15141214115826e02cc00f9a6704f2171c1bd842b09be045415a871501de06ac4e7979711fe48ac9dc872913a506ae00680790d22276209bc01f0c2e699c1bd84291bba090a014c01f0852002cd2f8244803f007c09b865d0cd61c241618286803f04dc8f3801f03765c5200fc1ab026e479c006865d06f652444dd813723ce08940d5800d002e00a4012801f05ba5d8c4e1422587d206ae52c81ab044a290c143c137246e0dec00b80290ce610ac88a80cf0fe62754aab4225826e0b0c52181ab896606ac0ddc65d026e0decb1b949083572934bfa8a40826f04dc52c8a4d0ec606ac521866f0cba1dd433587090ff649d209bc7fb0cba06ac3358709044a19bc3ba837b085a04dc0dd904121b20c8c39d86fb21ae25d49d297148377003416e4137850e04dc0dd42878ff619740d5866b0e12089433787752c660b1a0ddc32712d104de0dd831b0ff619740d5866b0e12089405982e30cde1dd429f94b71216241445a8839124e0a4c14f89ff0df64e146ef874920221c5436b8e5b050e0bcc077887f1fee0a3409b42938a7e026cb19987f2d361e6486c4225801a273a0d5c4b3016619bc32e87750ff608944dc8a4d05c206ac50c80132165089632e82d30de21fec05982e30cde1dd41bd8017005219cc00682dd05260dec13082250a7e5914868854113750b8e2ff860315050b4e25982d305ba0b86059800d01fa1d8c52c42dd802e00a4012801f139e1d8c4e142d38ff602cc337865d0eea0b4c16e82e12082089403c823e85c31fec337865d0eea0dec332865d31861b1c3ea90d685bb0dec21485452f550b4e337865d0eea04fc85942c7a1b258d400990ac85870dec337867308561974613877e852715140c982b484f32634006898084c3259c0068970849706ec11142458136088c0dd8f388457388c171809a844b26e4191896684470b94aa9809a843b180cce4417b880e05ea05cc0b907fe439a10cc40712aa489a10ac73b20f5083e3018d0e818b650431f80c484075d4cb8389590eae49dcd1c927c83ff1fdc7de41fd8f2206fc129824d2cde61141dd840b2e3a078409c850083f7363c0068c2883e3003461241e1942e00344d541df93f200344d341db8f26198c1d583a9079a5c020ecc9171891075e0c9831483ab0aac7ff41d39e72))) (q (ReplayFast.packedGroup 6 0x304c25380b90a1e029206cc01501ca14cc29b852f0016062406b8c13183e02e49d2838d01490056072801501b20646299852703e20c0a06cc00b03f6062428e8c30811f02e460940158a2e0b3c168801f0026005418680d902c6023c005819e81b30f0c2068138802b039436e800b04260b4406c83a1041e00341c786dd0e560f0c005820f001a1fdc16782d1003e004ca20857d002a06447b79041025a2aea00ac53f0a4e00540598b228787002c10780b901fe14fc2938aca8743084c07286dd05a2036439586b30d521ac428b8013020a0e841e185d30b4629e21e1c013003e023c24e40e5830a03921d3c00b18a602e4671420f841e365c2958b08841f14fc2938b0681ff083c29580fe874b007ca5480fc833f067c006838e873f045428e820e860714cc2938d8a81cb1ca436e8517003e004c00583a5056a0e7c18180e5011f023c1de80f4874b004c01380bc8743002c0cf80b900160e84107852319190e8629c852719110e7e15a85590605083e0058c9b0172365a08ac00b192602e46c740ff80162b3405c8b0881db16fc08a40d780162aea05cc0d701da092c006801f01723102076c13900161fec961801f0eca0884006820e811b0654015401f811a002c009801e811b004c1d283a100260e9469b824b1a721ea495796810eae5ebc48091ef011a2bac09c8221073e173451c8beb266e03fc0ba95231a5d023609c83a50026002c3fd808d258634e2046c013074a34dcbd788ff24560e9c07693e7011a1c5469898991a5d0e9e00983a517d50e861d0807917d50e96009849e8743004c62f800d17710e7e2df80130f961e141d0839f2f2e4a5447f890312160ffc91588fd116a2d1c30e93d92d061cd421143a1802625ac62f439f98d6355493d8b7a873b00cc12b439986ee06a21c3c699070d0e569738138871f0e3c6188523183d0e3e29c852718350e362fb83c887133d5479883511edd0a7e871876d2e89038e14f80e2853b0a7c14e4387853e45f21c2c29f2aa1074e14f81d2813736f404d428d851a026a05dc0bb01350e0614f93fa86fb0a7c9484023853e008a00cc29f00310dee14f960a86eb0a7c3854373853e61421b4c29f27990d9e14f89ec86c30a7c3d84255853e0952112c22501350d766ea809a81d70a7c075435b853e553a19fc29f29410cee14f885e80430a7c0104339853e49920e8c29f03a10cde14f999e865b0a7c518432b853e28d2194c29f33e90c9e14f9a4286430a7c92c4315853e46fa185c29f2bf103ee14f80fa85e30a7c90042eb853e4702173d8cd01350b96a5f809a85c7615404d42e1889e026a137c29f04dd07860f0809a85bf0a7caf642dd853e57ea16dc29f2ca10b6614f954285af0a7ca6f42d58e0a026a169c2d901350b36166809a85a30b4404d42c98592026a167c2db01350b2e16a809a857f0afc04d42c78596026a162c2cf01350af615e809a85730ae404d42918522026a133c29f04cd0b0e173809a856b1c1c04d426384c6026a09fc29f027d035606a809a81b7036c04d42a98bb62de404d40df81be026a150c40701e5038e00c80e303ba02ac1f54293800e3a341508e4c82fb45740be428fa1323f541579026843357cc12e4017802e0862146c01732dd0a1e00b98d88177005c05d4129802e04a2142c0170a1109e600b8e9a84c3005ccf54225802e346a10ec0170875082e00b8b248413005c5d141ff802e50e20fec017106507de00b993a83d3005cbcd41e1802e59ea0eec01722f5076e00b92da832f005c0cb41d7802e4a9a0e0c01724dd06de00b87bc835f005c33a402b802e00aa073cfd701ce40a20d5c28f0135069663e800d1781067ec398d850a46365a07ac19f01ea04fc16b8013030a19e20cfc0f5027e0b5c0c28e1281eb004c07a81a503d203d40d5813f05ae0b14005819f0f221fdc09c83bf027e0a7c00987791a2e0e840d796810ed211a20cfc0f5027e0b5c09c800b033e1fec0db41bb8016003410e8ce2836f004c9f18779079a345a0cfc13f05ae06ac07a819f00260694168813900161fdc3bc8d1707aa0f5c0db81bf03b61ad435b907f0bca17bc0fb41b7801604fc16b87f701ea004c0d587791a2e04e41eb83d5079a067c1df8a39002e0b5c16880130ef2078470c81a5058a0b6c14f80270016346c0df8619036e07dc2f786e10b6212c428385050629067e009800b0c4e1fdc3bc8136821f3acc3fb40f5802e06ac09c83bf027e0b5c16282d105b60a7c0098027030a03d433096e31a2e07841e683d5067e4b0c0cf86dd2b061cac34b81b7151a066cd03810f0bce56fc18741b7a0f63f4c8048f5f100e0284196419fa0fe345c0f0817500262a340cd8139067e0f34005819f1146107c5e98cdd220e2b620cfc013004e075a09bc1b71d7103d600b8185035604fc16b82d10272004c013861701ea346ca928d17079a0f541eb81370d6a06ec0cf84d303ee41fa0ddca8d20fd04de00981db09de06fca9040f5802e04fc38381850272004c0139439027e0b6c16b81850e0e1c1409c87bb01ea198c30b81ab05a21cac0dd82250ea215ec0ee84e70bee41fcc888137068e416a0ddc663027e1c1416d82d7030a1c1c09c87bb01ea1cac30b82c505a2133c26b8a3902721eec2b3875103ba17ec10481ff02720efc09f829f00160f440dd40f5802e185c09c8013004e) (q (ReplayFast.packedGroup 6 0xaa007c56b0ace535403f80472dde054c007807f008e09342b6822b02be0224148802a82bf003c74685a50b3a01fcc8b849502ba159c16a83bd151a3ad203fc59d0b4a126c349856b0ace1dec03f85a902be443c1238567034e07320afc59d0b4a126c16899310b3a169424d8247092e003c746879b077a057c11c863f11460bda123c59d0b4a126c007800b05e200540afc1eb0ff63c2c1238e92823337e470683511bfd02ee71e8f0506a23a7a008ceeb1c6e0d4474c400f8ace15b4c3182d1049a17cc2f8856b0ada16942d385a90b3a02ec24d84970d260bc4164848d059a09b4007801102c2057c0c582cb047e151c31f811906060fac1a1830f05ea0eb2187d6130d5e0c62181c79b07220bdc181849e85ef159cb408f0c859717cc2f785a9046a156c08b949d2d5d057e0b085f30be208ec1ae93510ad615b41a185a70b520bcc17b83ac817716942ce8047322e12540af80bb2dc217cc2d4934f047502ee02385f305b612342f78153049a15b4044802b016a0bcc08f85f10ad6169c2d482f701765a520a9c5a50b3a054c91282c705b6126a0a9c04d0b4a1674c9285a50b3a645c24a815305a267c4165971b1d1a3b342b382d591465a02168c2d505a20e1416882d50bde179416c84ec85a30b54168854f0bde179418784ed00260444171836486233b141e28e8c861f0b4426f801305aa153c088850304bd0b8e70082a31d190b562f785e505aa13b400a82d10a9a0b8a181ce331d9a0d4474b42d585a215342a782d485c71fec76942d5847e0b2c1638e8d114607c420f42d18bde16942f2859d09ca139c24b849505ba0b4a167cb93001a2cf2161c793317a1aea074c2c301d214ac61842c381d22aea125c5a90b4a15b412542b789025acc0238222856b1a64028830885670c0432942a7b03a0b8a152c31b063e037c0b14253854e1322127c0412f7901a61278068835f371c198414d84a61d440d740fb829a03ea14fcf39058506de0db84af035d097e0038e8d054a3b12120c241001a2a12125c07100550916056833e848320dc5ae42259c9a3b141578e8c8037444c00d895e8427275432041fb866a05b20fac1e724fa0d8c32341f39e4a3c5c1578f1283e301e45e94069814e01a401541dd83ba0fb20e7ce9f069238f20cfda011bf5064e6f08de30bf506467a482a51ed9062e2ce825e8227044c3e087390e7a1b92089c94b12a223f445a879f0e7e108a063c00b018d03f600581390ff64b0c00f92eb19cd03d6b8482b303e903960ad814f0661036600a8013004e07840158331029202d206bc05d29c5031e0f28242817b1f7400f40a98ae20ee202bc0132dd1005606b8013077a035c0f38185018e0b5415a82130e260b440098027003e03f407280a9229e384c00a8663072602f41c88404802b031c07e84db09ae004c15a82d1059e1c4c109801501ca02a48a7801f1c26009c005822507221ad435487270d660c3c02b81050aba0ef42e981ed0935015e2c2800b00ae036400581ed0936052c2ae40578026009c00580ff03e6174c02b80f50aba5bc40c940ff80260ef2054c4db09ae004c00f87dd01fe02a2072c0c701fa136c26b8713003e03943ee80a9002603fe3bc857f0b9a0ef2072c2130e260b4400f80ff0ea2039207fc0c7056a084c38982d10026007c3bb80e581ca384a07ec0c7056a00543898013003e3f947d48359069a43448a7905681cb0e4c1c88310818f0394389801f0026002c06387fb2dc602a207ac01f074e03d405c8ce519c2520466540f598aa3144a408c4681b3052c12040c781b2002c11e801f03ce03d2054c0a91f96031c82e40e58272036410982d1003e002c1e683d70cc203d411f8393061e0c44be781092b4103661ca80d9002a084c389801f0016041408b822f045a156c06b8139048637340f387f31fca3ea41a6905681b3104c168821301ae0e4c188830f022e1b74330824b0e55035e07a801e818f0d647c840158016039407e81fb01ae03f406c80b9018e005428b800b0a7a14ac08980ff30f23232089c00d0016395461840d781fa036400680c701ad03f607e80d9001a031c07440fd818e005428b800b01fa43f408b9897031503f607280d90172031c00a81f130f214fc56440e581b202e406380150a2e039407e8535022643f41b8411381fa146c29a80d9001a031c55c40fd81b20034063853701ad039606c800d018e002c07280fd0a62307a07ec0c701b2002c072800d1575039629a852d068103660058015018e039406c824481cb14cc29b8b0881b303641079879039d03666c79879041d031e00a8013004e002c06c80fd018e363c15a82d5182604e40728106818f036400a821305a202e406340fd81b2005400584b301fa003405c851d0a5e044c0828c312e46307a089c51700160e7cb638c8c818f002c09c80c7014903f606c800b01fa14bc6c240fd81b2005428b800b0a3a5b1c6cb40d98a660362072c1d72ebd036609c801505a20364c4c82e3020a002c0cf8527056e1bc40098027003e08f414f93a301fa30ba06cc139002a0b440c8810905c5005607280d9002a145c16782d1003e002c09c80f50a7e14e4089810902c607b47e3823c8227002c1a0811306e202e45598b05074a0ad4253883c822752b408941f18a7e14e456340e581b2039400a85170026041c005813903f6) (ReplayFast.packedGroup 6 0x62a003c00f244a558400380090ace00148a28ebd1be2137476184751739003e00780070ace00148a285ef0bca13b46778011002e18fc2b385ef0bca13b40358cee802f003c00385670bde1794002914509da33bc2d280110aaa157c0a48515280200142b3914500d500461998e031c1612e4702400f859a0ad40078af3001213740048af30316001c2b382ce801f002400f88b70266061475b8e4306ae3c32003c00f000e004c038400f801e001c2b38005228a069c34c8520801f001c15a82cc800f159c2b6800f0022003c2b38005228a001c00b836d034d005e00783c7000e00242b38005228a09342f985a9034e1a7400b400780aa003c2b38005228a15ac2b68013059204040bc80070556380c6fc99fd0ae2383202ac00f0ace00148a280550ac2691c76240558ace15b4008c05106d606a2007c009001e3ac474f8011003e0b240e7834b05ae3c12008cec5001f17bc2f28567000a451400884ed00aa0ba4003807f016a380475e97090982003c3b18ecc816b0ba4003807f0bde17942b38005228a13b400480bb016a380205dc2e9000a056c15b40b58ace00148a2818b016a3af426e97be816b159c0029145001a062c75e84dd01a501fe00f82c90652691c155811880ab00241974011858e48940048011026200fe16b838a802304042b38005228a5b640d3400980120404163804d0dda0c547628009058e0134184865902020e141af8011053a001c19696d9244a159c0029145034e3b3474b8e331d8638740b58ebd034200fc0e584331be100fe212803f0cfa682c45c40118be617c4afb40098ace00148a285f30bde15ac2d485e500aa01c42768009003e0b24d23811f06e60bc403f80b501760aac003967f079e0bb40088231098233bc0d28115017252a460640bb803e17cc2f885ef0bca380c08c81931c0e0e4c0cf40b58ace00148a28ee91bea158477d847519d501fe1b9801f0ad615b41a18269017604641558006801301542b3856d00fe618c004407f8ad6159ca6a400980aa0024038c2d9059901562b38005228a004c1bb837900aa00340d38ce080ab159c0029145034e2f6a004c5e50ace00148a285ef09da05a2002c0c30012015400985672832001422984d91d1a3b14009873d1d7d001602a8005039901568ad8008800b002402a80050ace15b41cc40058012015403895cd0012456c0618567016a0012038c009000a159ca0c824d09ae030c8ad80130b4a167424e866700fd001608680090ace03ecabf99ff000a0afca0c824d0ada0a3406f80550d3e17cc2d4823f021e15b42d285a9019e01c2086c0090ace03ecabf99ff000a0afca0c824d0ada0a3406f84d90186456c00980550d3e17cc2f8856b0b4a16a4086818b046a0dac1f68ec51d1a09f4038818d0e7a228c613830d02563b62086c5f30ada16a411d810d021f01a4357844b046104362d285a70b5201c411783aa81f700240028567283213648ad801317590016004915b0026159ca0c85ef0bca13ac245854d0009030e00499ff00aa159ca0c869f049a17cc2b68947021a030c2468211091603ec17a82f32c2662cc14040fb8be603ec17d98b3049503ee2d285a7021d030e2b394190bde17944a382c709d502d622981cc80cb159c003825f08a60b8a007cd91001a30aa004c00f00120e0c009856701f602d41688065001a1bec5eb40b58e823392032c00f00120dac1bb85a70b5238441d4806505fa001a032c00f00ca004c746800f00120dac00982830b4e16a41bb83a901860144235824d0b4a167476282d3016a126c24a814703ca0aea05ac2830b4e16a41d48e110be617bc2b68667060e02d40948ebd1c0237c47648e1d00760284ad795ff01c103eeb0a8ecc80ff3a3476487371d7d019600780c304c600241b58377049a12341668065028a0cba032c07f0b4a167424d8009018617cc24682c700a209342f7856d00ca00ac17980b48187003c004837707060dac06180130715030e34980fa80ff003c004837706d60cba004c00f00fe0de42d480c3221e16742d284970012004c7468161048618fc76940c38012003c00980c315e63a32061c07f0d3a0c2c004800f00fe1a74009846b1d7a3a3476282c734823804003887901421142004c00f002611ac12680090186001c0a996030dda057c2488e331d7a38747628ebf007e1a0c9a184b928ca21fa0afc6ed08d9054e007831b0399030e007831b02a60732004c00f00fe16742d2849b00121a740098e0106f6004c0048e0106360b4cb2a831081134d0c091805b1b62220a03fc08900fe0b442d2859d244a0b1c24d815133e10226007808900263a32044c07f001e004c0d3808902ae09342b685a50b3a125c24a82dd018502262b38adf0ace02220a9c2d12add043e35d96128187021c0f040898646338203fc00f039a01fc2b3800f002616742d28153092e126c18d82d119de145c34986bd049a15ac2d3815f048e058456f80c3187202241e08f07180618fc087415f82be091e16f82cc82bf057c7054153801e054c57981cd802609220b4cec502bf159c04481a719dd054e00782d10026159c03f8cef1d8a02262268e0080ff003c00981a6801f01fc16d824d02a601fc02385a50b3a645c24a800f057a051c00585f30bde15b42d48243011200ac05a816904c208fa0a3c5f30bde15b40438147016a)))) (q (q (ReplayFast.packedGroup 6 0x41f4804906f1f361b5408a40c9802601bc0548003030a007c0638e12816306140018091016e007408880a981520054001809101c902a600180b70122061408c801c811f00541984003816e0614009811f008e645c01f80152d86456c09880a1019a02a408d80b10daa023c08580028163046c05090d3217e279c0ae90ce811f061400f9041206602c43b6808e8153004c8ad80472d8602dc08f9917030a002c063810d00de032454681ef026603d42c1873b098241040548f8a8267061400f90d706ae3eaa086c0b7023e011c01f80c700265b0c00a8185003e43647d6835700de0322001c015030a000c4118827117a203c099810c819b033405b811f030a004c005821f00f20322066c131008e004c136867722b602dc08f803f002a645c0c2811b019a042e0ae8f66819b00340508015030a007c005810b021a00ec0668823117a10dc2b78055037504ce0c2801f0daa1cec8ac90d68217005405b8091030a042c1df81388263011c00980b7023e00fc00a99170122061480790110e763ffa01fc01304de00fa07ac185003e430c1ab8fa4819302440c28013204240241518015066241f4c8b8214807f02440c2803f207e07547a840bd802606146b94091827e02f2047c03b121a44e40644079875e01e400681392586062407b80fd011d01e6006906b151a06fc65e8079012242cc1ab8fa30ca212f2048c0f52e12173489186e880f300348358cbd1fba0d4c03c81070122490a03cc00d00f2525c624412b8a86129c30a915b265e534427341298dc6470a08cc13f303904560508d4f0515043e7b6873b1ed5043685f873b2179042e81f8f5120663ffc01d80a132ca13043fc40fba05a0ac47b140eb869e4132074d02b21421cd485440e7ab4601f2071c36b30c9036637182ea81af1ce439f902a819f033c85540d386b23f62067cfdb055e40b205ec1ab0271023e62a80b919c90236005808f014901be0f683bc80d3079c8cf4005800a091202bc5512355014e00f800b07660152028c0bd002a061400f80130272033c02b8d1702e20f4c02887e703520cc40228053303a00540c2801f1a2e0f4c19883cd077e004c005823f01ee679c179806900de3ef41aa901280df01bc78a8fe901ae3eca037c35521b2254c7b74069a1023f4c8048f5f2cea1a2412940518272061400f80571a2e0f4c05e8171002a28e403485ab00de014400a8013004e002c70a823d303a0cc40f0813d2ce101be0098027001608fc9738279048501a60c2801f1a2e0f341e980bd02e20054005806f047e4b9c0e382430756066c1798069066101be51c8185003e345c1e683d507a602f40b88137002a01442b38013004e002c11e81bf0b9a066cb8786ab0b6201bc04680d90bce0c5c0db405184664b9c0a48050811b066c04640cf827206140098027003e02440678d170d1e07fa067c3cd26cd02f60c2801f1c26033c0c280bc819f1d440b940c387660ed459a40b180761a0c2608918815f002c609808b81fa3052028c0132e020f4c8cf81ae807f37f401f81911eca0c84045403f85620a8c8569011003e0c8486c80af00a2495401f40af856242b400982668117007c0098267065249541c4408382162b62025c0e9001a083a016c0af014e06ba015cce3001a2f72014c24d04a2194a007c40f002660cc392975f0e42003c75d814d07ca0c040148379262500a68ff840f002660cc0078eb3257218fcbaf87250e423aec0a683e505de5bb418092c90ad629243ab930d06ea02c43dc808b053e00a411c814f303e07cc0a183af00565b4ca139677041500ae009802902360a7c14787b90c4e1394075802d009600ac041831f181a14746074083801a01d40419309035a05fa041cb910a3a2e3a015c013068a4094239802a80971d34006836680573f047f8868b00ba0862014c29f03a6085ccf8400faebe47fc986840f002660cc3dc8627257218f406180fb005267cc1c3843503a21a5c259800f01c6012c0fd400f866e022c00999b1055a0c0400791e103fa559404181ed019d00a6baf80c3261a03ec8ff92b90c7e18f431c840f002660ccb7687b90e4a00a4132869f0d3a038c274802a80530cdc00981d301a60a3c14f9513009e012c18099f1008612cc0f9810d0052004c8c1966a8053039c39c8028821b2b7c03a852b185d03ee06181112619034e1f585f73066088ccf88d6501c5030e8ff92b90c7e5d7c986840f0f72022c11c80d30d3a1a543b9868f0d3603ec009828f053e030c073814f03e6126423b97692ae61ce439f8bd503063e22069d75f01a603ee177817a81a74ae411c91ff0c7e18e4207975f261a1ee4045802b1f0e030c067869f070e13942fb8176819f0564cbf816c8187004c0d1804b008a099473499b08057103c00998330f72022ccf98177066a083491f802b04ca05b4025829e8177184cc248567004e188c2a68cb5087215f40ca81e5093207dc34784ab0e9e16f205ac5f50a2101fe3258aaa80e30bb4111406b847e01560f88ce2807f41641a88fac800f001c586800d157d005e850892d212500461778222801f409478b9029125a3fba004c0610055001e0048b0b000e03f4004c007003e00340598abc800f002c3e5818915750016002800f000e05448278294800f003c026800902aa001c0058013031e090a003c00f058e48940048007007e) (q (ReplayFast.packedGroup 6 0xc01a902b00260cda028c51700260664121404d8006223c12d90a1044e424a01fc003006a40ac01f80418e6e426201fc0030052010c01a865301563dd47ec8013007e3fcc02f959f10e22194020825b130a424a020c003006a004c0e9403f800600a401a871502de03a201ac00300523dd47ec8013006a3c94021803f0572402c8d9887f10ce201402690992b5a3fcc0b796b32142122c33f90930082437a026c003006a3c94014803f0572402c7ba91b30e66428443f880510ce010c7ec80131d8a3b1c02686af2d66121c249848f0736424c8c19639049d01360018f752b5a3fca01fc003006a3c940478028806b000c0148f751fb2004c08880030572402c05191b310fe220c433882d111e428412d9093044e426427a84d48053000c7ba8f61053e088c01480351e4a000c02d811d013e004c1748ff32b5a21dc40d882d27da474407c4035ae0a000c111829f05d2000c7ec90a11ec200e414f80131fe656b44388865022245fa017d6171f3d006e00d8adc8053000c7ba90991ec2048404f80032132000c7ba8f4705d23fca009c00300263dd4017803f044600a41748ff305de42a47b0809f02363d1c01a403f800600a401a8003007e3c940018517005e3d8401480131eea6074cff909309d212ec2398cdd001a06e201fc15b005100d60b09098805f0554014c003005242a4815802f053e1cdc0ab9098805f000c0098029005e3fcc189800300263dd402f902b005242a4ad68877103620b439b80e9213200fc0ae8034807f682415f403580063c940098f7502363d8404f93ed033203e4018c1cb12f100be0018029236e03a2014c00300523fcc01791b70006428481580291fe60c04026822a805f000c01482b31fe500a600180131eea017cad18003007e00a40ab829f1ec20574792802f2056004c7ba80e108d62a22014c003007e00a40f5829e8053000c84c803f00263dd481582710052046c0a78f2500a2037c06d80d500a601947ec82bf0d26402c4878815110e02040708325006a00c48498f9f05c2457cb8590670762127c0cb81c92cc9019602f803300fa205440b915d10ca27ea029c00301950146001909900a2014a031c003068a034c0348f9e80a7000c0a78f251fb200cc01f86a900263dd402f811b01ce000c2358473224e424a028da09007f000c85080511e4a40ac0ae803e80a3000c81580131eea4d5c43b882d1036017c08d807300a23d840b1829f013e643471693ed01f211ac84981cb0442451c2a8823c80a3000c026c157007f1cfc84c40138296004a011d099003f1cdc81540138006052409e822b213240ac1828012803b1d8c304974e802b000c85640138e6e42a2005c1570c8100160018111000a002c006801f053e004c12a96810ef203ec855401380060444002801f053e004c00a829b00c600740eb800e803b000c006869f0d3a0cdc8168f4d0182007200fc003001600340098005022200548b599f301b204a42e881bd2c2a38c200eca151615005600180630f7208accd8869906ea07a2002c1110006189c3dc800b002617441b099f10c2a01d40028015015609ac1b4804f003a0894b1081a6803b000c31387b90026002c00a80ab04d6013c1b485d106c267c430a8075000a007400f80cf18861de200fc003066e34aa00ec00301560da41be86270f72002c00985d106c267c430a8075000a008c00683752342588437183e106720874280816d2e7a5a048524015800617441b099f10c2a01d4002865305260d6c270962100060cdcb3540058006008c00c80050a060cfc02681dd015a038c42d8065034d002e005823e8027000c87a823a8017000c87a40078582000e0058007046603fc009801d003e0144061800b000e06141108091201204fc00a907d00063c8401f81051ee5014600382330015004e005800704660074009801f01860ef409f80070236000c04881851e42402481082c505923d7c0288fd30142081c83d403f8146022200ec00b030a004c6b980f68017002c00f801d177a02340c28139052e02cc9618098803b002c05c80ae801704e4005801300da041a005c00d01fa0a5c00f89151202442c65c890311fa003407e85bf003a0614009800b12f250f40ba81391b3e173403680970f0a456c03c92a4803b04fc003803f303a007201fc13f000e02dc06f803f003e002c05281a50b7e54e448092192d260a5a01fc99d001a007c00581f9043647bc42a890112a224546d1837f0385001e009800b047e00fc07b824304421f1c009800b047e00fc07b801f01160ecc0058013047e00fc07b808b01da001a01fc00b017a08fa001c00300a6061401f806f01263f4c7cd803d027204fc00a806f030a41f401f8fd3012240241df8051121241ec9b7887e812704fc00a803f030a007c0498fe906a63eb2049c185007e01bc001813f058a024c7e180510e763f9a049c185000604fc162801f06a63e2c01f806f00a21cec7d5403f8202000e00181850026024c08f8047322e3d4401f8015021d024e001806f030a3d7c00f80131e7e0d4c1a38f311eaa05c470a40098086029c004408f82a20442037c01300dd007604881850039014e0a780c6803b007404740038006002c054821e800702a40018185003e014c06387dc80a702c405480c90ea2031c049801302721ddc1df869b00a600540488185003e) (ReplayFast.packedGroup 6 0x84a01ccbd311462aac5f08bdf0a6e662c5ec8019022e07641ff97ed05422f4200ccbe117be00e4880801900862f5a01ccbd315562f845ef8bd50a7a00e45eb804500ce0042022cbd325ce101c0ec83ff01e5010e5ef8821124500e630a91150b3e150c3f9864080332f4c4518aab21fe440438a8102800f2f6c3098bdf17a60ebc00c8bcf077a00e43b280bf03ce07d4089800680332f6c5ef83af141a0eec5968043176a08dc5ef8b2d00862ed45558045050a29a49738449087e1fccb708241003101165e98bdf002206cc94e8bd5115a10e490c88f280872f4c657820317a22f843c8800e8073184c5e783bd017e079c31f81f50071000e001835c8083000c25e403f800633da01ec003055100ee0018a968073000cc9a403780060b9a01ac00305c900ce00182e0805f000cb1d402d80064272014c0032109009e001908e804b000c841402380060faa010c0031fa9007e00190628037000c853401980063c9a00bc00321650056001902e8027000c84b4011999600345e8400980064232000c01300022b6400986c90003000c0098001001240ac191806a800300bc0018011000242a4004902b213204b47b081271eea04bc79280131f1e035c8508015046a04ea00ac003014e5654182932f0ca6123c5444011800600248159099024e3dd4009823f022e012a004c003000242a400b800300a200547b080091fe600048548121023a42647928011091a0be4001800121520e5c85086a52016011c02f827b10e2452ca619087151642ac3cc906703da0d7c1de40118006000400890a8802f0bec7ba40158006004c00a8f25002e044400180091fe6419c02e82c71fb209cc4388865073a096c1a2963906a620c48498f9f0af61f9a00bc003000242a4177900b00123fcc00980191fb2005c354811105f6460c00f8f74802f000c00a8f25002600647ec80091fe6428400d99f10006005479280091fe6000485484b305f63dd400b812509b2426200dda27111d005600180091fe6014400182c71fb2000485482ef20160bec7ba801503da006a00fd0ab04ee000c7ec806301d5006e32183bc802b000c7ec906704ee37b4b1c835310620efc8d88f9e8013000c00082f52151000600180012132007c02880030002426400480211ec2006c00a812d20561234013900b0dae028414482f310fe56ec7f9401b800600847b080012132002438a80131eea13d4090801b1e4a016cca8900b091a007a00dc24d008e006a010c0030002426400482c7003d00060108003000240ac19180148043145c009819900d50056009807e80030024000805109190006001900b00061b5c004801302220b1c7b080a1002a18fc144887f1106201441280211e4a000401184b301a2003403540238006004c00a80211e4a1b5c0048111058e3d840508289110a22a431f8b490ab6428427886a326221c72000c0030026000401b803b2b3e3e7c8498ff30916573a010c0030dae00240098111058e3d840508289110620940108ff305e63dd408e864b030d00860018009058e0f7c0508f608033044416340098006008c0148fd90012194c14f80391fe61a9c00c8f2506564a8c849825b10c645748a14019800600e47f98029001200b414f865300463f640098ec51d8e00ccadb803510e200941b4886521263e7cca9868b215609741a2834d209a006401e822d064e008426883e3226d00f6001829f0026566c11f8543064d00e6001802900120bfc32940358006002414f80231fb256dc8d1804c804f000c3538026805f145c0cc400980063f640048f2500520bcc7f995b710e2219401182ed04460144026402589b2013c1c04009800600a403080230012428458e80708013004c08880031fb219fc014802520ce002412c886300060bcc1768ff302fa402a012c003004600a47ec8013332204447cf803d05e60bb47f9900b02fa5c14431917f2141008e00180290e2a00d47928025004600bc7df40238006008a017c0031fb266447cf803d002604447628ec7067a424c34582ed0446010cb3181e308d6460c85580d328c2465a013c2f31fe500960018029006a3c94833800900c23f6400980251f3e00f4013803f005e09743459093091e012404a402f800600a417f80651fe5009e0018fd9004a3e7c01e80351e4a000c32980130082218c088802e804b000c8338029006a3c940308fd90026011401c90a100a6218c0128653012a0444247809c804b000c01a8f25008a00a4004806105fe00947f9816502e241348bb8871004e2244aed4053800600a47ec915d00820bfc13a8ff28083000c8a0915d0052004c805865305e63fcc08899488073000c3999098804f000c7ec825904ba00e419d8f608013000c0308fd9068a20c41a980271f3e01140b880250012088a017c00320ce3f6412d917f04ae424c850963906a6123c0174035800600a47ec8033006a40ac02982f300823fcc83386a7332a1a2c3449093215601a412b834510620d4c8c38f9e80d3000c032cfd910c6457413a40418006014c01a902b213200a47ec82f31fe60104176900a808300cc0be804110c6072cc05825680a7000c01a902b00a3004c0884041ab6e21dc40d805d341d00fe001909a806b000c0204029800600d4815804100063dd401a902b007e3c940918fd90066016c0148051039601ec40b8865009a))) (q (ReplayFast.packedGroup 5 0x6d2003c6cd00060034bb38cdb318e154466f85230025000e5e9800f0022000c0038bd9018a07641fd82012e322cb411c88a32c8e03bc06e978b0e5218fc05a400797be005c5eb8019000e000437e801d17b6007c65a854d087215f4b84802700ee008200ecbdf001e001c00086fd0032005c5eb8bd300221824bea85b90ec6253c4768573085e026c451801d08d6153451980f1005a13a4b6c8020803b006400f40078032000c5e98bdf001e00443d786f1000e5f544a68927082a00745ea86cd0caa202c0b3841b005100760018bd317be1bc400c800f0022001c20a85b9003a10bc3b1801717ae18ac2e7854d004a00b41fd918d0f8e01cc02c8b2c80332f4c00780110a562aac11c8237165a5c640ec4007802e2f5c5ed85c9037a000c00386f117be003c0ef80230eae1f044a6892700321ed40e08415184e09fc1d182c3310a1b32011c57d003f1b3432a81b48033000c5e984152e761c5444d874517aa228c2a9802e802f000c5ef81df09661bec00086612d96005c5ed86130b9260841434017802e2f7c37d80010a3a12cc2b787632da218fc01640178966000c5ef86fb000264c43c886df0d2a005c0208763000d000e0018bd317c2003c008823703b200ccbf6400f801e008c0078003003200cc5e98be1003e0ffc5ef8bd5006e2f5c11c8b2d0362230406f930d025600d201bcbdf09661bec297803733e6000201bcbdf0df6010c3a2871502120a9a00fcbb5001e08dc001400f801e00dc5da400f97a62f7c3dc800f04722aacbb08c430e2a2f3c45183b30eca108c08988ab2f1662045ec400f97a62cb41db8bdf0f224b0c31f800f179e0ef43b28113003d00de11a99808047000c4e48bd317c2000c00c823703b20ffc5ef81b1118206ac9d284070bea17dc011403397a62f840018019046e07641ff8bdf0f520c7c084803917ae00ccb91871510761f4a019cbd30006006418f803902120c6c2a58045006608e401b404597be2f4c0018019063e00e45eb823703b22f844cc801080672f4c18f800301b6006401c8bd717aa0c6c2a581ab006601145ed87f3235501162978431004d00de0d58163006e00d492e86992b060c4a01cc1090a96185411c927f01be511c253920d054900660018be117a62f6400c8239165a08dc0ec83ef2c362f4445598e5261a127a00ccbe117b21c6c0018bd3063e08dccbc81d880072f4c451800302221fcc00a40038006011400c400380722f5c5e988a315562f845ec852b04521c6c5da804725ce08d40778b2d0fc620bc4908b51026a1d145ea80b70de215342528002808f2f4c5f08bd913b60042022c03917ae18542a181170fe6) (q (ReplayFast.packedGroup 4 0x2f4c3028ce71252332c0018b5d03f2077c48a890123de3394ae092eb07f232f40bd930d2ce60cd414c875503b62b62001c00100aa00c4624400180021f2c3f980070b9e0004001800d19ca001456c90f719ba020c29b903d0986337a003c6cd00060034bb3801b23960002002c0010f96000c006800504722d740038ce10fe6015a003c001000600349098ce4800b000c0068cdd0002000c0068ce50f5208dc11c8c4916ba07e495b92f1301e332c9868cbc8003000c006800719ba000466d97670d9a14bc0098007000a000c0068001001e12b431f85c90c2646ac00581610079003e66d8cdd19c25fd46724001800600340008cbd000a003411c823716ba31249788ce4800b000c006800719ba2b645258ce48003000c0068ce5000600340038cdd19ce001437d86130b9e077c00098210cc2560c0e0973a800b000c0068ce10032000c0068ce72c2a001c11c8083107e00146654007800600346738615000e15346728611001e005c03a96150ac616e400e8239046a3124002818100210016002930c803b0034672801982822d7200bc003001a3394007854d0b9e185431181df0ace32d421c857d14ce06741b7918d199600ec3dc92f70476021c104400f801a32f42c3964916ba02ec6704007800600346738cdb2ece1b340038ad90a7a) (ReplayFast.packedGroup 3 0x600340028be1000e00441fe800100562f7c3018929176a104c3fa8008800f00040038ad30479001e001800d17be001c001800d000a00040058bb504662aac088831d0fea0052005c003001a00145f08001010a00aa003c003001a00145f0800100562f7c98680b3179d0016002800104090016001800d17be0004001802b0ff6001400881c5000e07644c9841503da00fa003c0010f99001600092b8800700140018b5d00022f4c015891512024864672800700225ffc21e93652f9e338465e87570b6d001e00092b9000b000402a8c490056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41101 : (runProg 6 (evenMask 217) (s41101,get4 s41101 0) p41101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7587 u64 64),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),(R (R Z4288 u20 20) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,(R Z5141 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2331 45),(R Z6066 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3522,(R Z7768 u64 64),(R Z166 u20 20)⟩,⟨(R u87 Z981 87),Z4676,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1866,(R Z5271 u96 96),Z1866,Z1866⟩,⟨(R u49 Z2527 49),Z6430,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3759,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),Z4858,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2028,(R (R (R Z5406 u20 20) u84 84) u126 126),Z2028,Z2028⟩,⟨Z2754,(R Z6686 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z471,(R Z4052 u78 78),Z471,Z471⟩,⟨Z1352,Z5003,Z1352,Z1352⟩,⟨Z2204,(R Z5754 u96 96),Z2204,Z2204⟩,⟨Z2999,Z7196,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R Z7651 u64 64),(R u65 Z28 65)⟩,⟨Z724,Z4452,Z724,Z724⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5163 u78 78) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6158,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R Z7787 u30 30),(R u1 Z200 1)⟩,⟨Z1096,Z4743,Z1096,Z1096⟩,⟨Z1890,(R Z5301 u126 126),Z1890,Z1890⟩,⟨Z2575,Z6522,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3826,Z357,Z357⟩,⟨(R u56 Z1217 56),(R Z4887 u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2054,Z5599,Z2054,Z2054⟩,⟨(R u87 Z2828 87),(R Z6847 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4122 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1401 91),Z5028,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2229 107),(R Z5778 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7263 u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R Z7687 u64 64),(R u1 Z45 1)⟩,⟨(R (R u80 Z828 80) u96 96),(R Z4556 u96 96),(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨Z1772,(R (R Z5192 u78 78) u126 126),Z1772,Z1772⟩,⟨Z2482,Z6226,Z2482,Z2482⟩⟩,⟨⟨Z261,Z3639,(R Z7831 u64 64),Z261⟩,⟨Z1128,(R (R Z4768 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1962,(R (R Z5345 u20 20) u84 84),Z1962,Z1962⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6581 u30 30),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z383,Z3866,Z383,Z383⟩,⟨(R u91 Z1293 91),(R (R Z4919 u78 78) u126 126),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2076,Z5624,Z2076,Z2076⟩,⟨(R (R u56 Z2861 56) u64 64),Z6959,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4165 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R Z5065 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z5816 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7430,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z7734 u30 30),(R u65 Z115 65)⟩,⟨Z926,Z4596,Z926,Z926⟩,⟨(R u107 Z1815 107),Z5238,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3686,Z292,Z292⟩,⟨Z1144,(R (R Z4794 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1988,(R (R (R Z5376 u20 20) u84 84) u96 96),Z1988,Z1988⟩,⟨(R u113 Z2713 113),Z6622,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3970,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1336,(R (R Z4944 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2102,(R (R Z5715 u96 96) u126 126),Z2102,Z2102⟩,⟨(R u60 Z2957 60),(R Z7005 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z597 80),Z4232,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1509,(R (R (R Z5087 u20 20) u78 78) u84 84),Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z5954,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3244,(R Z7473 u64 64),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R Z7596 u64 64),(R u1 Z12 1)⟩,⟨(R u109 Z660 109),(R (R (R Z4308 u20 20) u84 84) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1610 91),(R Z5147 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2335 45),Z6085,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z176,Z3546,(R Z7773 u30 30),Z176⟩,⟨(R Z1065 u23 23),Z4692,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1875,Z5278,Z1875,Z1875⟩,⟨(R u49 Z2531 49),(R Z6446 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3763,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),(R Z4863 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2038,(R (R (R Z5417 u20 20) u84 84) u126 126),Z2038,Z2038⟩,⟨(R (R Z2781 u120 120) u126 126),Z6702,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z477,(R Z4081 u96 96),Z477,Z477⟩,⟨Z1356,(R Z5010 u126 126),Z1356,Z1356⟩,⟨(R u43 Z2213 43),(R Z5760 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3016 43),Z7234,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R Z7655 u30 30),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z4468,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6178,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,(R Z7791 u30 30),(R u65 Z225 65)⟩,⟨Z1102,(R Z4751 u78 78),Z1102,Z1102⟩,⟨(R u109 Z1924 109),(R (R Z5314 u20 20) u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R Z6534 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R Z4903 u126 126),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2058,(R Z5606 u126 126),Z2058,Z2058⟩,⟨(R u87 Z2833 87),Z6869,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4128 u20 20) u78 78) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1410 91),(R Z5040 u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2234 107),Z5789,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),(R Z7282 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R Z7696 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4566 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1777,(R (R (R Z5198 u20 20) u84 84) u96 96),Z1777,Z1777⟩,⟨(R u49 Z2493 49),Z6306,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z268,Z3654,Z7835,Z268⟩,⟨Z1132,Z4776,Z1132,Z1132⟩,⟨Z1967,(R (R Z5351 u20 20) u84 84),Z1967,Z1967⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6590 u30 30),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z387 80),Z3875,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1310,Z4926,Z1310,Z1310⟩,⟨Z2082,Z5637,Z2082,Z2082⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6970 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4170 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1489 u30 30),(R (R Z5071 u78 78) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2269 107),(R Z5841 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7440,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R Z7739 u30 30),(R u65 Z126 65)⟩,⟨(R Z931 u84 84),Z4620,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1833,Z5242,Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6370,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3710,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1175 87),Z4812,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1992,(R (R Z5383 u20 20) u84 84),Z1992,Z1992⟩,⟨(R u113 Z2720 113),Z6638,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3988 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1340,(R (R (R Z4950 u20 20) u84 84) u126 126),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5724,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2962 60),(R Z7026 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z604 80),Z4252,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1515,(R Z5101 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2316 109),Z5974,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R Z7485 u64 64),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7629 u64 64),(R u65 Z20 65)⟩,⟨Z676,Z4352,Z676,Z676⟩,⟨Z1614,(R (R Z5151 u78 78) u96 96),Z1614,Z1614⟩,⟨(R u45 Z2339 45),Z6102,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3555,(R Z7777 u30 30),(R Z188 u84 84)⟩,⟨(R u87 Z1071 87),(R Z4732 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1882,Z5284,Z1882,Z1882⟩,⟨(R u113 Z2551 113),Z6478,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3769,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),Z4869,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2046,Z5474,Z2046,Z2046⟩,⟨(R Z2785 u126 126),Z6754,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z485,Z4090,Z485,Z485⟩,⟨(R u91 Z1387 91),(R Z5014 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2218 43),(R (R Z5766 u96 96) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7247 u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,Z7669,(R u1 Z37 1)⟩,⟨Z776,(R Z4516 u96 96),Z776,Z776⟩,⟨Z1742,(R Z5173 u78 78),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),Z6194,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R (R Z7795 u30 30) u64 64),(R u65 Z233 65)⟩,⟨Z1111,(R Z4757 u78 78),Z1111,Z1111⟩,⟨Z1939,(R (R Z5320 u20 20) u84 84),Z1939,Z1939⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3854,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1278 u27 27),(R Z4908 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2062,(R Z5610 u96 96),Z2062,Z2062⟩,⟨(R u56 Z2844 56),(R Z6916 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4148 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,Z5050,Z1425,Z1425⟩,⟨(R u107 Z2241 107),Z5796,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3119 45),(R Z7292 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R (R Z7704 u30 30) u64 64),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4572 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,(R (R Z5202 u20 20) u84 84),Z1781,Z1781⟩,⟨(R u49 Z2499 49),Z6322,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z272,Z3671,(R Z7842 u64 64),Z272⟩,⟨Z1136,Z4783,Z1136,Z1136⟩,⟨Z1973,(R (R Z5366 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2681,(R (R Z6597 u30 30) u64 64),Z2681,Z2681⟩⟩,⟨⟨Z391,Z3879,Z391,Z391⟩,⟨Z1317,Z4931,Z1317,Z1317⟩,⟨Z2090,(R Z5645 u126 126),Z2090,Z2090⟩,⟨(R u113 Z2928 113),(R Z6981 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,(R Z4186 u78 78),Z579,Z579⟩,⟨Z1495,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1495,Z1495⟩,⟨(R u107 Z2275 107),(R Z5855 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3234 u64 64),Z7449,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z7754,Z139⟩,⟨Z936,(R Z4642 u126 126),Z936,Z936⟩,⟨Z1849,Z5259,Z1849,Z1849⟩,⟨(R u113 Z2519 113),Z6390,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z302,Z3719,Z302,Z302⟩,⟨(R u87 Z1179 87),Z4831,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,(R (R Z5392 u20 20) u84 84),Z1996,Z1996⟩,⟨Z2734,Z6657,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z4012 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z4981 u96 96),Z1344,Z1344⟩,⟨Z2175,Z5737,Z2175,Z2175⟩,⟨Z2982,(R Z7117 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4262 u20 20) u84 84),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1550,(R Z5120 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2323 109),(R Z5994 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z7508,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7646,(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4432 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),(R Z5157 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6126,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R Z192 u84 84),Z3566,(R Z7783 u30 30),(R Z192 u84 84)⟩,⟨(R u87 Z1082 87),Z4738,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,Z5292,Z1886,Z1886⟩,⟨(R u113 Z2555 113),Z6506,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z348,Z3816,Z348,Z348⟩,⟨(R u87 Z1200 87),Z4876,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2050,Z5493,Z2050,Z2050⟩,⟨(R u56 Z2792 56),(R Z6828 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z499,(R Z4114 u126 126),Z499,Z499⟩,⟨(R u91 Z1391 91),(R Z5020 u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2224 43),(R (R Z5772 u96 96) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z3067 60),Z7255,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,(R Z7677 u64 64),(R u1 Z41 1)⟩,⟨(R u80 Z821 80),(R Z4548 u126 126),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1768,(R (R Z5181 u78 78) u126 126),Z1768,Z1768⟩,⟨(R u80 Z2477 80),Z6210,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z249,Z3632,Z7821,Z249⟩,⟨Z1124,(R Z4761 u78 78),Z1124,Z1124⟩,⟨Z1955,(R (R Z5326 u20 20) u84 84),Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R Z6568 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3861,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1284 91),(R Z4913 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u56 Z2066 56),(R Z5616 u96 96),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2852 56),(R Z6937 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4152 u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5060 u78 78),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5802,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3147 109),(R Z7414 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7729 u64 64),Z88⟩,⟨(R Z905 u20 20),(R (R Z4584 u96 96) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u43 Z1792 43),Z5216,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),Z6338,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3680,(R Z7851 u64 64),Z283⟩,⟨Z1140,(R (R (R Z4789 u20 20) u84 84) u96 96),Z1140,Z1140⟩,⟨Z1982,(R (R Z5372 u20 20) u84 84),Z1982,Z1982⟩,⟨(R u49 Z2699 49),Z6606,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z395,Z3883,Z395,Z395⟩,⟨Z1327,(R (R Z4939 u20 20) u84 84),Z1327,Z1327⟩,⟨(R Z2098 u120 120),(R Z5709 u96 96),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 Z2947 60),Z6995,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4216 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1500,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z5895,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3238,(R Z7457 u30 30),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z7759,Z159⟩,⟨(R (R Z960 u20 20) u27 27),Z4651,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1858,(R Z5266 u126 126),Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3739,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1183 87),Z4850,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2018,(R (R Z5398 u20 20) u84 84),Z2018,Z2018⟩,⟨(R u56 Z2745 56),(R Z6669 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z465,(R Z4044 u126 126),Z465,Z465⟩,⟨Z1348,Z4985,Z1348,Z1348⟩,⟨Z2199,(R Z5745 u126 126),Z2199,Z2199⟩,⟨(R (R Z2995 u124 124) u126 126),Z7158,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4274 u20 20) u84 84) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,(R Z5126 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z6034,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7566 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R Z7588 u30 30),(R u1 Z4 1)⟩,⟨(R u45 Z637 45),(R (R Z4292 u20 20) u84 84),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5142 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2332 45),Z6074,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3524,(R Z7770 u30 30),(R Z167 u20 20)⟩,⟨Z1042,(R Z4688 u126 126),Z1042,Z1042⟩,⟨Z1867,(R Z5272 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2528 49),Z6434,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z333,Z3760,Z333,Z333⟩,⟨(R u87 Z1189 87),(R Z4859 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R (R Z5407 u20 20) u84 84),Z2032,Z2032⟩,⟨Z2759,Z6690,Z2759,Z2759⟩⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,⟨Z1353,Z5004,Z1353,Z1353⟩,⟨Z2205,(R Z5755 u96 96),Z2205,Z2205⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7201 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R Z7652 u30 30),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R Z4461 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5164 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6162,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3595,(R Z7788 u30 30),(R u1 Z206 1)⟩,⟨Z1098,Z4744,Z1098,Z1098⟩,⟨(R u45 Z1892 45),Z5302,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),Z6526,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3827,Z359,Z359⟩,⟨(R u56 Z1221 56),Z4888,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2055 56),Z5600,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2830,(R Z6848 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),(R Z4124 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1407 91),Z5030,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2230 107),(R (R Z5781 u96 96) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7264 u30 30) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R Z7688 u30 30),(R u65 Z62 65)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u96 96),(R Z4560 u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨Z1774,(R (R Z5193 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u49 Z2490 49),(R Z6230 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3641,(R Z7832 u64 64),Z262⟩,⟨Z1129,Z4771,Z1129,Z1129⟩,⟨Z1964,(R (R Z5346 u20 20) u84 84),Z1964,Z1964⟩,⟨(R u56 Z2640 56),(R Z6582 u30 30),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u80 Z384 80),Z3868,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1305,(R Z4920 u78 78),Z1305,Z1305⟩,⟨Z2077,(R Z5630 u126 126),Z2077,Z2077⟩,⟨(R (R u56 Z2862 56) u64 64),Z6961,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4166 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1480,(R Z5066 u78 78),Z1480,Z1480⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5818,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7433 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R Z7735 u30 30),(R u65 Z116 65)⟩,⟨Z927,Z4600,Z927,Z927⟩,⟨(R u107 Z1818 107),Z5239,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3688,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1145,(R (R (R Z4797 u20 20) u84 84) u126 126),Z1145,Z1145⟩,⟨Z1989,(R (R (R Z5377 u20 20) u84 84) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2714 113),(R Z6626 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z402,Z3976,Z402,Z402⟩,⟨Z1337,(R (R Z4945 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5716 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2958 60),(R Z7007 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z599,(R Z4245 u126 126),Z599,Z599⟩,⟨Z1510,(R Z5094 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z5956,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,Z7474,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R Z7601 u30 30),(R u1 Z16 1)⟩,⟨(R u109 Z663 109),(R (R Z4312 u20 20) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1611 91),(R (R Z5148 u78 78) u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2336 45),Z6086,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z178,Z3547,(R Z7774 u30 30),Z178⟩,⟨Z1067,(R Z4704 u126 126),Z1067,Z1067⟩,⟨Z1876,Z5279,Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6454,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3764,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),(R (R Z4866 u96 96) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2041,Z5435,Z2041,Z2041⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6706 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z478,(R Z4082 u96 96),Z478,Z478⟩,⟨Z1357,Z5011,Z1357,Z1357⟩,⟨(R u43 Z2214 43),(R Z5761 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R Z7237 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R Z7656 u30 30),(R u65 Z34 65)⟩,⟨Z750,(R Z4513 u96 96),Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5170 u78 78) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R Z7792 u30 30),(R u65 Z226 65)⟩,⟨Z1105,(R (R (R Z4752 u20 20) u78 78) u84 84),Z1105,Z1105⟩,⟨(R u109 Z1925 109),(R (R Z5316 u20 20) u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),Z6538,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3831,Z366,Z366⟩,⟨Z1254,(R Z4904 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2059 56),Z5607,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2834 u120 120),(R Z6873 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4138 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1411 91),Z5042,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2238 107),Z5790,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3111 45),(R Z7286 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R Z7699 u30 30),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4567 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R (R Z5199 u20 20) u84 84),Z1778,Z1778⟩,⟨(R u49 Z2495 49),Z6310,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z269,Z3656,(R Z7836 u64 64),Z269⟩,⟨Z1133,Z4777,Z1133,Z1133⟩,⟨Z1968,(R (R (R Z5363 u20 20) u84 84) u96 96),Z1968,Z1968⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6593 u30 30),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u80 Z388 80),Z3876,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1311,(R Z4927 u96 96),Z1311,Z1311⟩,⟨Z2084,Z5638,Z2084,Z2084⟩,⟨Z2893,Z6972,Z2893,Z2893⟩⟩,⟨⟨Z565,(R Z4172 u78 78),Z565,Z565⟩,⟨(R Z1491 u30 30),(R Z5072 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2270 107),Z5842,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R Z7443 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R (R Z7740 u30 30) u64 64),(R u65 Z127 65)⟩,⟨(R Z932 u84 84),Z4624,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,(R Z5245 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6374,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3712,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1176 87),(R Z4828 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1993,(R (R Z5384 u20 20) u84 84),Z1993,Z1993⟩,⟨(R u113 Z2725 113),Z6646,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4000,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z4951 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5725,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2964,(R Z7030 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z605,(R (R Z4254 u20 20) u84 84),Z605,Z605⟩,⟨Z1516,(R (R Z5117 u78 78) u96 96),Z1516,Z1516⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,(R Z7487 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7632 u64 64),(R u65 Z21 65)⟩,⟨Z689,(R Z4364 u126 126),Z689,Z689⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z5152 u78 78) u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2356 109),Z6110,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z189,Z3557,(R Z7778 u30 30),Z189⟩,⟨(R u87 Z1072 87),(R Z4733 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1883,Z5287,Z1883,Z1883⟩,⟨(R u113 Z2552 113),(R Z6490 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z344,Z3771,Z344,Z344⟩,⟨(R u87 Z1197 87),Z4871,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2047,Z5475,Z2047,Z2047⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6784 u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,⟨(R u91 Z1388 91),(R Z5015 u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2221 43),(R Z5767 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7248 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3394,(R Z7672 u64 64),(R u1 Z38 1)⟩,⟨(R u80 Z808 80),Z4532,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1754,(R (R Z5176 u78 78) u126 126),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6198 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R (R Z7796 u30 30) u64 64),(R u65 Z239 65)⟩,⟨Z1114,(R (R Z4758 u78 78) u96 96),Z1114,Z1114⟩,⟨Z1943,(R (R Z5321 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6558,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3858,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R Z4910 u78 78),Z1279,Z1279⟩,⟨(R u56 Z2063 56),(R Z5611 u96 96),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2846 56),Z6933,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4149 u78 78) u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1426 60),(R Z5056 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R u45 Z3121 45),(R Z7410 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R Z7711 u64 64),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4581 u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,(R (R Z5203 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2500 49),Z6326,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z273,Z3672,(R Z7845 u64 64),Z273⟩,⟨Z1137,(R (R Z4784 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1975,(R (R Z5367 u20 20) u84 84),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R (R Z6598 u30 30) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z3880,Z392,Z392⟩,⟨Z1321,(R Z4935 u126 126),Z1321,Z1321⟩,⟨Z2093,Z5646,Z2093,Z2093⟩,⟨(R u113 Z2937 113),Z6986,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4188 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1497,(R (R (R (R Z5078 u20 20) u78 78) u84 84) u96 96),Z1497,Z1497⟩,⟨(R u107 Z2277 107),Z5856,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3235 u64 64),(R Z7452 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z7755,Z141⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z4644 u126 126),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1850,Z5260,Z1850,Z1850⟩,⟨(R u113 Z2520 113),Z6394,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z305,Z3733,Z305,Z305⟩,⟨(R u87 Z1180 87),(R Z4836 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1999,(R (R (R Z5395 u20 20) u84 84) u126 126),Z1999,Z1999⟩,⟨(R u56 Z2736 56),Z6658,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,⟨Z1345,Z4982,Z1345,Z1345⟩,⟨Z2176,Z5738,Z2176,Z2176⟩,⟨Z2992,(R Z7136 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z611,(R (R Z4263 u20 20) u84 84),Z611,Z611⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5121 u78 78),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2324 109),Z5998,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R Z7535 u30 30),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7647,(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4436,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1630,(R Z5158 u78 78),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6130,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3581,(R Z7784 u30 30),(R Z193 u84 84)⟩,⟨(R u87 Z1083 87),Z4740,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,Z5293,Z1887,Z1887⟩,⟨(R u113 Z2556 113),Z6510,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1201,Z4878,Z1201,Z1201⟩,⟨Z2051,Z5498,Z2051,Z2051⟩,⟨(R u56 Z2795 56),(R Z6839 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z500,(R Z4116 u126 126),Z500,Z500⟩,⟨(R u91 Z1394 91),Z5022,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2225 43),(R Z5773 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z3068 60),(R Z7256 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,Z7678,(R u1 Z42 1)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z4553 u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨Z1769,(R Z5182 u78 78),Z1769,Z1769⟩,⟨(R u80 Z2479 80),Z6214,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z251,Z3633,(R Z7822 u64 64),Z251⟩,⟨Z1125,(R Z4763 u78 78),Z1125,Z1125⟩,⟨Z1956,(R (R Z5341 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2626,(R Z6570 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨Z1286,(R Z4914 u78 78),Z1286,Z1286⟩,⟨Z2067,Z5617,Z2067,Z2067⟩,⟨(R u56 Z2853 56),Z6940,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4156 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1442 91),(R Z5062 u78 78),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2246 43),(R Z5805 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3150 109),Z7419,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R Z7731 u64 64),(R u1 Z89 1)⟩,⟨(R Z906 u20 20),(R Z4586 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u43 Z1793 43),Z5221,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2508 113),Z6342,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3682,(R Z7852 u64 64),Z285⟩,⟨Z1141,(R (R Z4791 u20 20) u84 84),Z1141,Z1141⟩,⟨Z1983,(R (R (R Z5373 u20 20) u84 84) u96 96),Z1983,Z1983⟩,⟨(R u49 Z2700 49),Z6610,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3884,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1333 u30 30),(R (R Z4941 u20 20) u84 84),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R Z2099 u120 120),(R Z5710 u96 96),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 Z2949 60),Z6997,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4220,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1501,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1501,Z1501⟩,⟨(R u45 Z2307 45),Z5899,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3239,(R Z7459 u30 30),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3517,(R Z7762 u64 64),(R Z162 u20 20)⟩,⟨(R (R Z962 u23 23) u27 27),Z4656,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1859,(R Z5268 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2524 49),(R Z6414 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3741,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1184 87),Z4851,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2020,(R (R (R Z5401 u20 20) u84 84) u126 126),Z2020,Z2020⟩,⟨(R u56 Z2748 56),Z6674,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z466,Z4046,Z466,Z466⟩,⟨Z1349,(R Z4989 u126 126),Z1349,Z1349⟩,⟨Z2201,Z5746,Z2201,Z2201⟩,⟨(R Z2996 u124 124),Z7161,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4276 u20 20) u84 84) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1575,(R (R Z5138 u78 78) u96 96),Z1575,Z1575⟩,⟨(R u109 Z2328 109),Z6046,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7569 u30 30),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,Z7591,(R u1 Z8 1)⟩,⟨(R u109 Z657 109),(R (R Z4296 u20 20) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5143 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2333 45),Z6078,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3525,(R Z7771 u30 30),Z172⟩,⟨(R Z1063 u23 23),Z4689,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1870,(R (R Z5275 u96 96) u126 126),Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6438,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3761,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),(R Z4860 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2034,(R (R (R Z5410 u20 20) u84 84) u126 126),Z2034,Z2034⟩,⟨Z2770,Z6694,Z2770,Z2770⟩⟩,⟨⟨Z475,Z4078,Z475,Z475⟩,⟨Z1354,Z5005,Z1354,Z1354⟩,⟨Z2206,(R Z5756 u96 96),Z2206,Z2206⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7229 u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R Z7653 u30 30),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R Z4463 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5165 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6166 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3596,(R Z7789 u30 30),(R u1 Z213 1)⟩,⟨Z1099,(R Z4749 u126 126),Z1099,Z1099⟩,⟨(R u45 Z1899 45),(R Z5305 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),(R Z6530 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3828,Z360,Z360⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z4892 u126 126),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2056,Z5601,Z2056,Z2056⟩,⟨(R u87 Z2831 87),(R Z6852 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4125 u20 20) u78 78) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1408 91),(R Z5034 u126 126),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2232 107),(R Z5782 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7277 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7691,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4562 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R (R Z5195 u20 20) u84 84),Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6294,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3652,Z7833,Z263⟩,⟨Z1130,(R Z4774 u96 96),Z1130,Z1130⟩,⟨Z1965,(R (R Z5347 u20 20) u84 84),Z1965,Z1965⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6586 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z385,Z3873,Z385,Z385⟩,⟨Z1307,(R (R Z4921 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2079,Z5631,Z2079,Z2079⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6962 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4167 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1483,(R Z5067 u78 78),Z1483,Z1483⟩,⟨(R u43 Z2251 43),(R Z5821 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7435 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7736 u30 30),(R u65 Z117 65)⟩,⟨Z929,Z4604,Z929,Z929⟩,⟨(R u107 Z1819 107),Z5240,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3707,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1146,(R (R Z4798 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1990,(R (R (R (R Z5380 u20 20) u84 84) u96 96) u126 126),Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z6630,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z406,(R Z3978 u78 78),Z406,Z406⟩,⟨Z1338,(R (R Z4946 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5719,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2959 60),(R (R Z7008 u30 30) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z602 80),Z4249,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1513,(R Z5096 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2314 109),Z5962,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3248,(R Z7478 u64 64),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7604 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),Z4340,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3550,(R (R Z7775 u30 30) u64 64),Z182⟩,⟨(R Z1068 u23 23),Z4708,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1877,Z5280,Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z6458 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z341,Z3765,Z341,Z341⟩,⟨(R u87 Z1194 87),(R Z4867 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2043,Z5459,Z2043,Z2043⟩,⟨(R Z2783 u120 120),(R Z6710 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z483,(R Z4084 u96 96),Z483,Z483⟩,⟨Z1358,(R Z5012 u96 96),Z1358,Z1358⟩,⟨(R u43 Z2216 43),(R Z5762 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7239 u30 30),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨Z35,Z3388,(R Z7658 u30 30),Z35⟩,⟨(R u80 Z752 80),(R Z4514 u96 96),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),Z6186,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R (R Z7793 u30 30) u64 64),(R u65 Z227 65)⟩,⟨Z1107,(R Z4753 u78 78),Z1107,Z1107⟩,⟨(R u109 Z1931 109),(R (R (R Z5317 u20 20) u84 84) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,Z3847,Z369,Z369⟩,⟨(R Z1275 u27 27),(R (R (R Z4905 u20 20) u78 78) u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2060,(R Z5608 u96 96),Z2060,Z2060⟩,⟨(R u56 Z2841 56),(R Z6883 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(R Z4140 u78 78),Z512,Z512⟩,⟨(R u91 Z1412 91),(R Z5045 u126 126),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2239 107),Z5791,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3113 45),(R Z7289 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R Z7701 u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4568 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R (R Z5200 u20 20) u84 84),Z1779,Z1779⟩,⟨(R u49 Z2496 49),(R Z6314 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z270,Z3658,Z7838,Z270⟩,⟨Z1134,Z4779,Z1134,Z1134⟩,⟨Z1969,(R (R Z5364 u20 20) u84 84),Z1969,Z1969⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6594 u30 30),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z389,Z3877,Z389,Z389⟩,⟨Z1315,Z4928,Z1315,Z1315⟩,⟨Z2086,(R Z5641 u126 126),Z2086,Z2086⟩,⟨(R u49 Z2902 49),(R Z6973 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,(R (R Z4182 u78 78) u126 126),Z568,Z568⟩,⟨Z1493,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1493,Z1493⟩,⟨(R u107 Z2272 107),(R Z5845 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3226,(R Z7444 u30 30),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z7748,(R u65 Z128 65)⟩,⟨(R Z933 u84 84),Z4628,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1840,Z5246,Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6378,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3713,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1177 87),Z4829,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1994,(R (R Z5389 u20 20) u84 84),Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R Z6650 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z4957,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5730 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R Z7033 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4256 u20 20) u84 84),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1517,(R Z5118 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2320 109),Z5982,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,(R Z7488 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R Z7642 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4368,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3559,(R (R Z7781 u30 30) u64 64),(R Z190 u84 84)⟩,⟨Z1076,(R (R Z4735 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1884,(R Z5290 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2553 113),Z6494,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3773,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1198 87),(R Z4874 u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2048,Z5480,Z2048,Z2048⟩,⟨Z2787,(R Z6792 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨(R u91 Z1389 91),(R Z5016 u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2222 43),(R Z5768 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u60 Z3056 60),Z7251,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,Z7674,(R u1 Z39 1)⟩,⟨(R u80 Z810 80),Z4536,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1755,(R Z5177 u78 78),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),Z6202,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3619,Z7803,Z244⟩,⟨Z1122,(R Z4759 u78 78),Z1122,Z1122⟩,⟨Z1950,(R (R Z5322 u20 20) u84 84),Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z6562,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3859,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1281 91),(R (R Z4911 u78 78) u96 96),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2064,(R Z5612 u96 96),Z2064,Z2064⟩,⟨(R u56 Z2847 56),Z6934,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4150 u78 78) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1429 60),(R (R (R Z5057 u20 20) u78 78) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2243 43),(R Z5800 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),Z7411,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,Z7718,(R u65 Z71 65)⟩,⟨Z883,(R (R Z4582 u96 96) u126 126),Z883,Z883⟩,⟨Z1784,(R (R (R Z5206 u20 20) u84 84) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2505 49),Z6330,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3675,(R Z7847 u64 64),Z276⟩,⟨Z1138,(R (R Z4786 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1979,(R (R Z5368 u20 20) u84 84),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R (R Z6599 u30 30) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3881,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1322,Z4936,Z1322,Z1322⟩,⟨(R Z2096 u120 120),(R Z5652 u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2942,(R Z6991 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4192 u20 20) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1498,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1498,Z1498⟩,⟨(R u45 Z2299 45),(R Z5862 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3236 u64 64),(R Z7455 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3503,Z7757,Z146⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4648,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1853,Z5261,Z1853,Z1853⟩,⟨(R u113 Z2521 113),Z6402,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨(R u87 Z1181 87),Z4837,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2006,(R (R Z5396 u20 20) u84 84),Z2006,Z2006⟩,⟨(R u56 Z2737 56),Z6662,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨Z1346,Z4983,Z1346,Z1346⟩,⟨Z2177,(R Z5741 u126 126),Z2177,Z2177⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7141 u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z615,(R (R Z4270 u20 20) u84 84),Z615,Z615⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5122 u78 78),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z7538 u30 30) u64 64),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,Z7648,(R u65 Z26 65)⟩,⟨(R Z696 u30 30),Z4440,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5159 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6134 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,Z3585,(R Z7785 u30 30),Z194⟩,⟨Z1093,(R Z4741 u96 96),Z1093,Z1093⟩,⟨Z1888,(R Z5296 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2557 113),Z6514,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1215,(R Z4881 u126 126),Z1215,Z1215⟩,⟨(R u56 Z2052 56),Z5502,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2813 u23 23),Z6842,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z501,Z4118,Z501,Z501⟩,⟨(R u91 Z1395 91),Z5023,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2226 107),(R Z5774 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7259 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R Z7681 u64 64),(R u1 Z43 1)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R Z4554 u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1770,(R (R Z5185 u78 78) u126 126),Z1770,Z1770⟩,⟨(R u80 Z2480 80),Z6218,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z258,Z3635,(R Z7826 u64 64),Z258⟩,⟨Z1126,(R (R Z4766 u78 78) u126 126),Z1126,Z1126⟩,⟨Z1959,(R (R (R Z5342 u20 20) u84 84) u96 96),Z1959,Z1959⟩,⟨Z2628,(R Z6574 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z381 80),Z3863,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1287,(R Z4915 u78 78),Z1287,Z1287⟩,⟨(R u56 Z2068 56),Z5618,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2856 56),Z6942,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4160 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5063 u78 78) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u43 Z2247 43),Z5806,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3151 109),(R Z7422 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,(R Z7732 u64 64),(R u1 Z91 1)⟩,⟨(R Z907 u20 20),(R Z4588 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u43 Z1801 43),Z5236,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2509 113),(R Z6346 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3683,Z286,Z286⟩,⟨Z1142,(R (R Z4792 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1984,(R (R (R Z5374 u20 20) u84 84) u96 96),Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z6614,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3885,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1334,(R (R (R Z4942 u20 20) u84 84) u96 96),Z1334,Z1334⟩,⟨(R Z2100 u120 120),(R Z5711 u96 96),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2953,Z6999,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z592 80),Z4229,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1506,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z5903,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3241,(R (R Z7460 u30 30) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3519,(R Z7765 u64 64),(R Z164 u20 20)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4673,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1862,(R Z5269 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6422,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3756,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1185 87),Z4852,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(R (R Z5402 u20 20) u84 84),Z2021,Z2021⟩,⟨(R u56 Z2749 56),Z6678,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,⟨Z1350,Z4990,Z1350,Z1350⟩,⟨Z2202,(R Z5752 u126 126),Z2202,Z2202⟩,⟨(R Z2997 u126 126),(R Z7172 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4280 u20 20) u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,(R Z5139 u78 78),Z1576,Z1576⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨Z3317,Z7574,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3324,Z7593,(R u1 Z9 1)⟩,⟨(R u109 Z659 109),(R (R (R Z4306 u20 20) u84 84) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z5146 u78 78) u126 126),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2334 45),Z6082,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z174,Z3545,(R Z7772 u30 30),Z174⟩,⟨(R Z1064 u23 23),Z4691,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1873,(R Z5276 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6442,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,⟨(R u87 Z1191 87),(R Z4861 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2035,(R (R Z5411 u20 20) u84 84),Z2035,Z2035⟩,⟨Z2779,(R Z6698 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z476,Z4080,Z476,Z476⟩,⟨Z1355,Z5006,Z1355,Z1355⟩,⟨(R u43 Z2212 43),(R (R Z5759 u96 96) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7232,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R Z7654 u30 30),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R Z4464 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5166 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6174,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3609,(R (R Z7790 u30 30) u64 64),(R u65 Z221 65)⟩,⟨Z1101,Z4750,Z1101,Z1101⟩,⟨(R u109 Z1918 109),(R Z5312 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),(R Z6532 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z3829,Z363,Z363⟩,⟨(R u87 Z1230 87),(R Z4896 u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2057 56),Z5603,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u87 Z2832 87),(R (R Z6855 u30 30) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z509,(R (R (R Z4126 u20 20) u78 78) u84 84),Z509,Z509⟩,⟨(R u91 Z1409 91),Z5036,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2233 107),(R (R Z5788 u96 96) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,Z7280,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,Z7693,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4565 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1776,(R (R Z5197 u20 20) u84 84),Z1776,Z1776⟩,⟨(R u49 Z2492 49),Z6298,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3653,Z7834,Z267⟩,⟨Z1131,Z4775,Z1131,Z1131⟩,⟨Z1966,(R (R (R Z5350 u20 20) u84 84) u126 126),Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6588 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨Z1309,Z4924,Z1309,Z1309⟩,⟨Z2080,(R Z5636 u126 126),Z2080,Z2080⟩,⟨(R (R u56 Z2865 56) u64 64),Z6967,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4168 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1484,(R Z5068 u78 78),Z1484,Z1484⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5830 u126 126),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3183 u30 30),Z7438,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R Z7737 u30 30),(R u65 Z118 65)⟩,⟨(R Z930 u84 84),(R Z4616 u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1828 107),Z5241,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z6366 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3708,Z296,Z296⟩,⟨Z1147,Z4806,Z1147,Z1147⟩,⟨Z1991,(R (R (R Z5381 u20 20) u84 84) u96 96),Z1991,Z1991⟩,⟨(R u113 Z2719 113),Z6634,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3980 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1339,(R (R Z4947 u20 20) u84 84),Z1339,Z1339⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5723 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2960 60),(R Z7021 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u80 Z603 80),Z4251,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1514,(R Z5097 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2315 109),Z5970,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3252,(R Z7482 u64 64),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z7626 u64 64),(R u65 Z19 65)⟩,⟨(R Z665 u78 78),Z4348,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1613 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2338 45),(R Z6098 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z185,Z3553,(R Z7776 u30 30),Z185⟩,⟨(R u87 Z1070 87),(R Z4729 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1879,(R Z5283 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6469,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3767,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),Z4868,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2044,Z5473,Z2044,Z2044⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6712 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨Z1359,(R Z5013 u96 96),Z1359,Z1359⟩,⟨(R u43 Z2217 43),(R Z5763 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3042 107),Z7242,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3392,(R (R Z7659 u30 30) u64 64),(R u1 Z36 1)⟩,⟨(R u80 Z758 80),(R Z4515 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1731,(R Z5172 u78 78),Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6190,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R Z7794 u30 30),(R u65 Z232 65)⟩,⟨Z1108,(R Z4755 u78 78),Z1108,Z1108⟩,⟨(R u109 Z1936 109),(R (R Z5318 u20 20) u84 84),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2605 113),Z6550,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3848,Z372,Z372⟩,⟨(R Z1276 u27 27),(R Z4906 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u56 Z2061 56),(R Z5609 u96 96),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2843 56),Z6911,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4146 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R Z5794 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),(R Z7291 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R Z7703 u30 30),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4570 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R (R Z5201 u20 20) u84 84),Z1780,Z1780⟩,⟨(R u49 Z2497 49),Z6318,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z271,Z3660,(R Z7839 u64 64),Z271⟩,⟨Z1135,(R Z4782 u126 126),Z1135,Z1135⟩,⟨Z1972,(R (R Z5365 u20 20) u84 84),Z1972,Z1972⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6595 u30 30),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z390 80),Z3878,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1316,Z4930,Z1316,Z1316⟩,⟨Z2088,Z5642,Z2088,Z2088⟩,⟨(R u113 Z2924 113),Z6978,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z573,(R (R Z4184 u78 78) u126 126),Z573,Z573⟩,⟨Z1494,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1494,Z1494⟩,⟨(R u107 Z2273 107),(R Z5852 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3232 u64 64),Z7447,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R Z7753 u64 64),(R u65 Z130 65)⟩,⟨Z934,Z4632,Z934,Z934⟩,⟨Z1847,(R Z5258 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨(R u87 Z1178 87),Z4830,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1995,(R (R Z5391 u20 20) u84 84),Z1995,Z1995⟩,⟨Z2731,Z6654,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),(R Z4010 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z4980,Z1343,Z1343⟩,⟨Z2155,(R Z5736 u126 126),Z2155,Z2155⟩,⟨Z2971,(R Z7036 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4261 u20 20) u84 84),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1518,(R Z5119 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z5986,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3262,(R Z7503 u30 30),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R Z7643 u30 30),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R Z4430 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1617 91),(R (R Z5156 u78 78) u96 96),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2360 109),Z6118,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3560,(R Z7782 u30 30),(R Z191 u84 84)⟩,⟨Z1077,Z4736,Z1077,Z1077⟩,⟨Z1885,Z5291,Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R Z6498 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3774,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1199 87),Z4875,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2049,Z5482,Z2049,Z2049⟩,⟨(R u56 Z2789 56),(R Z6820 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,⟨(R u91 Z1390 91),(R (R Z5019 u96 96) u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2223 43),(R Z5769 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3061 60),Z7253,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,Z7676,(R u1 Z40 1)⟩,⟨(R u80 Z812 80),(R Z4545 u126 126),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1756,(R Z5178 u78 78),Z1756,Z1756⟩,⟨(R u80 Z2476 80),Z6206,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z247,Z3620,(R Z7807 u64 64),Z247⟩,⟨Z1123,(R Z4760 u78 78),Z1123,Z1123⟩,⟨Z1953,(R (R (R Z5325 u20 20) u84 84) u126 126),Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R Z6566 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3860,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1283 91),(R Z4912 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u56 Z2065 56),(R (R Z5615 u96 96) u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2850 56),Z6936,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4151 u78 78) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1432 60),(R Z5058 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2244 43),Z5801,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),Z7413,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R Z7722 u64 64),Z87⟩,⟨(R Z904 u20 20),(R (R Z4583 u96 96) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u43 Z1789 43),(R (R Z5207 u20 20) u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),Z6334,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3677,(R Z7848 u64 64),Z277⟩,⟨Z1139,(R (R Z4788 u20 20) u84 84),Z1139,Z1139⟩,⟨Z1981,(R (R (R Z5371 u20 20) u84 84) u126 126),Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R (R Z6600 u30 30) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3882,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1323,(R (R Z4937 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2097,(R Z5708 u96 96),Z2097,Z2097⟩,⟨Z2946,(R Z6992 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R Z4214 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1499,(R (R (R Z5080 u20 20) u78 78) u84 84),Z1499,Z1499⟩,⟨(R u45 Z2300 45),(R Z5868 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,(R Z7456 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z152,Z3505,(R Z7758 u64 64),Z152⟩,⟨(R (R Z959 u20 20) u23 23),Z4649,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨Z2522,Z6406,Z2522,Z2522⟩⟩,⟨⟨Z318,Z3737,Z318,Z318⟩,⟨(R u87 Z1182 87),(R Z4849 u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2017,(R (R Z5397 u20 20) u84 84),Z2017,Z2017⟩,⟨Z2742,Z6666,Z2742,Z2742⟩⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,⟨Z1347,Z4984,Z1347,Z1347⟩,⟨Z2178,Z5742,Z2178,Z2178⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7144 u30 30) u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z618,(R (R Z4272 u20 20) u84 84),Z618,Z618⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5125 u78 78) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2326 109),Z6018,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7563 u64 64),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z7650,(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4448,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5160 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6138,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R (R Z7786 u30 30) u64 64),(R u1 Z195 1)⟩,⟨Z1095,Z4742,Z1095,Z1095⟩,⟨Z1889,Z5298,Z1889,Z1889⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3825,Z356,Z356⟩,⟨(R u56 Z1216 56),Z4884,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2053,(R Z5598 u96 96),Z2053,Z2053⟩,⟨Z2827,Z6846,Z2827,Z2827⟩⟩,⟨⟨Z505,Z4120,Z505,Z505⟩,⟨(R u91 Z1397 91),(R Z5027 u126 126),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2228 107),(R (R Z5777 u96 96) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7261 u30 30),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,(R Z7684 u64 64),(R u1 Z44 1)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z4555 u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1771,(R Z5186 u78 78),Z1771,Z1771⟩,⟨(R u80 Z2481 80),Z6222,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨Z260,Z3637,(R Z7829 u64 64),Z260⟩,⟨Z1127,(R Z4767 u78 78),Z1127,Z1127⟩,⟨Z1961,(R (R Z5343 u20 20) u84 84),Z1961,Z1961⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6578 u30 30),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨(R u91 Z1292 91),(R Z4916 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u56 Z2069 56),(R Z5623 u126 126),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2859 56),(R Z6945 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4162 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1466,(R Z5064 u78 78),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5809 u126 126),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3179 u64 64),(R Z7425 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7733 u30 30),(R u1 Z100 1)⟩,⟨Z908,Z4592,Z908,Z908⟩,⟨(R u43 Z1802 43),(R Z5237 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2510 113),(R Z6348 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3684,Z289,Z289⟩,⟨Z1143,(R (R Z4793 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1985,(R (R (R Z5375 u20 20) u84 84) u96 96),Z1985,Z1985⟩,⟨(R u113 Z2712 113),Z6618,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z398,Z3886,Z398,Z398⟩,⟨Z1335,(R (R Z4943 u20 20) u84 84),Z1335,Z1335⟩,⟨(R Z2101 u120 120),(R Z5712 u96 96),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2956,(R Z7000 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u80 Z596 80),Z4231,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1507,(R (R (R (R Z5086 u20 20) u78 78) u84 84) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z5923,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3242,(R Z7467 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3521,(R Z7767 u64 64),(R Z165 u20 20)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4675,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1863,(R Z5270 u96 96),Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z330,Z3758,Z330,Z330⟩,⟨(R u87 Z1186 87),(R Z4857 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2022,(R (R Z5403 u20 20) u84 84),Z2022,Z2022⟩,⟨(R u56 Z2750 56),(R Z6685 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z470,(R Z4050 u78 78),Z470,Z470⟩,⟨Z1351,(R Z5002 u96 96),Z1351,Z1351⟩,⟨Z2203,(R Z5753 u96 96),Z2203,Z2203⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7193 u30 30),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4284 u20 20) u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1582,(R Z5140 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R Z7577 u64 64),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41101 ok41101)
