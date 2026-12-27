import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s13783 : Store4 := (node (node (node (node (node (lf 57349) (lf 135252212498582) (lf 16980484301) (lf 113263388508236)) (node (lf 11476770955) (lf 114912724033677) (lf 9298276040562678857908) (lf 1080987068757049440)) (node (lf 303139) (lf 1810635) (lf 3359035) (lf 303139)) (node (lf 846773498378748044) (lf 15638241477) (lf 123158389833824) (lf 846773498378748044))) (node (node (lf 1597587) (lf 581699) (lf 62129856946225) (lf 12886392860)) (node (lf 113260302033030) (lf 1712209) (lf 16712122612) (lf 1098981673104474132)) (node (lf 1035927981128999074) (lf 8389369933) (lf 3408225) (lf 1035927981128999074)) (node (lf 2886000655) (lf 16577781927) (lf 1490972) (lf 2886000655))) (node (node (lf 13221601413) (lf 13893165191) (lf 132507057856689) (lf 1117015863494377568)) (node (lf 1499287) (lf 1080987069898653896) (lf 1139548161054572732) (lf 114360350015526)) (node (lf 31338833158153) (lf 1585320401457348688) (lf 3162479) (lf 31338833158153)) (node (lf 11289920812058490978322) (lf 136905372803273) (lf 16912728188) (lf 11289920812058490978322))) (node (node (lf 1188972292462395396) (lf 128106595131529) (lf 68727329169461) (lf 109964049170504)) (node (lf 237595) (lf 974919) (lf 3277077) (lf 16376103028)) (node (lf 128104984289417) (lf 1892515) (lf 3539325) (lf 128104984289417)) (node (lf 103915996995749) (lf 15906726059) (lf 16912924796) (lf 103915996995749)))) (node (node (node (lf 1138821) (lf 417835) (lf 140203907735783) (lf 136353669906516)) (node (lf 1206980094170578948) (lf 8707854109071898132676) (lf 16712130743) (lf 139654621298808)) (node (lf 1368227) (lf 2056403) (lf 3227973) (lf 1368227)) (node (lf 1062952877562298508) (lf 16443547845) (lf 100067639058484) (lf 1062952877562298508))) (node (node (lf 2483101701) (lf 1613893) (lf 62129722499121) (lf 139654083772444)) (node (lf 7748434236364146507923) (lf 62127843434569) (lf 2056315) (lf 1540256)) (node (lf 1384489) (lf 14832804045) (lf 3514795) (lf 1384489)) (node (lf 7449436175) (lf 66528037642281) (lf 13825064988) (lf 7449436175))) (node (node (lf 1105927) (lf 44535120437257) (lf 1085498367919587504) (lf 139654889455740)) (node (lf 12282224791) (lf 1990867) (lf 1148555360443678942) (lf 12617859114)) (node (lf 57728186064937) (lf 843877) (lf 3457393) (lf 57728186064937)) (node (lf 1089971177462849698) (lf 9150666052579048063176) (lf 123156577386536) (lf 1089971177462849698))) (node (node (lf 1188989886728839172) (lf 1044949476249747592) (lf 136905641205973) (lf 138551351492732)) (node (lf 1279072873654468628) (lf 2023575) (lf 3522845) (lf 1279072873654468628)) (node (lf 1400875) (lf 1990819) (lf 13087703092) (lf 1400875)) (node (lf 134702322573461) (lf 1941613) (lf 13825998926) (lf 134702322573461)))) (node (node (node (lf 1138823) (lf 16980091061) (lf 140203773452495) (lf 17047486560)) (node (lf 1207006483456303108) (lf 8707854109071898083468) (lf 17114783927) (lf 1540191)) (node (lf 10773348921001831055364) (lf 2056347) (lf 3391821) (lf 10773348921001831055364)) (node (lf 3288686607) (lf 7449944167) (lf 123157517459552) (lf 3288686607))) (node (node (lf 2483200005) (lf 117111747322053) (lf 13577312605488242360368) (lf 1135006072748081204)) (node (lf 12147925139) (lf 62128917192781) (lf 17114816755) (lf 846770199440212004)) (node (lf 57727112241189) (lf 778319) (lf 3228009) (lf 57727112241189)) (node (lf 1450033) (lf 108807751488355205487591464) (lf 2080796) (lf 1450033))) (node (node (lf 9597689991) (lf 99135164195684672269221896) (lf 16443662515) (lf 1080969474960392232)) (node (lf 10805764233) (lf 102762974726248130400632900) (lf 3350935) (lf 12617924658)) (node (lf 92919941079177) (lf 1892581) (lf 3449251) (lf 92919941079177)) (node (lf 31339638579237) (lf 9150666052579047833768) (lf 12886376500) (lf 31339638579237))) (node (node (lf 13490004101) (lf 1679437) (lf 139104664461493) (lf 1080973874617516104)) (node (lf 999887088878043286) (lf 8120901717) (lf 3260709) (lf 999887088878043286)) (node (lf 15906250923) (lf 7047258149) (lf 14228414548) (lf 15906250923)) (node (lf 1098981675319574692) (lf 13429788193594314358860) (lf 16644571256) (lf 1098981675319574692)))) (node (node (node (lf 1204363) (lf 12953551008) (lf 1144046262788341966) (lf 123155906297884)) (node (lf 113810124955783) (lf 131405666967695) (lf 13872496543863466164312) (lf 12617629710)) (node (lf 8412526037914533249156) (lf 8389402717) (lf 3490133) (lf 8412526037914533249156)) (node (lf 401423) (lf 15638257863) (lf 138551552901244) (lf 401423))) (node (node (lf 11074084997) (lf 8412670170696942895236) (lf 132507192074449) (lf 136351656951928)) (node (lf 14295670933) (lf 8855446076609906966728) (lf 1711436586065690716) (lf 846770199574429734)) (node (lf 57728185999399) (lf 1826975) (lf 3195245) (lf 57728185999399)) (node (lf 16174686377) (lf 136904835915945) (lf 14228373588) (lf 16174686377))) (node (node (lf 13355835527) (lf 114912455614601) (lf 68727597867123) (lf 1008911881727639604)) (node (lf 10067542152) (lf 990909030104334484) (lf 3195149) (lf 13960183888)) (node (lf 128104447402121) (lf 1876131) (lf 3391869) (lf 128104447402121)) (node (lf 31339638464533) (lf 8255283307) (lf 1573046) (lf 31339638464533))) (node (node (lf 1006739467) (lf 59928820162573) (lf 9298276040563618513076) (lf 1008922877649223764)) (node (lf 15100813471) (lf 1007691) (lf 3211569) (lf 15100813471)) (node (lf 11879620749) (lf 7852564517) (lf 13087522844) (lf 11879620749)) (node (lf 100617260679318) (lf 139104396091597) (lf 113263120072776) (lf 100617260679318))))) (node (node (node (node (lf 90119) (lf 66524279119913) (lf 1957999) (lf 131955086458956)) (node (lf 10403045515) (lf 130306960662733) (lf 16712130803) (lf 1117015865776078944)) (node (lf 319523) (lf 2056413) (lf 3350935) (lf 319523)) (node (lf 1062952877965000868) (lf 15638241445) (lf 100066833752104) (lf 1062952877965000868))) (node (node (lf 7158066364012550996100) (lf 1614019) (lf 62129856913457) (lf 136352327729180)) (node (lf 1812111379) (lf 44535523156041) (lf 136905708437736) (lf 12617678868)) (node (lf 1035920284480454790) (lf 8389369885) (lf 3440993) (lf 1035920284480454790)) (node (lf 7449436199) (lf 15503777959) (lf 1572892) (lf 7449436199))) (node (node (lf 11074183301) (lf 8486430125394151096454) (lf 132507057660081) (lf 139653010407520)) (node (lf 10671546515) (lf 696403) (lf 1139548160517701820) (lf 8560090984400371990570)) (node (lf 57728185999397) (lf 1013431976714698912) (lf 3285391) (lf 57728185999397)) (node (lf 100617462112403) (lf 136905372803241) (lf 2080926) (lf 100617462112403))) (node (node (lf 9740205152082650513412) (lf 128107132035209) (lf 136905641320661) (lf 116561118937172)) (node (lf 10671579283) (lf 2023635) (lf 3391773) (lf 10671579283)) (node (lf 1044931881915957412) (lf 1990891) (lf 3383707) (lf 1044931881915957412)) (node (lf 103915996995733) (lf 16846282987) (lf 2080950) (lf 103915996995733)))) (node (node (node (lf 1204357) (lf 1414197356559417370) (lf 132507192058063) (lf 131956428636256)) (node (lf 9887797112474035109892) (lf 8707800064226900869260) (lf 17114783987) (lf 139654889734268)) (node (lf 1400995) (lf 1728667) (lf 3293509) (lf 1400995)) (node (lf 1062952877964951692) (lf 16443547813) (lf 107214598996020) (lf 1062952877964951692))) (node (node (lf 4630585349) (lf 46734412161093) (lf 62129454063665) (lf 139654620708892)) (node (lf 1220629) (lf 62128917192783) (lf 1024123) (lf 16375873652)) (node (lf 26940786663461) (lf 16980353237) (lf 3539297) (lf 26940786663461)) (node (lf 319503) (lf 66527500509225) (lf 15033171996) (lf 319503))) (node (node (lf 1006706695) (lf 57729259970569) (lf 1085498367919390896) (lf 105565331456040)) (node (lf 12282159239) (lf 1728659) (lf 140204511772894) (lf 114360618450986)) (node (lf 57727649128457) (lf 942181) (lf 3482023) (lf 57727649128457)) (node (lf 1089970077883973778) (lf 9150666052579048063144) (lf 131952670539816) (lf 1089970077883973778))) (node (node (lf 11342520455) (lf 1044949476249731208) (lf 136905641205941) (lf 1117015865104990304)) (node (lf 1279072873654468620) (lf 1108007568218308758) (lf 3178789) (lf 1279072873654468620)) (node (lf 128654337392778) (lf 8929278100447367282850) (lf 1491107) (lf 128654337392778)) (node (lf 134702859460757) (lf 68727060930637) (lf 14228652116) (lf 134702859460757)))) (node (node (node (lf 1204359) (lf 138551351550132) (lf 1144046262788374758) (lf 138555109113976)) (node (lf 112159649513604) (lf 1695823) (lf 16577781943) (lf 1827004)) (node (lf 12148088997) (lf 9224371956932425629850) (lf 3359055) (lf 12148088997)) (node (lf 7449485355) (lf 7047274535) (lf 123158390030432) (lf 7449485355))) (node (node (lf 4630814725) (lf 117111747289221) (lf 132507192107241) (lf 12886392990)) (node (lf 14295408787) (lf 62128917192777) (lf 17114816747) (lf 103365099323428)) (node (lf 31339370061863) (lf 1843423) (lf 3309929) (lf 31339370061863)) (node (lf 7583703081) (lf 108807751488355205353373736) (lf 12080889908) (lf 7583703081))) (node (node (lf 11208302727) (lf 99135754527527676485861384) (lf 16577880243) (lf 139650863005736)) (node (lf 10805747849) (lf 102762974726248130400632852) (lf 3211529) (lf 134153036005432)) (node (lf 128104447402149) (lf 1925349) (lf 3187075) (lf 128104447402149)) (node (lf 31339638579221) (lf 9150666052578913616040) (lf 123157382692916) (lf 31339638579221))) (node (node (lf 13490266249) (lf 59928551710733) (lf 139104664330421) (lf 1117002671636545608)) (node (lf 999887088878010510) (lf 6510288969) (lf 3309861) (lf 999887088878010510)) (node (lf 11476967565) (lf 7852630117) (lf 14228676692) (lf 11476967565)) (node (lf 1098981675319574676) (lf 139104396091627) (lf 16913006716) (lf 1098981675319574676)))) (node (node (node (lf 1335435) (lf 12953452704) (lf 1974385) (lf 136350046027804)) (node (lf 86871016292486) (lf 131405532684431) (lf 13872496543863466164280) (lf 114358739402766)) (node (lf 10847144904496058220550) (lf 6510321693) (lf 3359067) (lf 10847144904496058220550)) (node (lf 909361) (lf 15638257831) (lf 1294364) (lf 909361))) (node (node (lf 13221568645) (lf 8412670172895966150788) (lf 132507192074417) (lf 136352328040568)) (node (lf 954862087049461892) (lf 1008921229322191048) (lf 139104664527069) (lf 846774597621006374)) (node (lf 31339370061861) (lf 1843297) (lf 3244397) (lf 31339370061861)) (node (lf 16174817457) (lf 136905372803301) (lf 15033679968) (lf 16174817457))) (node (node (lf 11208417415) (lf 128106595147913) (lf 68727597867093) (lf 1116998272784728116)) (node (lf 10738647176) (lf 1098999269653364884) (lf 3244301) (lf 15570796648)) (node (lf 97318121808009) (lf 1925351) (lf 3416479) (lf 97318121808009)) (node (lf 64325255864357) (lf 7315742795) (lf 15033876576) (lf 64325255864357))) (node (node (lf 2885787659) (lf 59928551661581) (lf 9298276040563618382004) (lf 1117009268706312276)) (node (lf 123708011454623) (lf 1007643) (lf 3244337) (lf 123708011454623)) (node (lf 15906250917) (lf 6778560549) (lf 12215148702) (lf 15906250917)) (node (lf 135252212596902) (lf 16980517101) (lf 131954818023496) (lf 135252212596902))))) (node (node (node (node (lf 155655) (lf 171527639564328) (lf 13503521126143666995278) (lf 136353133035596)) (node (lf 11476787339) (lf 130306155323533) (lf 17114800375) (lf 1117024661869101168)) (node (lf 417827) (lf 1810587) (lf 3547567) (lf 417827)) (node (lf 1062946280492531852) (lf 16443613413) (lf 107214598897704) (lf 1062946280492531852))) (node (node (lf 872488965) (lf 1630403) (lf 62129722695761) (lf 918844280247222300)) (node (lf 10403094675) (lf 53331750412365) (lf 16712122600) (lf 11946688562)) (node (lf 8486322021408760414342) (lf 15101305045) (lf 3473761) (lf 8486322021408760414342)) (node (lf 352271) (lf 1908841) (lf 13422362652) (lf 352271))) (node (node (lf 13221666949) (lf 1646665) (lf 132506789224625) (lf 1117024659587399792)) (node (lf 12282159251) (lf 1745107) (lf 9335178535360133824700) (lf 103365501976618)) (node (lf 57727112224777) (lf 123709958095008) (lf 3375473) (lf 57727112224777)) (node (lf 133602945179827) (lf 132506789159081) (lf 12215189544) (lf 133602945179827))) (node (node (lf 9740205152082650513412) (lf 1044949476249747652) (lf 136905641320629) (lf 123158188703840)) (node (lf 10671579275) (lf 2023623) (lf 3440925) (lf 10671579275)) (node (lf 1044928033423917192) (lf 1925315) (lf 1335454) (lf 1044928033423917192)) (node (lf 134702859460787) (lf 16040943819) (lf 13423345736) (lf 134702859460787)))) (node (node (node (lf 1335429) (lf 12953559221) (lf 140203907735759) (lf 136354475212896)) (node (lf 1207006482449645572) (lf 8707854109071898132620) (lf 16577880247) (lf 1540179)) (node (lf 1466531) (lf 2056395) (lf 3342661) (lf 1466531)) (node (lf 3288686631) (lf 15369543845) (lf 12886392995) (lf 3288686631))) (node (node (lf 2483134469) (lf 97926681079912863791333380) (lf 13577312605488510992464) (lf 139649252311080)) (node (lf 46732801187861) (lf 53331750395977) (lf 17114833147) (lf 6567788577942053109796)) (node (lf 31338833174565) (lf 16980353229) (lf 3162467) (lf 31338833174565)) (node (lf 909351) (lf 108807751488355205487820840) (lf 16107044892) (lf 909351))) (node (node (lf 2617319431) (lf 57729796874249) (lf 1085497268139327664) (lf 900825489865244712)) (node (lf 10805764245) (lf 1744981) (lf 140204511707358) (lf 1098981674983522352)) (node (lf 57728185999369) (lf 876647) (lf 3252619) (lf 57728185999369)) (node (lf 1089971177395601554) (lf 8855486620552901755048) (lf 136350717116456) (lf 1089971177395601554))) (node (node (lf 13490004103) (lf 13893214411) (lf 136905641074869) (lf 139653010604128)) (node (lf 88521357615247) (lf 6510288981) (lf 3195173) (lf 88521357615247)) (node (lf 11879669925) (lf 7315726437) (lf 1573027) (lf 11879669925)) (node (lf 134702322458773) (lf 13429788193594314408036) (lf 15033958496) (lf 134702322458773)))) (node (node (node (lf 1335431) (lf 106115489988768) (lf 1080995317913796814) (lf 17047715964)) (node (lf 1171471) (lf 100949364644900102929465358) (lf 2039929) (lf 12617580552)) (node (lf 12148056197) (lf 6510321749) (lf 3391829) (lf 12148056197)) (node (lf 3288653839) (lf 16040927463) (lf 136352328081528) (lf 3288653839))) (node (node (lf 9463472261) (lf 8412670172896167502018) (lf 132507192107217) (lf 112162401140812)) (node (lf 12147925125) (lf 114912858317001) (lf 2072701) (lf 1098981674178215972)) (node (lf 26940786663433) (lf 1827023) (lf 3342697) (lf 26940786663433)) (node (lf 167133284016168) (lf 136905372803303) (lf 1491102) (lf 167133284016168))) (node (node (lf 13355786375) (lf 110514274869385) (lf 16846315699) (lf 8855446054063609479208)) (node (lf 87970997764232) (lf 134704470204565) (lf 3227913) (lf 1540152)) (node (lf 97318121824393) (lf 1990885) (lf 3219847) (lf 97318121824393)) (node (lf 64325255864371) (lf 1925227) (lf 136351522422836) (lf 64325255864371))) (node (node (lf 900812293645844612) (lf 59928820162629) (lf 134705544077493) (lf 139651400073288)) (node (lf 999886538786652302) (lf 8120967257) (lf 3326245) (lf 999886538786652302)) (node (lf 15906201765) (lf 7315693637) (lf 16644333688) (lf 15906201765)) (node (lf 1098977826827436180) (lf 16980484331) (lf 2080960) (lf 1098977826827436180)))) (node (node (node (lf 1597579) (lf 106115489988768) (lf 62129856946281) (lf 918826688060915740)) (node (lf 113259295359110) (lf 8781650092566125297862) (lf 13872496542763149099064) (lf 846766899831537684)) (node (lf 127005875314855) (lf 8389369941) (lf 3318163) (lf 127005875314855)) (node (lf 7449485327) (lf 16040911047) (lf 11274616860) (lf 7449485327))) (node (node (lf 10000375941) (lf 13893181639) (lf 132507191877809) (lf 17047224478)) (node (lf 1302679) (lf 1080987069898670284) (lf 1139548161054703836) (lf 8560090982201348735014)) (node (lf 26940786647049) (lf 12986944728738600517712) (lf 3309933) (lf 26940786647049)) (node (lf 131954281685160) (lf 136904835899593) (lf 16107421808) (lf 131954281685160))) (node (node (lf 13356032135) (lf 128107132035269) (lf 68727597867061) (lf 1135012671294242868)) (node (lf 10738630792) (lf 1098995421161226388) (lf 3293453) (lf 15839232108)) (node (lf 128104984289445) (lf 1990887) (lf 3441021) (lf 128104984289445)) (node (lf 64325255864341) (lf 7315742763) (lf 16107618416) (lf 64325255864341))) (node (node (lf 2885804043) (lf 100344827939109294114947140) (lf 9150688575524852891828) (lf 1135023667215827028)) (node (lf 15101075617) (lf 104576584825608356753915930) (lf 3227955) (lf 15101075617)) (node (lf 15906250893) (lf 15906709733) (lf 13087719582) (lf 15906250893)) (node (lf 135252212596886) (lf 16980484325) (lf 136352864600136) (lf 135252212596886))))) (node (node (node (node (lf 1106053) (lf 171531867463720) (lf 140203907735787) (lf 131955220676686)) (node (lf 1155085) (lf 130305886822541) (lf 16712130791) (lf 1135043458425127032)) (node (lf 1351843) (lf 2056415) (lf 3178821) (lf 1351843)) (node (lf 1062952877965000844) (lf 15906676933) (lf 107215269986344) (lf 1062952877965000844))) (node (node (lf 1409359877) (lf 1663171) (lf 62129722695729) (lf 1080976068271767580)) (node (lf 12013707411) (lf 62127843434573) (lf 16712106216) (lf 1310776)) (node (lf 1035927981061849222) (lf 16980386013) (lf 3490145) (lf 1035927981061849222)) (node (lf 909355) (lf 66528037642313) (lf 13690830876) (lf 909355))) (node (node (lf 13221798021) (lf 57729796874309) (lf 1085498367919587536) (lf 139654621020280)) (node (lf 10671546503) (lf 1728707) (lf 1139544861982818492) (lf 1044938479052324906)) (node (lf 31339370061833) (lf 123709957996704) (lf 3408241) (lf 31339370061833)) (node (lf 819754100241744018) (lf 136904835670185) (lf 12886278184) (lf 819754100241744018))) (node (node (lf 1188989886728839174) (lf 936859236700815496) (lf 139104933028053) (lf 136352328237176)) (node (lf 86871821664394) (lf 1630359) (lf 3490077) (lf 86871821664394)) (node (lf 1044931881915941000) (lf 1990851) (lf 1597598) (lf 1044931881915941000)) (node (lf 134702322573477) (lf 16040943787) (lf 13691781196) (lf 134702322573477)))) (node (node (node (lf 1597573) (lf 16980123837) (lf 140203773485263) (lf 138553498501216)) (node (lf 9887797112474035109892) (lf 8707854107422429315212) (lf 17114783975) (lf 1728700)) (node (lf 10773132748219717271556) (lf 1663131) (lf 3424585) (lf 10773132748219717271556)) (node (lf 401451) (lf 1892455) (lf 13087801526) (lf 401451))) (node (node (lf 4630618117) (lf 97926681115943859833552900) (lf 13577312605488510795824) (lf 1116991674238566452)) (node (lf 10182836931262867980292) (lf 62127843418185) (lf 16980599019) (lf 6567806592340562624548)) (node (lf 22542605918217) (lf 794719) (lf 3211625) (lf 22542605918217)) (node (lf 7449403407) (lf 108807456308923179341512744) (lf 16912449564) (lf 7449403407))) (node (node (lf 2617368583) (lf 99135754527527676485877828) (lf 16846332147) (lf 1008911880922333224)) (node (lf 10134659209) (lf 64327135043605) (lf 140204243271902) (lf 12617908272)) (node (lf 97318121824421) (lf 106994141370981130044981282) (lf 3424633) (lf 97318121824421)) (node (lf 1482805) (lf 9150634525732254580904) (lf 12215287860) (lf 1482805))) (node (node (lf 11342520453) (lf 13893197963) (lf 139104664461525) (lf 918844288031883336)) (node (lf 8191075032088930599054) (lf 5973385289) (lf 3227941) (lf 8191075032088930599054)) (node (lf 11879669901) (lf 7047258181) (lf 1597632) (lf 11879669901)) (node (lf 846776247694688404) (lf 13429734148749317144652) (lf 16107700336) (lf 846776247694688404)))) (node (node (node (lf 1597575) (lf 12953551024) (lf 1144046262788374734) (lf 98966650126364)) (node (lf 113810124955787) (lf 131405666967751) (lf 66528306077753) (lf 12617613324)) (node (lf 15369412773) (lf 6510321741) (lf 3424597) (lf 15369412773)) (node (lf 7449485351) (lf 16577798375) (lf 136352529645688) (lf 7449485351))) (node (node (lf 10000343173) (lf 8412634141899923931268) (lf 132507192107185) (lf 123157517418592)) (node (lf 14295408773) (lf 132505178595529) (lf 1711436586065756252) (lf 12617809956)) (node (lf 31338833174537) (lf 2089183) (lf 3178861) (lf 31338833174537)) (node (lf 12953460905) (lf 136904835915977) (lf 1573022) (lf 12953460905))) (node (node (lf 11208351879) (lf 128107132035271) (lf 2007157) (lf 954868686199095348)) (node (lf 10738647188) (lf 1098999269653364932) (lf 3293449) (lf 13154877508)) (node (lf 128104984289447) (lf 1876163) (lf 3375485) (lf 128104984289447)) (node (lf 64324987412517) (lf 7449976939) (lf 138550545711156) (lf 64324987412517))) (node (node (lf 1138699) (lf 44535388872717) (lf 9298276040563618513108) (lf 1117004870659801164)) (node (lf 12953329823) (lf 8120901705) (lf 3162407) (lf 12953329823)) (node (lf 15906201741) (lf 7315693605) (lf 10940039196) (lf 15906201741)) (node (lf 1098981675319459988) (lf 15906726093) (lf 112163608428616) (lf 1098981675319459988)))) (node (node (node (lf 1335443) (lf 565315) (lf 62129856946257) (lf 1080956277062172700)) (node (lf 113260302033034) (lf 8191291231262545068174) (lf 136905708437736) (lf 103364025581588)) (node (lf 819747502366670982) (lf 6241820701) (lf 3375457) (lf 819747502366670982)) (node (lf 352295) (lf 16040911015) (lf 12080021532) (lf 352295))) (node (node (lf 11074117765) (lf 15503794375) (lf 132507057856721) (lf 1008922875367522388)) (node (lf 1237127) (lf 1080987069898670280) (lf 1139548161054703804) (lf 12617826342)) (node (lf 57727649128485) (lf 1585320401457348696) (lf 3342701) (lf 57727649128485)) (node (lf 1466419) (lf 136904835899561) (lf 16644292728) (lf 1466419))) (node (node (lf 1122313) (lf 114912455598217) (lf 66528305913909) (lf 139650863104052)) (node (lf 1269787) (lf 974937) (lf 3326221) (lf 15973449838)) (node (lf 128104447385737) (lf 1892547) (lf 3506557) (lf 128104447385737)) (node (lf 64324987297813) (lf 16040960235) (lf 16644489336) (lf 64324987297813))) (node (node (lf 9597722763) (lf 130306155323589) (lf 9298262528114529304756) (lf 139652205379668)) (node (lf 123158188531870) (lf 1810643) (lf 3277113) (lf 123158188531870)) (node (lf 15906152589) (lf 16443580645) (lf 123156242350176) (lf 15906152589)) (node (lf 1107986125593821334) (lf 15906676941) (lf 17047289928) (lf 1107986125593821334))))))
set_option maxRecDepth 524288 in
private def p13783 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13d2207c411081e0daa3b6c387046d1d6e072809701dd119e12182ea889f113c23c43bb817e01d214ec32b08ce0eea127c23d053908a6194873305b2115c114824e8a4f157c293833080d701ac05f80d88ea70ba406b4741871208e2385c3c30949049e02b81268e0f121425246ef890a13221dfc3bf06d5158e03980d88ab70ba406d4555808208da2a9c2e901e11546064870a851f0c34147454f8922132229ac03b006a0a2a296c3d706da0ebc1f7852d0a5d145622b875a85a308ac1684481819614d2168c31508b61b9428a82d088f70e2411b435589020d5423d40a9818602a224cc49109950b861c08236849f1264170824e84fb09f417cc2f90971153627984dd0121150e01b803b05b11506065853980aa0baa29ac0c500450f9623183e489cb0c7c272452981921c1a257c0c90e810fb619c86ee82230dec0884341865e12ba116c36d07d9087e10f822c845f087c11742d185860b42198c32f06810a561988294821f040408744e78a52139a26ac54d09a913b62aa84ec8a5b155429c451d8aa2153a288c55b0a210bf62b182fc8a03158c28045038a0614d2286c5030a19135e28e84d689ff150c27f44e18a8613821a7c553069d146e2a98540869f14b41a742fd8a360bf208dc3930207040c08d433d865e0cf216bc32905ad1c2605e80f0838f04340e3439d82120e721e9c10b07a50a9e1c582a68dcf0e7c3784419821a1b9a19ac10b083104660838118846b088c11a4239844608e2054c2cb015104960848124824f042409341238212048a090c1090241047e084811e85b30b1416c42dd858a0b7211bc223046d0a7e19a829e868f0ccc1a34243844a090a0b5c10b02d50a7619a829c89930cdc26444cd866e13320e5c10d0395073608681cc839304340e446fd8182036a079c33901e503be19c80ee81e30ce407844cb866e132a267c337099d129e25687088907042437e43fd86720ff21ddc4a1094e1d4c24183ba81eb0ce407a476b847e0baa3b4c4ad0e051ace19a823d05d5077e0ee81df0d65145e23085168a130c8c395433f86460cbc271833e898f0fbc263850889c714842ad84e30e5b0c8c396476388c21d8a28bc2c30646145a3b3c5190abd1d961c183cc8a2f12dc056851688cb121425084a508ca1c623b1c32309c91d86197833e8ebf116c38dc4ab0e351d7605c87168eb702ac398452b8156035a287c5510a1d1416295872d09d3141427444fd8a9a13f23acc48909491d5e290855b09c603aa381c3390e051d561ef87428e7f041c0f844e5815a1392239c4570e7d0b6e23982da8e7f0b1439f45198a521462289c5630a251c161938345866603e41a242d385860bc4056845f063e0b4a16bc2c505ad152e16287048a93152c2a44753890e0ed424f42db858a0cac16d475188ba1c6a0fdc0ad063e117c27241f983f20ba40fd474f8956117425b474d892212f619b84bc8e9702ac07447498586116c16947478532027a3a2c0ab0e591c6e19782f506321c6a3a1c48b091e0daa25ec4ad099512be17a831b067d0b6e05c82da87e70e6c1e643bb87760dac1f984af09791d0619c870700a203ca383c3390e521c1c07180228e7f0cac16d473d890e120c1b5473b890a128239cc33701e20c4426547378532105239ac4b309620daa399c2c506520b6a398c2c505b50b5e11882d68e5f0b1416b45278a52149a0e3c0a7038d1cb607080e88e330eec38c453f872a0df429f41d183a21b52272c2c309c91566290855b0ab21cae25584b6880f101c204836a8e530ce406480f08e4f0ccc39343c1878212921fcc32d07f2130a393c32506891c4619987108e4b08f413447238ab6156228bc55d0a2e0b4a390c5210dc9145e2a8851689cb0b4c28b855109ca03a238fc0f70e3b02f406b471b896e0cfc376c6ed0ab11c662428337076a0dac259840709911c5e06080d687cb0b1423483e506d51c5624484a08e27156c2714711864e0d12387c2e909411c36060870b892207f2384c337090a132a154c33305511c1e07280f0822300cc0884705865208c416c43a187460e8417547038922132a380c37d079507a608681e88dff0e2423c46fd8736055c1ce42af872a104a0f4c0a703d20aba285c51d0a151bee14d84ea87db10741f646f980f6023a1f6c3d707d9182603c80888c0f0dfc1e6453f88660f32298c54d0a6113662aa84d8898f153429d428d861a0a3225fc4bf0606131a11dc223047513de02e82ea89a30e541e6439d80ae048a180c4d10a7d0a6e2a984f68523041c023838d02310166112805905360e7412141c18446011c1c68236820b088c023838d04710016082800503810a2e14883010515180629e84dd8a3a13722fcc4db0bab153428444ef8a760d0e2a684ee855f11440e542a9864a0d0a050c3870979027e04f801101410a9e22881e708f90a8e15382a9055e0a8c30342a7855217ec15385f887c3175430484610c250aa63008603055217da1e9c08507c205aa1e8c3d306a20f4237bc3330deb0b1417546f386660d12378c3e708291bbe1fe80f501ca008a1f2c3e507c60c4a28ac5210767156c28a43b187660d241d846ed8ab61482375c0b901b11ba619a823d04da0ad414f46e788aa072a20cc3e702d5105e20c835b082d0ff606180e301e90fd61fa83fd06d51b9619782ed062a0cfa371c1010221) (ReplayFast.packedGroup 6 0x8cc16c424f84da0ad41274239895a0fe2022c04504711abe16c847b0e6115763a58730881f103c26443ab874e0eac328444f8c020fba1c2c2f506410c3618e86ae8513157428e820284630c3418182d70462113c1c2828886430c643b042df85b21bfc398427d864209f2101c20305bd19361d483a70c991b16249876a8d870cdc06084910dea095406c44d38182036223cc0c10ac50b7e1d482de86d31364269435f88b612da1acc35906d211e21abc35706be0f2a1e4c48f01b50d861ac83610212041c1e481628d83014404d4235840207e424681ca843b06dc10e4019803208d2021c04302311af608981f68d77029c0e5448189020baa35cc10702160602170c25d05c11abe178874886c70d4c1b18476818b07e410080c5039519f624884ce8cbb0fa40c34657871604622fdc05300e9154e1c2878283df041c0f7449d855a17ea06ac54301a9117e22f845d08b6195a22fc65d08be19f2163c225058e0baa24dc10d021207fa034c051006a01d2033c067000201a216fc49b05be12721f5c32107d50b4617982d085cb083408a41dd83ba0b9222ac3370d5d08e61c4823881cf02f4073411182020442229c45306c60d7420a8455099103ee07d855283c306fc1058169030e07840c241cd8182073217dc2f105f51ad607e87268d63030403986ea85f71d8c17d85168d5f0b1c112848505d51ab6111836706ae0b6439780b908f11a6e19b82c7044a0efe24883be8b0b0c543ab830e8b070b1c1128489077f030417542d58192080211cc2d504710ee61dc83be87c70e541f1836a8ad712143b944ef87360482261c4d709e513061318074897f0e7c09044bd87ae0fba25dc03700e9123e0298122823f014c08f448b80a611f61cd812288e31df4044446f89ba0222211c04b00c1101e0aa83f780a60e7c09143f5809a040a1a6c24d075d0d26211832d87220eba193c3f706d5029623680a4861f0bb43ba42e9873e0e72087c02d021d0b960ec86b485c700bc10f85f901150af601486e2853f017402b829e85470ddc113824189de0fba11dc39106e21e2c113423787be0e7c21a8736844f00b4371420984be07020f8c349069a0fba0e6c0fd01ad049601a830e822f09841c0803b0471029605c8733022e0b72041c0a50106008a08bc4890182007e25180d9001700ec1c08261046d002625e848b041e007c005802100121d340e686d0803f083c25e848f095a1334253801f022e1d5421d8216803f007c08bc10b020e003400d820f036e060c0c084010125007e1078009021604340838109022e007c357819f0d59045e3a68582803f007c084810d02621aea00fc10b021a042400f4019870e0e2425f400b841e12f4247848b00160fd400c401f8d86067c35e4019897e11c410780090e9a0904368400b8012083c25e848b095a1334253874d0e860f7c1f384c3097e0cac19681170da2073400c800b003d045e15386d081db03b4041809a8013083c25680090986045c0b88216822f1d3425e848b091e083c25680090986045408b84a707f61c0417482090d72130c11386b10262160c2c283f4822f0424092801707e904560db8216801300240df820f097a123c24582e5095a1334253832b064e0cb417181f10226045408b823b08de101c2078755057a099415186d888df00240f88113041e12f424784a70e9a005c0928217037605b43aa822704121ae436281390b090ba60bd821683e300240df820f05d212ec0f842e9841e06fc00484bd095a133425f847105d21e441f38189007a07ba174c20f095a133417483138306062c1f3877085d3002410784bf08e206fc17184ad099a12f40db81bb05d206241f38335003a1d0a174c74d097a123c09084a7041e1d5400484bf08e20cb4195823b064e122c17284ad099a05bc049801d00fe103c15e826505460af436586c103421a6a171c32d00360034083810b0e7e12ec00fc0930311002610784bd0916129c3a6801f065600241ac847d0b12041c0df81d68013083c00482090d91089e10486c681cf03dc0784009895a133425e82e9066a0044004801d010a0fb4050c74d0b69007e10784bd095a133426183df094e1304050801f05c60cdc2b5846f003a089c18980e70eef03dc10c456b8e9a15aa388c0fd0e211d563bb83ca88df083c25e84ad099a129c26084c30eaa0286195846f01421cba272c0e109c907ee17881fa803f007c01087428f2300340078742824f0e7c093478f8efa1b8a1fec31706790d96020830f80fe024a173c44d05321122137c35f06ca1052120c1c908aa114c26540c787fa031c07a83ed061e090414f40c785ce031c14f826f00451e3603f809c8f170ebc28184f48f13021419a40c381c6030c07847878822087a054c0e3015114ce1d7806309ae14ca3c2c29905791e0e0c1878183161dc6040816a898312f4256848b09821dc426145538de60c14181855309950fae1f584ab09711dfe22e871a8efb0d0c26d425784ae0baa1cbc399072e0baa3bbc37f0eed075e37086d103ae1ada2ebc45f0bad03ae070832301d51dee03986fc8e4312241e046e58e261c8218fc31f0a0a1b92271c4e30dc91de604280228eef0df425f4775862a0cf2235c4890e76129426584cf08d60e5439a47738996133c39d84a5096612c41ca837f06d51dc61c2847c8edf1cd426544118a1a)) (q (ReplayFast.packedGroup 6 0x15c21bfc30301c20c8c25884ad06621484389872301d21cac05582df07c10b6619180ab0e5a13a42b0874f0c8108fe2bf83230d5e0cc20ebc4690ba2075c24284ad04260bdc38080e1096212cc18183bd05b219942c782f10cc60dfc1b5823f060e0ee4325870f090e0e2c096423f890a0e6411f849f0cc2115c17983208717010c1c542d9866e160c16c870c85e30bb43b141d7895212b438082f7099e0bc4258830305be1aec0eb42f188be0bc432d871b0cb10bc61e484e505da0bc434143c98cf21d4433d41d7860612a425684b10e020bdc10984cf0af21a6c060849101c20c8c184833705be02ac07487130a4215dc22e85950792115c0eb872e87931c0417b84ad0646038418184b105be02ac1e480e888bb0c8c0708303095a12c416f80ab01d21c4c290857709d215843a741d788ba0e840eb838d0e6915e62bc845f0cce1c6c332457981c20c8c16f80ab01d21c4c29085770cca1d4433345778cb60e1432c44cf895a084c17b870101c20c8c2588303068a174426782df015603a427485610e9e18ea267c45f0d411176060845c88d30c0c1a285b688bb0b7c35d81fe86ff0dfc234849e8513117414486ca894b1e1c33e43e587f20cf217bc3110b46039c17b87010c2e18642bb85790efe0f8c30d42f78ed6168a16cc485096212b419b81c90bae0b6417b43e38962133c38385b907c50dfe1c0837f0e5d0b661888303094212941ca83e4819b088c22a80cd05b11c0638c87008f0f1d5c20c870d0436029c06ec40701b91c6618880e7095a1702380c4ad0be51abe25b85208d430d5437041db894604640ed451589621c5c35d870c896f0c8c25483030e261c8c0748515096d0e2e148838b0e010ee61dc84a48c0f1c6438342f7896212cc184833701821d6417b86af07720e5c30342c985960b22227c44f0121108621083d704f60fba008c39f0246004419a469d86da0fba20ac151091d104e1b8813107260eba1a9c43707be10521a8c04b00c5077e0aa848a83bb0d441a9841283b7077c0ee869d03b61a823c1c24706ad1df603f82990f051dd621e878484df0424137435780660d5a3b6c02508451d5e06087748e2b0dd43ab45b9890a16e2117c37b045d1b0e05c86c2845f00cc1174487890e0e6c252435786f61e1c088426980820a1c134876c86530ddc371426784ce1df42b94267805a09e40464233865208ca132c377057908d60648234844b088c112826504ce01cc1ab45678156115c37940178ace005c2b746f386461cb41e4c4e90ac21caa00ec70301921bca00bc01d002e03dc05e809d01e507a62448717079207a438a479f8d6a15c23cec0bd08a90b1e24482c68f3711b416e4799864a1ab2163c333058d04660af8118860f0c2418382ea8f2f10a40da47958172035a16ec0b905b913de05c877288cf13dc233449382b2122a0f4c0c103d207fa1e4c0c107910ed624383b509490d761ae84930397072c0fe45598056156217bc48505ee1292170c28105c1125e1c085548763109424b824d029a0ec2013c02700c91e4e0ab83f28f2300ec3b6478b81f21c9a208c41102211e0e02b809c8c0f12243ac860709411dd624882008ee711b439947718022024a282c0e105f907e6282833c80df01bc06c40438716010a086c10d021207e22acc36f0ab11d9e36f86c90dd7068c35f45d789121d64250837f0dd5036e03980da8037005400d809c85930b240e5440f8e6a103a29cc24b05c50efe19b83be88c302fc29c43e187c2175c2b8445f88be1a1c33d84610cb5015612c80550485175e22d85d68df70f2c24482ea8da7116c2848767061904b636a86b7025a1afa34fc6e1092e1b6a0efc69f03be1b4a20cc4910e1a106426545eb866e12441758309099516e6252837f0e750fd601483f50df61b8a2b9c377044d02ee38b86fd006e02ea10ec0fd043915c62f585730ae216e4376c0f7017a0bfc07343478dda0ff217fc08301e5095e060848906661c5407e81cd0ad20d1c25286fd03d20bfc12b837f072e07fc0ac83cc8ed70c0c2b446ef80ba048a357c7070e3212c437745438a861aba267c485099d1d861cd839c8eaf09d4124821e8eab0304362475384c20f3a39cc4210979107e20f84bc81e300ac07880628de70c4407a43cf87020f3a2c5c0510f1916261ae81ca8ad303f437943bb81ae0eec06e455b8d2a092c36b426f824e0e7c04f826f082e105438183530e69130e13d82a281e3130c08840e381c603dc05e80f10b161624041452981ee02f424287388107036c06b8051006e020a08cc039070604620f6c1b70435038e07b80bd0e52039407180f3046a042402b81ed06ce008c29480370ab607f40e5835d043606dc091452981ee1ca407280e3017a03cc11a8057021207b41b380230ea603740fe806f03960d741ce436786ce003c0e580bb0ea607f20f6c0bd01ee03cc39480e3046a015c084830501aa15a429440d5816e0352021c1ed00851d26025873f804a018a39bc08502d51c2e00881228e030b6423f46ff827e089a37ac0790119119e1d084668b1b00941b6827b0ab3092c10f449b890a1c2a10ac0db042a014c0aa8122877b16341dbc0c10912126a17bc3bd076e1cd2114c2f704510c8618c855906411bae228847e8d970c643a746c78bca0acc2f741ef821a07ba036c06d01b10fe637684b88467) (ReplayFast.packedGroup 6 0xd4436f804d0d3208dc35f446f831a1afc0c8839b02a60e7434c4421805e09ec10f85f9012103c634b86cf005e1adc09e811101e213cc001846e8817050436a43f384ee0b8a097c6b70d2a00bc13d821f06ae14340a2812f09be1afc30484830d3104ee35b811102761b52173c697005e1b3c12b833b0d6e0b9c27984dd07e60b0436c43f3885e0242173c11101de04a409586db0d7e0df41f942bb8dba0dd4367802f04ae0cec15d82e70d32182426f830108421b7c205841503910b9e01c805105ce057c03a43f782a20fda24fc39502be1d9224ec697004a1b3c35b813d06f61e3c048444f893e0ac424e44058122180420f429388361a5412b833b089e1b64222843d0dbe101414982ba895f0db413d8538880b0f5c36d83910d2a12bc36b81c10d6e0514132840509d512be1eb83910b1a141c202c51b0809113e13c844f0bed04de09b86d4889f09e420d8025049a092436d86d70876070436f86b707ae0ddc22744a980f605c436444a586760b0436c8279093f180c15985f6892f0e1c2aa4461849a092436d84970dad10be13c82770dba1e4436b441988821b6a1fac1a90dbd0d9e07c86c885c3021c36e818b04f60b82199c1a70d910c9613c827b0db20c8e12f86d685ef09e42d341ff8dae07fc36c42ef8d92056c0aa81890d7e04940d0869885c3070436b42cb88fe1a62163c2990de1095e2cd842f0b550856049808107d507b60cb86be83d3064c36441cd83521a620e1c4070d7d05a636a86b7025a0504203869481f3064c36f40c983221a6205dc08702d1029e35f8195031a065c34c86c901071e2436f40218042020c05385bb01ee02f433680c306ba08d41078214814f00842f680838e221c142db40218bc600842f6864301ee07b40644055821a0ce420c40378d5a020a010c0550cbe073401080a7015618c401b862e80ab01540e680ab0042029c32480370c8d029e07e81e904ad00de369879e804303f40608037058e1e6401040558c7a03e406083330d1612ac0e186890912015438b867f0176145c16580a705de11843bd867483871a2c07c82e10abe146416987270cfd02c605881c301510bc6174807107d9031625983030d3602e406242e186461d3a154c0bd01f214ac3694267825e0fd212cc36d05ed08ce03c8266846300a4118421f84f6087a0ffc02b0e2903be1b886fe80830104170402180420d9a06ac39105e10316062836a816f02dc119405581f202f419280d505521264162833909120b1c1db87170dfa1bdc05980ef04b2119c02a858903fd126605c837e803f11b405c879b09ee007a06fc30501be1572243c1a10d9111fe0d086be85af152c2b382d6845702ac22b87328033006411586d685f303fc38b40ef817a0ce43ad82f901de008a235c48901821032230c46903fd03be077846088d30bac1d086ee87ff0df43c9431f815a0c7a193c3ff064d10be07c86a880df02d403742d589220b521ddc0ff07750c2e05e839f05d2048c07a805d06160efa077c30b01dd0be63ad809900450a5621785450a8e144c39182f90529117e07e821888bb12340fe44198b061bb206ec0c109220804386867d094a086c06e8218800f001c3b8441183760ee41068216806f043401b416982d219721f2c31909560f92206c4a301b2124c100426b84d61ca206ec1e301b90f0e10786a8876b0edc34d840c83d31d641e183b503d1103623580be862302ac06c426b86221c0a01bc0f90dfa12bc01b81cc845f104411741458d2a1adc0a286da84d309a41354409809a0e4c29943eb83221b221f1c73d09410abe1ef8433055d059e03983c702cd0f2604f80be877b0ef404fc20d0d510276028809f013a039407343bd836e1714064862d0027004c24c40c981860324079823506ba0e721dcc0cd093102fe24280cd099501b605f806c85ff02ac271401b817a0bfc384401781ee02f407980e70622133420680170036020a1ccc31907d60ac4293438b866a060a1bfc0f90e390d1e028829905bd0bee0f3865685ef107425e421f86ea00bc10f42f1883a14b216fc085013908c61b881450dc507ee026812f00c5075e1c1815d0799072e0a982e8818b11d4398401389621244062867d073e048c00980cb0395074e36786990393065435f40cd83f608c40e480cd03ae1c0418880e7096215ec2be860703a507ee0668309066e1244060867d08321d5c3868409081a004c053812308f2119a0e4c1d7060615a42e980cd0606075c2b4831101ce0bdc25885810afe181c18185690622039c07084b1095a190431b8491018207f435d82df03f618fa066c1d705ee1c0406681c90a2a0c0c2b4831101ce18da16cc0ad0da619aa0e4c70105ee075c11880cd0622039c0e4851503a71dfc31c41c98e020bdc0eb8231019a038419184b10e76115c28a86a70a1207242af86a509ce074c074423f85620d1c1f5423185f6075a066c0e1095a12a411f82a105f60b643a882f106fe0acc1588571019a17f41188604819b0c44073856501990dfe16c82fb0622039c1bf80cd076e17721bfc4a90ea2191216cc2d9060615a418880e70afe033217dc31101ce16ca066c4b1095a0c0c39d85b907c6033423f423f860615a418880e7096212b417d873b0b7211fc06683e301c208fa17dc37f05b30c0c2b4831101ce183425884ad0606174c16c82fb05be))) (q (q (ReplayFast.packedGroup 6 0x1a5c12b8791085e1b5c31282b3048e1064313404b8006095c19d803b006a05c436484b30093069c36f403b8076000c01a86cf02ea141c364403b8d9e000c01a868f0d261adc02486d900961a5c01681250dae088c00583870f2200ec36d824504aa0dc421580ef027e08ec27984f50dbe137428183df0c12022420983af0d3201dc35f838f0212049c1b5848d0901049635b802d04ee0244032c4db068604ea025c6cf0006049434c803502ee0faa024c6b70d9e000c01a82570676125c34b802d0092091413186db06e2133a024c257000600d424b86cf0f221b5c17384350083066c36f4003806a000c0bd8003006a095c02486d90096010436d81fb00c903c61bd83f280831a540258697000600d425480410d6d0196220844e8097000c0be80348093000c01a817d03f6000c01a844304ae0cec1604041805211c411840038d2a1b3c00180410d2e012436c80f10db6052c0328245004a00d402584db09aa019a078c6950006010434b80490db2019436782570b4e0ac42d683c50b3a01fe0a386d480cb070436b827704921892024c6950d9e000c02086970092019436d814b048a00d412b833b02ea101427486c880cb00d427286ce80931a5436780410d2e009401a800303821b5c02486db0ab60dbc25884db009705d4044807b0d910126367803504ae0cec21f817505721b240c986df0a7e0a640a982ca8083000c0bf803480071a5436786b7027a00d412b833b00821a5c2d3859d0092091407886d700961b6400182b109e616b407783c50db5012e122825d0095012612b85a7062e00d41f4833b0b4a0ab417986d9067a0b04290843f07f6144439186db0b5e092c13e40418d9e1a5401a82570092091402086d90b4e0a9415885a90b5a08f4219826880831adc367833b0082012e36d83510461012634a803504ae012436c84610b49012634a833b00820d2436d40358dba00d434b804b009200d434b86dd04ae0cec03284c10db601fc35b815b0072082436b827b0c3a04bc122821e825f01d402981018d7e04e436a407f84ae0cec024806509821b6c01a86970dba01fc122832504be087c36b407f8676130436d82a10582106c21e86df0a1a0e441eb810106da017c2b9823b0546130c27584f505e61b5c180850307fa00ec23d822d075a148c370850f08b20944110834e80cb00d434b86950dba04bc12280650d32169c13d86d704ba1b6c0ec840480cb1a5403f86db00ca07660a686d480cb1b7403f86db0092095c19d87750dbe107403281d90c3e05b40a7876683b301240dc859c825f012401a86970dba095c19d8293058101fe0328695009200d434b86dd04ae05742228483094a1afc12e86d704f604dc30e4065806a1a5c02486dd04ae019414984a480cb012401a86970dba091413c812f0dad018e0ca869880af10e424f4049806a1a5c36e804900970bdc36c404980921a5401a86970dba095c19d818b04121b5c21082bb0581012601a86970dba1b3c01282f70b4e1b6413d82e1030e1b5c122825d0db6109c1b6814b081216b420286bf056e1a6402b82de806b00d436e8257067605bc0bc86c90d6e00f409282ef007e167402486db0262070c26640498db2002c36b82750b4d00fe289847e807b05e435b816f0d920cec34a804900521b641c4826509e6135c01e8699009606a436f843d05820914032403d82f21adc13284f50a060ddc0b786c906ca1dd436b86df00c6068c16086bf048a120c19686da806b00f40928699006a0854367403d8d9e00f40b9803f00fe1b220e5c0c905d2024a07cc1cb0979024e07c86ce80ff01fc049403d8dba1b3c35b81830102024c01e86a30d2a04f413284f109fe04f436a81d9040913361fa8698897b063435f4497892e1b3a03fc07f0191125e19d81770d92064c36f84350f0a0322219c4330a290d461b8813d005213cc27a84d70a060d4426643498d6e0dc434a86cf027a0b0421a86df092e1b5c2ad83490a5e13b408840418d6e1b3c02086d706f60cec21f82c1048a04f401482bd09e6135c1a88699097a145636f819302ee1b22289c4c10db614360a186d488ff05bc364837709821b6c23f824504be1b5c25981110dbe13d4281832c88ff00d40b786c9058206e403480750d32014c23f44c1888a098c16043b1806a13021c4c6b708161a52196c41d0659018e20d8445087a1b6c36f824b0659012635b86950a1a1b5c20582a10d2a00a413284f309ea135c281804907020e2436d86e107621b52024c6950aaa091403180490096013434c86bf09061c943c6450d8d6e1a54124827508160d5a283c1930dbe06460c8818d0d321afc0a882e8800700940014405804a18241b4835083f71a54122869709521adc012808909b60d0c26a82310db6101434c848303f61afa202c6b70d2e102c3a442798d2a009412286b704f21b3c09e826509e6000e26e84d70112000c03142798d6e1a54012824504ae0cec13c86d904ba1b6c0a2823109e6137430486990eea1b7c20e823a84f31adc1bb8695004a09e420280910dbe136c1a181690dc513a634c84bd01f1139e36d84e582ea138e23786c888430914210421f843e142c29e837504ae0cec171825900f21b7c3ba8698899f03bc09f84f309ea13742818609099b0d2434c86df097b10d43c244b38eea101c16544b1829614c426a834900c6) (ReplayFast.packedGroup 6 0x1afc022804700ae075c09b804a80af011c00281690055011e0018005005600bc35f80450d2e0e5421d80470d6e075c0b686c900ae012e34a804b04c20a2a02bc00304e20134012805709b61be202bc24509aa1cfa023c003000a00bc35f80450d2e1b74138802d0a9a15ca022c16f0087067c364402f80560e54002843b0d1e1a4c0ab84bf0246017402d86fb03ba1244234402b800a00ac0bd802e806b1b6c00182710d2a0514013824d0ab609fc36c4031800609c411884f309ba142c01985590dae0a1c34b402f8d6e00ac36f8005000609c40be81710d2e1b2401984db068606a43b3869909060492015c6df0dba001401586db005e00c434a803502b61a3c349816d0d9206a434c839d023e03041d04031805e1b7c001827104b214f426e8030806b05b43b34031800a000c138816d0d9205e434b807b004a023a017c6df000609c412c853d09ba14ec1a180050d6e08c434a802f0d9206a434c80330d2e00c43754033805a1be2018c15500a21e341278068805f10741eb86b7000a000c138816f0d2e1434151402b8056001436f816d006100ae36f80050062000c00286df0dba00ac34a81df0d7e00bc0b08051010a1b0416f824f097601d429a84450e3e06f2015c6df00561a5c0d686bf0d6e00a400284830d32182426d8343081615ca015c6df000a00ac018c6c90ece120c0e6402b82de0016367802b006a00c4002817503221b22015c6b70d9e011c36d813f00561b64018800304e200ca01ac6cf0dbe07a4022802b0db200c4367800304e21adc01a86db027e00ce0198697050e1e0c36b40358d9e010c34c80350391010e36786df03da010c002402f835e1a62015c031005e001400182850d2e09fc36b82830d9e09c401586df086a012c36d836f00ae1b2403d82e3048a0fdc35f81950d320a6415f83450e8d015e017804582ea00c2015c031005e00ac367402f8062000c13f86d70d9e019402286df0062000c142869704fe1b5c017800504e21824047869900f60d1c364404583361b3a021c1590ec100c636786dd008a1b6c2138031089a16b2018c6cf0062001402b86df07ee010c35f40578dba000c0028031008a015c34b807f0d9e07b401c805302a201d203fc00508420c8a02bc27100ae1b3c1fb86bf00cf06340b986c880af1b6c36786df03da00e436e86cf00a6054403a824501aa052436a40458062041c00280030706057c022818700ae0e5402583e70516088c08b875306d6118c1f14057808a00c4002811902be0e0c001868f0d26015c225828b022e09841e683d1072e033c3b940578d9e0014018815f0072098c02b86bf00c6014403a405784c617ea025c26300ad01163678031000a05cc364815f091612f2019c02d0a9a03ba018c6b7008e00cc36e83130d9e1b6c09f86d908520ddc00182710dbe107c06a83910a76091412383430a621b5c19483ad0daa00c434f80450d45011e3678035014d00ce019818a806b124c00240338dba1b3c35b8377000a000c138868d0d220a0436b8033006a1b6c213813f065208bc27884f5059a1384180850303e20fc41f783ad096a0c741ec83db092a116c1af86e10aae157c1aa82fd0a32073c18680a3015d00d635b80330dba1b3c1bb80350d7e04ac19484f506021ce436f804380fe0d1c031403580a605641d84027804a01e43a483690115001600280350d2a1b3c0018271004e1b640bf8697004a024426d84d500861b6c0a5824d00cd010e01a86cf09c600140ba8034805705d40f44027800609c413f82850dae1a5c015809109b617542ac84e6800b00d434a86cf000609c436e804b0d2e009404884db09be13f429884d5060203c436480890db20a2c214838d008e07c400280270db60db40a5834c804f1a5c012800304e2024426f830109b6135407886c9004e1afc026813500c1009e1f3839502a61c2c0b540058db21b7436786df0896107c0cb825906960dcc35f86db0dc20e6c0a980430cae0bec1e686d50d46073c3688245028e001401340f187ba11bc36d84270d39022613880890dbe03c436d814b0f121db434c40f188720e54163869903920e541c186e702a61ba41e640898e72065c12c837506e61afc36d86d70dc20e6c0a9804704ba0f3c32b846d0e81012e367804b0db21b74214803502e616b4364844b089a032401a80f90d9d012e02586dc80ff0634364404b80060a0436b8375006a1a54367827102e61b241ee804b0db6109c2638558809700d40b986c90d9e1a5403f80350d9e16740a984bc806b1a54367800304e21adc014813d006a012c34b849d0dae024426d834301de0af408786db06f21b8411186cf00961adc35c818101121b7c1ca832708a207443684089833a0f4c34c404b8d9e1adc09e8271050a0a1c36c86d704920d5a01ac6950d9e1adc09e8029000609c436e832909e6137401a80910d2d00d600182710d9e1b7435b83770d2a00a409e832909ea0c0401a86d908520fbc1ea83dd0f021b2201ac0350d2900ee25e86c8806b000c13886cf0dba1adc1bb8029027a0ca427a83010e721b7c279850b05021b5c2ac86db072a00d426b8183058e108c34c4035883610e41f783d70dbd000e01a803b02f6012c36c8109048a1adc01a8003007605f434b802d0952022426d834301e21b5c00581258db60dc42868226821300d4001803b02fa)) (q (ReplayFast.packedGroup 6 0x5c40184005800a1afc3678001031a0f4c36440058d7e074c34c800102e2121a000c0330dba0004002816d0d9e001c094815302a21b6c34a8427005605cc34b81b509f613e426a84d90f121a6401287490dea0914031402b800a00040b68217000a00cc00381530db61b74000816d08921b3c21385ee800f00cc00080110066001400086df000e1a641ce835b0e6d001e0b6819d0d9d001600280010316020419a800500821b3a002c6b7000a1b74000800702de1a5c01981550d2a04a40dc878900ee1a62003c1b70066055c36d86dd0dbe10741eb8129000206e4340816f0d2e0a8c11d8271048a1292002c0330002004435b86dd0dbe001401580070db610740dd85ca800f00cc00086dd0906077c34c8695037605bc03b8696800b00ac2e340018dba1a4c3478033000a106c00080070d9e109c36d8153005d001e00080050d921b74019814f000e1b7c17481a50d31001e0a7841b0d261a3c20e802f0db500060c18001036e1adc019800102aa1a5436486dd02ae1b6c1ee8189008a00f42f640018dba00cc0c483330dbe0e7c01d81230db60004003402b8d6e00fc0194005806600ac0028039029e085a01cc005005606dc0c14005800a1b2401981cb0d9d0016002802b006606ec2e586930d1e1b5401786db029a1a5408f8039091d00be1c1802f09dd00160c186c9034e1b7c0b4802b0d921b7435b81a70dbe00cc20381bb0d2a0f7432a8005009e062201fc6d50282050c01f402b8d9200cc0158047029e054c03081870d32024c3be844d0bdd011e01586dd0d920f7401986b70312060c0ab815503721b6c34a8681008a00f2015c6c9006600ac367804705d20322023c02b06ce1b3a01fc6db09161a52015c02b006601441cf84070246048402e805b0daa1a54349868f00a61944023803e80a71a5421d86db029a171a028c0490d9100fe0a686da80571b7436483dd00661adc0c4818300560e7c20381230d2a05a4028402b8d921b7435b818303120ddc1ee803300560fbc13886d5007e06f2028c00504e2001a027c271007900fe36e8033000e11f436d8447028600fc01e864e80571b7c29d834303521a6424181bd0db6111c01582310d2900be1cd847d00ba00ba01cc03900a61d5403a404787061bea01dc157090610ec25f847d0196017400385eb03ba105c37484d080671afc01986cf00a200cc01d86ce806700cc0db804680671afc02786cf006601440c34033809e1afc0328033009e058c023404f8dba00cc36d86bf0726011c09480670d2e015c0ad86b70ae613ac0dc8189053617bc20e84250dbe1b641a38699009e040a02bc6bf0d2a015c033869700661b6c36e804702521adc0dc818900ee1a643c486df083a17ba033c0330db61b74023806702de0bbc000876680cf05e40b2406384e20b82030c3eb0d9d00ce35f86dd008e04a401986cf00ce061c0cb86df072a018427d8797036a1b6420d806280c300cc35f80670d2e011c094818b02be1a54012804d00c1019e01986bf00ca1afc36781950d32060c3c4806680671afc36e8047025205740b086b70d2a013401986970ae613cc0dc818909ae17bc03b869900f21b6403481ad0dbd01e639f82b30bd901de2b984f309ae137401482330db201e43a4808d048a09c41604069872a0b1a028c195032e020c34c4047808e014435f4063858e018a033c1970dbd018626a806080cb019c367405180a2085c2e340518d9e04cc36a40478d7e015c0288495008e00cc34b86dd0d6e15cc27884ff040e1b52028c05100ae1afa028c6bf008e00cc34b86dd0d6e06242b984eb053613cc285806500d21a540de83bd03561a64028808501da039c04d40698d6e0ddc35f804d035a1b7c133811b03560e3c36d869907960b1c1c081fe80cb011c0dd85c6808f1afc02b812c80870c0c146403586060a3a019c16f0063010c35f402f80b61bea016c38309a100ae03482b70b15009e06882ea800b0ddc120826480070014013817b005600140b486b7004e00ac002800304e200bc34a80310d9205f434b802d0066136c1a186e302220dc436b86db02c2098429f402f805e1afc0218031804e05c4002402f8d6e017c0158027000a000c1cf835304da00bc14f812302ae1b6c0b880310d9100be002802700560e7c1a9843700060a1411b82b50d2e1a641ff8034804f00ac002802f0db6009c0238027005e076436d404b834a1b22013c04b0006001401586dd005e1b6c1b68271004e1a54203815b00721afc1c980650db210940b686c907ba06841f786990a7601442988075048a0eba032c4070d7e056c03b843d053202740de4027804e019435f40778d3206840b686c880cb0014025805782da010a013c003000a00ac36e802f0db6000434b802500960db4138814f05d212fc0b686990d9201f430483dd095e009c26f86d7048a0c04148810507de02941d385cc809700bc36d802b000a1adc02581450262070a025c003000a00ac36e802f0db6000434b802d04e215cc27984dd0066023c36480770669011e34a84070201000600081790d6d00060b786c907ba09c40228695080e1afc09884070d7e05bc36483dd06da068434c80510f1a0a6436c842507de14dc29d829b06860ca4000811a808b0db4138823109e613d428583010ab20fbc36b842505021b62017c02b000a000c21d8395005e) (q (ReplayFast.packedGroup 6 0x115c16e87330031008e00282db004617c438d868a804702e4236879b09ee00660e08014801300140128009000e17942b885e7003217942b885e705a217ca004c0050006008c0044025800a001c0018571001208e400f8003000a008e2b784650be1007e3af85f2803b160c2cb4003800a17bc00285d9004a007c17a8495000a0c6c01a857100060cf42908713003a1d1423c401d8636007c17a8005092a009401a857100060cf4291851d0a421c8c38980e1003a1d3c3a580050b8e17cc2398202803b001400e85d08007000c2a580b70166008a01ac01d000a0c7c2e840258636007c17a80050d8e0cf4291850f0a3a148439183b30e26007405e85d10e9e0b4c2b88035074e1d14012832b0be500d600285e4804b035c06c82290049007600285ef01c200d416d804b0039008e2b682ab0006008c2f480990dd1007602680bd003a158c00f8005001e00e41d48587008e194a01cc005003e125400e80b1007201b40078023068214942a480bd0ac600d4028800880470a841558003044a17a401180970dd100d600e8007067600d40398000806b007c0028035015602e42b886d30be500d600285d9003a007c00283410a3e148428087130e4600d40de803e806b003c2cc80470d15007600e80ab003e0c6c17a80050d8e07e200ec0050bb20074013c76900110076027831b003e0bd400286c7067a14843918009000e0cec00e8005006a115c2848668803b0ce4248867d0e060074135830900b2009c000404f803e00140038495009d014605e84910cfa1c3410082e901ea0c140728403095a001c218842d03620fa426281e70715013e1e886db0c9a0eac338401f800a007c2f84047817a124433e820100da011a00fc009003e013600285d8803f02f422a84850e1a0edc16a801f019a0b2426483bf00ba0134359804708a61aea023c0bd08f20bc406c401f817a0b5424280e1003e01340258046809b0014070831b0d8e0cc429087130e461d2c253846b08ae14242f9403381c200cc2b880ad0ba1012e0558033863600cc07440098bea001607b80bd000a03cc07383050a52002418d804b01c60c7c2b8803706b2037c3898521068215d2025c0070eed001619d804b041e0012025c71f009a012c0e385cf0c2a1c7c05580f70d4e1a940ea86f2809b1c7c055804b01ee02f43ca857105da0cfc2f0404b817a03dc024c0f30186027c10d835d046a06dc1ce4045838a1172021c69f0da900fe17a800706361c6c19f803f08ae02ac0df802c807f038407584ab097202ec1054031863200c201ac0070d7900be014845e805b001c0f94015800e07da008c0070425003e00381ee801b073c0ed4007842208342fa820d000e00a4025849b090a12841e081eb00220eec006800f08c9004624283c1093602f43ce80d908ca00540068074800f00b40088007092200a402882f8805b001c01f863a802318cc003c02d05aa0124016855103ca02f4248800705aa00fc0148479081a19cc34186870b2e1a1433e862305e60acc022823f0e06007400880e10ae20f9433b82990b0a0fa40438042805b00a42f68669009a012c05e8485003e15c40de862105fe121401682ed009e036412d8307099500b6070848505da013c2558315065e0b0c00f86c7061e161428f85210a46021c280802f0e26143c39683e501560fa413980d903c2017c08b832101560e9422b82cf03ea094c016866f006a1322026c04d009501460f584a0809b17cc242879d017a007c2b882ed009e0f1c363830f0a421c4c2d1804d0e5a0584188404f8946115c190404d81c212ac05e806f02260bb40b386c7061e161428f8521010e1404389872d015601ac1f283e9030a0784054810b0ef20fb2025c03f0be10126185867c807f00a4106803f0bd9011e24880bd066e11e4036846902460c241cf854e807f00fc10685f2808b043424880bd066e0b1416e84690d86010608e870d038a124405e8337058a03141df846700de153c02c8297018d00fe01f820d00521d7c31980c101fe1e542b8403f841a168c10683850e361d7c29084570ae202f438980e106320b1416e84b701be03d42ec83bf0d8601642a7403d815602e4369857080671b942b8403187f20e12014c031005200cc05f40298052083c01486b500660d5407e83e10d5500ce1068029805200c4019873b03d600ee1bf85b6806717c40198571093216da019c5b700661c1415485f2805300a42db4039818202d403880d88067166c01880fb0b4500c619d802b0b6100be25585048057008410685f480531c14109402581a6150a008c67d003a09bc16a400783c607f2000c007000200140de40038562179a000c007000a1a54000801102e21b240018157029e1b6c35b80290bde17b40be82310d2e13cc25484dd011a0ac436c82370091000e003800102e21afc3b380030db21a540268129000e0014000802b0db609342f785ed056205f434b84a9004a02341b4873e805700041ef837d072a0abc2b7856d0e861dba001c007000200440b886c9000a000c2f6831b0056068c36f402b8bde0a8404a81b107d2100c14c87750bd2100414a85f28023001c34c800102e2012a003c00700020f4c367818f0d91001610b8005000204540b886c900220ba402440118002085c0b886c90d320fd408a80050022012a003c6cf03321a62002c0050002) (ReplayFast.packedGroup 5 0x600042db4003800217d40018705000a17c42ec85f30956001c2f6800301fe1d443af85710eba1742003c0070f1616da003c5a30be615c436980ab007500160038004800717b400185a2800b00142b54007800215b2002c56f0003001407b800700021d342e14007800a03dc2da40058786000600080070b5e00143074007800e0006014821d0001001e0088005000e005402a83b50c85001e00382e50001001e008800b077200440058011000a001c00b85ba800f00440028001036e001c07380f7017a0c1406d80f306c200dc2b882d901c5001e00480108003001c07e800f00020032007c59d0003000400380f70b3600a4004c0050b75000600380fd0012000400c800f076a1842007c0190c6d0006000800981ee001a000c0190c86005400481bb0eae19f42038000801300643218019002a1c342088013001e07142b8801d0c820024307845b0d9900660028010802b004400285da8023001c07b859a800f00443548005000e00aa008c5b1000f0f240038010801b00142e44007805e001c0068015000a03740158218802b003406e862a800f00340608049000e00640028642800f00642d780070c5206ec10d40078432001c00a401981ba003200ac5ab0512167a006c5df0b42003419d85b506fe03ec2f0803d004100461de821a801b168400286370b22164c00d400b800a0082004c1b30c15001600c8005000600243bf85b2800b12ac070800d00120bd438d8031070a0cfc22b83e90a3e148405585010e2603ac04380050022000c00583990b79002e0018634800b002400382f5067e02ac38d8457001a001416e800b09a500460dd801e80130044004400b8016010a007c0b909a6030416283370d3612443ab8541008a0e8409184150d62005423a800e803f0784016400f866e003c24883bf0eae134c2a083a3081e090a006c0030b82001400682f5003d0036011800d0c26001416b801f05e617f2011c615000a0b5c2ff82f3003f0cfc1158320803b0d8c23b82a70aa5006600185c0800b001400180a1002215c400185bf0ebe1702008c005001b0ed400185b48013000c2df40058b86000e00285d9000a004400280090ba21dfc0014009800a1764002800d017a002405c8563058a0ce4362806d02460b542fa400d809a009c0018005003e15c2001c0050be217640018721001300142b6804d001a002400285d10efe00462f987690be9003600285d90672001400e80190012000c05e85d10be2179424482f3053a00442f98321067e115c055800d01b100660028033001300142b680090032013416280bd0672124434d82d5008211a200cc0b90046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13783 : (runProg 5 (evenMask 217) (s13783,get4 s13783 0) p13783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h31 h64 h72 h76 h78 h86 h87 h92 h93 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u95 := (R u31 Z1572 31)
  have u32 := (R u31 (R u29 (R u23 Z1574 23) 29) 31)
  have u27 := (R u31 (R u29 (R u23 Z1583 23) 29) 31)
  have u15 := (R u31 (R u29 (R u23 Z1586 23) 29) 31)
  have u63 := (R u31 (R u29 (R u23 Z1587 23) 29) 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13783 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1411 u92 92) u95 95),(R u86 Z2780 86),(R (R Z4876 u8 8) u72 72)⟩,⟨(R u65 Z226 65),Z1982,Z2998,(R Z5779 u32 32)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2315 109),Z3589,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u86 Z1142 86),(R u113 Z2551 113),(R Z4236 u15 15),(R u86 Z1142 86)⟩⟩,⟨⟨(R u65 Z32 65),(R u49 (R u1 Z1694 1) 49),Z2844,(R (R (R Z5128 u27 27) u32 32) u78 78)⟩,⟨(R (R Z351 u72 72) u87 87),Z2049,(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7263 u30 30)⟩,⟨(R Z984 u87 87),(R u45 Z2337 45),Z3759,(R Z984 u87 87)⟩,⟨(R u23 Z1160 23),(R u113 Z2616 113),(R (R (R (R Z4756 u8 8) u27 27) u72 72) u78 78),(R u23 Z1160 23)⟩⟩,⟨⟨(R u65 Z68 65),(R u107 Z1828 107),Z2879,(R Z5304 u15 15)⟩,⟨(R u107 (R u76 Z548 76) 107),(R Z2101 u72 72),(R Z3207 u128 128),(R (R Z7556 u64 64) u128 128)⟩,⟨Z1003,(R (R Z2459 u16 16) u64 64),Z3818,Z1003⟩,⟨(R Z1278 u27 27),Z2671,(R (R (R Z4782 u8 8) u15 15) u72 72),(R Z1278 u27 27)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z1879,Z2965,(R (R Z5663 u27 27) u32 32)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u43 Z2222 43),Z3417,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩,⟨Z1034,(R u113 Z2514 113),Z3879,Z1034⟩,⟨Z1338,(R u113 Z2714 113),(R (R (R Z4847 u8 8) u27 27) u72 72),Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u31 (R u29 Z1477 29) 31),Z2818,(R (R Z4891 u8 8) u72 72)⟩,⟨(R (R Z268 u8 8) u22 22),Z1990,(R u107 Z3035 107),(R (R Z5787 u32 32) u63 63)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2323 109),Z3635,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u86 Z1146 86),(R u113 Z2556 113),(R Z4422 u27 27),(R u86 Z1146 86)⟩⟩,⟨⟨(R u1 Z38 1),Z1731,Z2856,(R (R Z5189 u63 63) u78 78)⟩,⟨Z455,Z2055,Z3105,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z989,(R u109 Z2360 109),Z3763,Z989⟩,⟨(R u23 Z1164 23),Z2646,(R (R (R Z4761 u8 8) u72 72) u78 78),(R u23 Z1164 23)⟩⟩,⟨⟨Z88,Z1850,(R Z2888 u128 128),(R (R Z5312 u15 15) u63 63)⟩,⟨(R u107 Z557 107),(R u109 (R u107 Z2140 107) 109),(R Z3258 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨Z1007,(R u49 Z2490 49),Z3829,Z1007⟩,⟨(R Z1302 u93 93),Z2675,(R (R Z4794 u8 8) u72 72),(R Z1302 u93 93)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R Z1888 u108 108),Z2986,(R (R Z5670 u27 27) u32 32)⟩,⟨(R (R Z694 u16 16) u30 30),(R u107 Z2240 107),Z3458,(R (R Z694 u16 16) u30 30)⟩,⟨Z1042,(R u113 Z2519 113),(R (R Z4000 u8 8) u72 72),Z1042⟩,⟨Z1343,Z2734,(R (R (R Z4861 u8 8) u32 32) u72 72),Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u86 Z1563 86),Z2830,(R (R (R Z4897 u8 8) u63 63) u72 72)⟩,⟨(R (R Z273 u8 8) u22 22),Z1995,(R u107 Z3044 107),(R (R (R Z6599 u30 30) u64 64) u128 128)⟩,⟨(R Z906 u22 22),(R u109 Z2327 109),Z3672,(R Z906 u22 22)⟩,⟨(R u23 Z1151 23),(R u49 Z2576 49),(R Z4494 u27 27),(R u23 Z1151 23)⟩⟩,⟨⟨(R u1 Z43 1),Z1768,(R Z2865 u64 64),(R Z5245 u15 15)⟩,⟨(R u76 Z488 76),Z2063,(R u109 Z3143 109),(R Z7414 u30 30)⟩,⟨Z993,(R u45 (R u43 Z2393 43) 45),Z3795,Z993⟩,⟨Z1201,Z2653,(R (R (R (R Z4767 u8 8) u63 63) u72 72) u78 78),Z1201⟩⟩,⟨⟨(R u65 Z115 65),Z1859,(R u113 Z2928 113),(R Z5378 u32 32)⟩,⟨(R u76 Z596 76),Z2176,Z3328,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨Z1018,(R u113 Z2506 113),Z3861,Z1018⟩,⟨Z1309,Z2679,(R (R (R Z4828 u8 8) u32 32) u72 72),Z1309⟩⟩,⟨⟨(R u76 Z182 76),Z1943,Z2990,(R Z5757 u32 32)⟩,⟨(R Z773 u95 95),(R u43 Z2245 43),Z3493,(R Z773 u95 95)⟩,⟨(R u86 Z1125 86),(R u49 Z2526 49),(R (R Z4026 u8 8) u72 72),(R u86 Z1125 86)⟩,⟨(R Z1355 u92 92),(R Z2760 u22 22),(R (R (R Z4865 u8 8) u32 32) u72 72),(R Z1355 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1674 u92 92) u95 95) u128 128),(R Z2838 u87 87),(R (R Z5068 u15 15) u78 78)⟩,⟨Z344,Z2032,(R Z3073 u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨Z933,(R u45 Z2332 45),Z3713,Z933⟩,⟨(R u31 (R u23 Z1156 23) 31),(R u113 Z2604 113),(R Z4584 u32 32),(R u31 (R u23 Z1156 23) 31)⟩⟩,⟨⟨(R u65 Z64 65),Z1781,Z2872,(R (R Z5255 u15 15) u27 27)⟩,⟨(R u76 Z501 76),Z2096,(R (R Z3182 u30 30) u64 64),(R Z7492 u30 30)⟩,⟨Z998,(R u109 (R u107 Z2421 107) 109),Z3811,Z998⟩,⟨(R u86 Z1240 86),Z2663,(R (R (R Z4778 u8 8) u15 15) u72 72),(R u86 Z1240 86)⟩⟩,⟨⟨(R u65 Z127 65),Z1870,Z2947,(R Z5612 u32 32)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z2203 u108 108),Z3373,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩,⟨Z1025,(R u113 Z2510 113),Z3874,Z1025⟩,⟨Z1321,(R u49 Z2686 49),(R (R (R (R Z4839 u8 8) u27 27) u32 32) u72 72),Z1321⟩⟩,⟨⟨(R u1 Z195 1),Z1959,Z2994,(R Z5774 u32 32)⟩,⟨(R u76 Z810 76),(R u45 Z2309 45),Z3546,(R u76 Z810 76)⟩,⟨(R u86 Z1133 86),(R u49 Z2531 49),(R (R Z4124 u15 15) u78 78),(R u86 Z1133 86)⟩,⟨(R (R Z1407 u92 92) u95 95),Z2774,(R (R Z4869 u8 8) u72 72),(R (R Z1407 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1428,Z2787,(R (R Z4879 u8 8) u72 72)⟩,⟨(R u65 Z231 65),Z1983,(R u107 Z3028 107),(R Z5780 u32 32)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2316 109),Z3613,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u86 Z1143 86),(R u113 Z2552 113),(R Z4266 u27 27),(R u86 Z1143 86)⟩⟩,⟨⟨(R u65 Z34 65),(R u113 (R u65 Z1714 65) 113),Z2847,(R (R Z5154 u32 32) u78 78)⟩,⟨(R u1 Z411 1),Z2050,(R (R Z3102 u92 92) u108 108),(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨(R Z985 u87 87),(R u45 Z2339 45),Z3760,(R Z985 u87 87)⟩,⟨(R u23 Z1161 23),(R u113 Z2617 113),(R (R (R (R Z4758 u8 8) u32 32) u72 72) u78 78),(R u23 Z1161 23)⟩⟩,⟨⟨(R u65 Z69 65),Z1833,Z2882,(R (R Z5306 u15 15) u63 63)⟩,⟨(R u107 Z551 107),(R u45 (R u43 Z2103 43) 45),(R Z3208 u128 128),Z7583⟩,⟨Z1004,(R Z2483 u108 108),Z3823,Z1004⟩,⟨Z1283,Z2672,(R (R (R (R Z4783 u8 8) u15 15) u63 63) u72 72),Z1283⟩⟩,⟨⟨(R Z164 u8 8),Z1882,Z2975,(R (R Z5666 u27 27) u32 32)⟩,⟨(R u109 Z657 109),(R u107 Z2233 107),Z3452,(R u109 Z657 109)⟩,⟨(R Z1037 u92 92),(R u113 Z2515 113),Z3881,(R Z1037 u92 92)⟩,⟨Z1339,(R u113 Z2718 113),(R (R (R (R Z4848 u8 8) u27 27) u63 63) u72 72),Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u29 Z1491 29) u30 30),Z2819,(R (R Z4894 u8 8) u72 72)⟩,⟨(R Z269 u8 8),Z1992,(R u107 Z3037 107),(R (R Z5788 u32 32) u63 63)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2324 109),Z3639,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u86 Z1147 86),(R u113 Z2557 113),(R Z4424 u27 27),(R u86 Z1147 86)⟩⟩,⟨⟨(R u1 Z39 1),Z1742,Z2859,(R (R Z5191 u63 63) u78 78)⟩,⟨Z459,Z2057,(R u45 (R u29 Z3115 29) 45),(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨Z990,(R u109 Z2361 109),Z3764,Z990⟩,⟨(R u31 (R u23 Z1165 23) 31),Z2648,(R (R (R Z4763 u8 8) u72 72) u78 78),(R u31 (R u23 Z1165 23) 31)⟩⟩,⟨⟨(R u1 Z89 1),Z1853,(R Z2890 u128 128),(R (R Z5353 u27 27) u32 32)⟩,⟨(R u107 Z558 107),(R u109 (R u107 Z2141 107) 109),(R (R Z3260 u95 95) u128 128),(R (R Z7622 u64 64) u128 128)⟩,⟨Z1008,(R u49 Z2492 49),Z3830,Z1008⟩,⟨(R Z1305 u93 93),Z2676,(R (R Z4795 u8 8) u72 72),(R Z1305 u93 93)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1889 u108 108),Z2987,(R Z5699 u27 27)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u107 Z2241 107) u108 108),Z3488,(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u113 Z2521 113),(R (R (R Z4002 u8 8) u27 27) u72 72),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1352,Z2748,(R (R (R Z4862 u8 8) u32 32) u72 72),Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1568 u78 78) u93 93),(R Z2835 u87 87),(R (R Z4901 u8 8) u72 72)⟩,⟨(R (R Z295 u72 72) u78 78),Z1996,(R u107 Z3045 107),(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨(R u86 Z920 86),(R u109 Z2328 109),Z3680,(R u86 Z920 86)⟩,⟨(R u23 Z1152 23),(R u49 Z2579 49),(R Z4496 u27 27),(R u23 Z1152 23)⟩⟩,⟨⟨(R u1 Z45 1),Z1775,Z2867,(R (R (R Z5248 u15 15) u27 27) u32 32)⟩,⟨(R u76 Z489 76),Z2066,(R u109 Z3145 109),(R (R Z7444 u30 30) u92 92)⟩,⟨Z994,(R u109 (R u107 Z2409 107) 109),Z3799,Z994⟩,⟨(R u23 Z1208 23),Z2654,(R (R (R Z4771 u8 8) u15 15) u72 72),(R u23 Z1208 23)⟩⟩,⟨⟨(R u65 Z117 65),Z1863,(R u113 Z2934 113),(R (R Z5381 u32 32) u63 63)⟩,⟨(R u76 Z602 76),Z2178,Z3352,(R (R Z7739 u30 30) u92 92)⟩,⟨Z1019,(R u113 Z2507 113),Z3866,Z1019⟩,⟨Z1310,Z2680,(R (R Z4833 u8 8) u72 72),Z1310⟩⟩,⟨⟨(R u76 Z187 76),Z1953,Z2991,(R Z5758 u32 32)⟩,⟨(R Z775 u95 95),(R u43 Z2247 43),Z3495,(R Z775 u95 95)⟩,⟨(R u86 Z1127 86),(R u49 Z2527 49),(R (R Z4028 u8 8) u72 72),(R u86 Z1127 86)⟩,⟨(R Z1356 u92 92),Z2762,(R (R (R Z4866 u8 8) u32 32) u72 72),(R Z1356 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1676 u92 92) u95 95) u128 128),Z2840,(R (R Z5070 u15 15) u78 78)⟩,⟨(R (R Z347 u72 72) u87 87),Z2041,(R Z3074 u64 64),(R (R Z7162 u64 64) u128 128)⟩,⟨(R Z960 u27 27),(R u45 Z2333 45),Z3733,(R Z960 u27 27)⟩,⟨(R u31 (R u23 Z1157 23) 31),(R u113 Z2605 113),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u78 78),(R u31 (R u23 Z1157 23) 31)⟩⟩,⟨⟨(R u65 Z65 65),Z1782,Z2873,(R (R Z5274 u15 15) u32 32)⟩,⟨(R Z510 u78 78),(R Z2097 u72 72),Z3201,(R Z7513 u30 30)⟩,⟨Z1000,Z2435,Z3813,Z1000⟩,⟨(R u86 Z1242 86),Z2665,(R (R (R Z4779 u8 8) u15 15) u72 72),(R u86 Z1242 86)⟩⟩,⟨⟨(R u65 Z128 65),Z1873,Z2958,(R Z5614 u32 32)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z2204 u108 108),Z3375,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩,⟨Z1027,(R u113 Z2511 113),Z3875,Z1027⟩,⟨Z1322,(R u49 Z2687 49),(R (R (R Z4844 u8 8) u27 27) u72 72),Z1322⟩⟩,⟨⟨(R u1 Z200 1),Z1962,Z2995,(R Z5776 u32 32)⟩,⟨Z813,(R u45 Z2311 45),Z3547,Z813⟩,⟨(R u86 Z1134 86),(R u49 Z2532 49),(R (R Z4206 u15 15) u27 27),(R u86 Z1134 86)⟩,⟨(R (R Z1408 u92 92) u95 95),(R u86 Z2775 86),(R (R Z4872 u8 8) u72 72),(R (R Z1408 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1434 u12 12) u27 27) u32 32),(R Z2808 u63 63),(R (R Z4880 u8 8) u72 72)⟩,⟨(R u65 Z232 65),Z1985,(R u107 Z3031 107),(R Z5783 u32 32)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2317 109),Z3620,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u86 Z1144 86),(R u113 Z2553 113),(R Z4268 u27 27),(R u86 Z1144 86)⟩⟩,⟨⟨(R u1 Z36 1),(R u113 (R u65 Z1720 65) 113),Z2852,(R Z5157 u78 78)⟩,⟨(R u65 Z437 65),Z2051,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z986,(R u109 Z2356 109),Z3761,Z986⟩,⟨(R u31 (R u23 Z1162 23) 31),Z2628,(R (R (R Z4759 u8 8) u72 72) u78 78),(R u31 (R u23 Z1162 23) 31)⟩⟩,⟨⟨(R u65 Z70 65),Z1837,Z2885,(R Z5307 u15 15)⟩,⟨(R u107 Z554 107),(R u109 (R u107 Z2129 107) 109),Z3209,(R (R Z7588 u30 30) u92 92)⟩,⟨Z1005,(R (R Z2484 u108 108) u128 128),Z3826,Z1005⟩,⟨Z1284,Z2673,(R (R (R Z4787 u8 8) u27 27) u72 72),Z1284⟩⟩,⟨⟨(R Z165 u12 12),(R Z1884 u108 108),Z2976,(R (R Z5667 u27 27) u32 32)⟩,⟨(R u109 Z659 109),(R u107 Z2238 107),Z3454,(R u109 Z659 109)⟩,⟨(R Z1039 u92 92),(R u113 Z2516 113),(R (R (R Z3982 u8 8) u15 15) u72 72),(R Z1039 u92 92)⟩,⟨Z1340,(R u113 Z2719 113),(R (R (R Z4859 u8 8) u32 32) u72 72),Z1340⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u86 Z1556 86),Z2821,(R (R Z4895 u8 8) u72 72)⟩,⟨(R (R Z270 u8 8) u22 22),Z1993,(R u107 Z3041 107),(R (R (R Z6597 u30 30) u64 64) u128 128)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2325 109),Z3641,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1149 23),(R u113 Z2558 113),(R (R Z4474 u27 27) u32 32),(R u23 Z1149 23)⟩⟩,⟨⟨(R u1 Z41 1),Z1754,(R Z2861 u64 64),(R (R Z5207 u15 15) u63 63)⟩,⟨Z478,Z2060,(R u109 Z3134 109),Z7400⟩,⟨Z991,(R u109 Z2363 109),Z3765,Z991⟩,⟨(R u31 (R u23 Z1166 23) 31),Z2650,(R (R (R Z4764 u8 8) u72 72) u78 78),(R u31 (R u23 Z1166 23) 31)⟩⟩,⟨⟨(R u1 Z91 1),Z1856,(R Z2892 u128 128),(R Z5373 u32 32)⟩,⟨(R u76 Z592 76),Z2155,(R (R Z3261 u95 95) u128 128),(R Z7658 u30 30)⟩,⟨Z1009,(R u49 Z2495 49),Z3854,Z1009⟩,⟨(R Z1306 u93 93),Z2677,(R (R Z4796 u8 8) u72 72),(R Z1306 u93 93)⟩⟩,⟨⟨(R u76 Z176 76),(R u109 Z1918 109),Z2988,(R (R Z5701 u27 27) u63 63)⟩,⟨Z752,(R u43 Z2243 43),Z3489,Z752⟩,⟨(R u86 Z1122 86),(R u49 Z2523 49),(R (R (R Z4010 u8 8) u32 32) u72 72),(R u86 Z1122 86)⟩,⟨Z1353,(R Z2756 u22 22),(R (R (R Z4863 u8 8) u32 32) u72 72),Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1672 u92 92) u95 95),(R Z2836 u87 87),(R (R (R Z4903 u8 8) u63 63) u72 72)⟩,⟨Z300,Z2020,Z3052,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨(R u86 Z926 86),(R u45 Z2330 45),Z3708,(R u86 Z926 86)⟩,⟨(R u23 Z1154 23),(R u113 Z2602 113),(R Z4578 u32 32),(R u23 Z1154 23)⟩⟩,⟨⟨(R u65 Z62 65),Z1778,Z2869,(R (R Z5250 u15 15) u27 27)⟩,⟨(R u76 Z499 76),Z2076,Z3158,(R Z7459 u30 30)⟩,⟨Z995,(R u109 (R u107 Z2419 107) 109),Z3800,Z995⟩,⟨(R (R (R Z1227 u8 8) u22 22) u32 32),Z2659,(R (R (R (R Z4772 u8 8) u15 15) u27 27) u72 72),(R (R (R Z1227 u8 8) u22 22) u32 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1867,(R u113 Z2937 113),Z5408⟩,⟨(R (R u76 Z613 76) u108 108),Z2201,Z3353,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128)⟩,⟨Z1021,(R u113 Z2508 113),Z3868,Z1021⟩,⟨Z1311,Z2681,(R (R Z4835 u8 8) u72 72),Z1311⟩⟩,⟨⟨(R Z190 u72 72),Z1955,Z2992,(R (R Z5760 u32 32) u63 63)⟩,⟨(R Z776 u95 95),(R u43 Z2248 43),Z3496,(R Z776 u95 95)⟩,⟨(R u86 Z1128 86),(R u49 Z2528 49),(R (R Z4038 u8 8) u72 72),(R u86 Z1128 86)⟩,⟨(R Z1357 u92 92),(R u86 Z2769 86),(R (R (R (R Z4867 u8 8) u32 32) u63 63) u72 72),(R Z1357 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1677 u92 92) u128 128),Z2841,(R Z5080 u78 78)⟩,⟨(R (R Z349 u72 72) u87 87),Z2043,(R Z3078 u64 64),(R Z7193 u30 30)⟩,⟨Z971,(R u45 Z2335 45),Z3756,Z971⟩,⟨(R u23 Z1158 23),(R u113 Z2613 113),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u23 Z1158 23)⟩⟩,⟨⟨(R u65 Z66 65),(R u107 Z1815 107),Z2876,(R (R (R Z5276 u15 15) u32 32) u63 63)⟩,⟨(R u107 (R u76 Z545 76) 107),(R Z2099 u72 72),(R Z3205 u128 128),Z7517⟩,⟨Z1001,(R Z2457 u16 16),Z3816,Z1001⟩,⟨(R (R Z1252 u72 72) u87 87),Z2668,(R (R (R Z4780 u8 8) u15 15) u72 72),(R (R Z1252 u72 72) u87 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1875,Z2959,(R Z5615 u32 32)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z2205 u108 108),Z3378,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩,⟨Z1028,(R u113 Z2512 113),Z3876,Z1028⟩,⟨Z1323,(R u49 Z2688 49),(R (R (R Z4845 u8 8) u27 27) u72 72),Z1323⟩⟩,⟨⟨(R u1 Z206 1),Z1964,Z2996,(R Z5777 u32 32)⟩,⟨(R u76 Z822 76),(R u45 Z2312 45),Z3557,(R u76 Z822 76)⟩,⟨(R u86 Z1137 86),(R u113 Z2549 113),(R (R Z4208 u15 15) u27 27),(R u86 Z1137 86)⟩,⟨(R (R Z1409 u92 92) u95 95),(R u86 Z2778 86),(R (R Z4873 u8 8) u72 72),(R (R Z1409 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1438 u12 12) u27 27) u32 32),Z2815,(R (R Z4885 u8 8) u72 72)⟩,⟨Z247,Z1988,(R u107 Z3033 107),(R Z5786 u32 32)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2320 109),Z3632,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u86 Z1145 86),(R u113 Z2554 113),(R Z4276 u32 32),(R u86 Z1145 86)⟩⟩,⟨⟨(R u1 Z37 1),(R u113 (R u65 Z1723 65) 113),Z2853,(R Z5168 u78 78)⟩,⟨(R u65 Z440 65),Z2052,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨(R Z988 u87 87),(R u109 Z2358 109),Z3762,(R Z988 u87 87)⟩,⟨(R u31 (R u23 Z1163 23) 31),Z2645,(R (R (R Z4760 u8 8) u72 72) u78 78),(R u31 (R u23 Z1163 23) 31)⟩⟩,⟨⟨(R u65 Z71 65),Z1849,(R Z2887 u128 128),(R (R Z5311 u15 15) u63 63)⟩,⟨(R u107 Z556 107),(R u109 (R u107 Z2139 107) 109),(R Z3210 u128 128),(R Z7600 u30 30)⟩,⟨Z1006,(R (R Z2486 u108 108) u128 128),Z3827,Z1006⟩,⟨(R Z1301 u93 93),Z2674,(R (R (R Z4789 u8 8) u32 32) u72 72),(R Z1301 u93 93)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R Z1885 u108 108),Z2984,(R (R Z5669 u27 27) u32 32)⟩,⟨(R (R Z665 u78 78) u93 93),(R u107 Z2239 107),Z3456,(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1041 u92 92),(R u113 Z2518 113),(R (R (R Z3984 u8 8) u15 15) u72 72),(R Z1041 u92 92)⟩,⟨Z1342,(R u113 Z2720 113),(R (R (R Z4860 u8 8) u32 32) u72 72),Z1342⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u86 Z1560 86),Z2827,(R (R Z4896 u8 8) u72 72)⟩,⟨(R Z272 u22 22),Z1994,(R u107 Z3042 107),(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R Z904 u22 22),(R u109 Z2326 109),Z3654,(R Z904 u22 22)⟩,⟨(R u31 (R u23 Z1150 23) 31),Z2575,(R (R Z4476 u27 27) u32 32),(R u31 (R u23 Z1150 23) 31)⟩⟩,⟨⟨(R u1 Z42 1),Z1756,(R Z2864 u64 64),(R Z5244 u15 15)⟩,⟨(R Z480 u12 12),Z2061,(R u109 Z3139 109),Z7412⟩,⟨Z992,(R u45 (R u43 Z2383 43) 45),Z3794,Z992⟩,⟨(R u23 Z1167 23),Z2651,(R (R (R Z4766 u8 8) u72 72) u78 78),(R u23 Z1167 23)⟩⟩,⟨⟨(R u1 Z100 1),Z1858,(R u113 Z2924 113),(R Z5377 u32 32)⟩,⟨(R u76 Z593 76),Z2175,(R (R Z3262 u95 95) u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨Z1016,(R u49 Z2505 49),Z3860,Z1016⟩,⟨Z1307,Z2678,(R (R (R Z4826 u8 8) u27 27) u72 72),Z1307⟩⟩,⟨⟨(R u76 Z181 76),(R u109 Z1931 109),Z2989,(R Z5753 u32 32)⟩,⟨Z772,(R u43 Z2244 43),Z3491,Z772⟩,⟨(R u86 Z1124 86),(R u49 Z2525 49),(R (R (R Z4012 u8 8) u32 32) u72 72),(R u86 Z1124 86)⟩,⟨(R Z1354 u92 92),(R Z2757 u22 22),(R (R (R Z4864 u8 8) u32 32) u72 72),(R Z1354 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1673 u92 92) u95 95) u128 128),(R Z2837 u87 87),(R (R Z5060 u15 15) u78 78)⟩,⟨Z341,Z2028,Z3067,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨(R u86 Z927 86),(R u45 Z2331 45),Z3710,(R u86 Z927 86)⟩,⟨(R u23 Z1155 23),(R u113 Z2603 113),(R Z4580 u32 32),(R u23 Z1155 23)⟩⟩,⟨⟨(R u65 Z63 65),Z1780,Z2870,(R (R Z5253 u15 15) u27 27)⟩,⟨(R u76 Z500 76),Z2081,(R (R Z3181 u30 30) u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨Z997,(R u109 (R u107 Z2420 107) 109),Z3810,Z997⟩,⟨(R u86 Z1238 86),Z2662,(R (R (R (R Z4774 u8 8) u15 15) u32 32) u72 72),(R u86 Z1238 86)⟩⟩,⟨⟨(R u65 Z126 65),Z1869,Z2946,(R Z5611 u32 32)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z2202 u108 108),Z3357,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩,⟨Z1022,(R u113 Z2509 113),Z3873,Z1022⟩,⟨Z1316,(R u49 Z2682 49),(R (R Z4836 u8 8) u72 72),Z1316⟩⟩,⟨⟨Z194,Z1956,Z2993,(R Z5765 u32 32)⟩,⟨(R u76 Z809 76),(R u43 Z2250 43),Z3498,(R u76 Z809 76)⟩,⟨(R u86 Z1131 86),(R u49 Z2529 49),(R (R Z4122 u15 15) u78 78),(R u86 Z1131 86)⟩,⟨(R Z1359 u92 92),(R u86 Z2770 86),(R (R Z4868 u8 8) u72 72),(R Z1359 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u49 (R u1 Z1688 1) 49),Z2843,(R Z5084 u78 78)⟩,⟨(R (R Z350 u72 72) u87 87),Z2044,(R (R Z3099 u108 108) u128 128),(R (R Z7248 u30 30) u92 92)⟩,⟨(R Z983 u87 87),(R u45 Z2336 45),Z3758,(R Z983 u87 87)⟩,⟨(R u31 (R u23 Z1159 23) 31),(R u113 Z2614 113),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u31 (R u23 Z1159 23) 31)⟩⟩,⟨⟨(R u65 Z67 65),(R u107 Z1818 107),Z2878,(R Z5298 u15 15)⟩,⟨(R u107 (R u76 Z547 76) 107),(R Z2100 u72 72),(R Z3206 u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨Z1002,(R (R Z2458 u16 16) u64 64),Z3817,Z1002⟩,⟨Z1254,Z2669,(R (R (R Z4781 u8 8) u15 15) u72 72),Z1254⟩⟩,⟨⟨Z141,Z1876,Z2962,(R (R Z5616 u32 32) u63 63)⟩,⟨Z618,(R u43 Z2213 43),Z3380,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩,⟨Z1031,(R u113 Z2513 113),Z3878,Z1031⟩,⟨Z1327,(R u113 Z2708 113),(R (R (R Z4846 u8 8) u27 27) u72 72),Z1327⟩⟩,⟨⟨(R u65 Z221 65),Z1981,Z2997,(R (R Z5778 u32 32) u63 63)⟩,⟨(R (R Z827 u72 72) u78 78),(R u109 Z2314 109),Z3585,(R (R Z827 u72 72) u78 78)⟩,⟨(R u86 Z1140 86),(R u113 Z2550 113),(R Z4234 u15 15),(R u86 Z1140 86)⟩,⟨(R Z1410 u92 92),(R u86 Z2779 86),(R (R (R Z4875 u8 8) u63 63) u72 72),(R Z1410 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13783 ok13783)
