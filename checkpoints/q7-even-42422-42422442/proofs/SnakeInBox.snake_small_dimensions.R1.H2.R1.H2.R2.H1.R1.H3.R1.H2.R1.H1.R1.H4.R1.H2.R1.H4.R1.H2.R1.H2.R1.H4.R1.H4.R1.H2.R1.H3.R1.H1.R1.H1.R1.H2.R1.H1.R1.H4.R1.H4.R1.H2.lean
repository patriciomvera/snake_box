import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s11384 : Store4 := (node (node (node (node (node (lf 1106053) (lf 59928551661581) (lf 1335392) (lf 1106053)) (node (lf 112709673787525) (lf 14564270233) (lf 900812289282998300) (lf 112709673787525)) (node (lf 3959676955) (lf 16846266603) (lf 1032288) (lf 3959676955)) (node (lf 130303739125901) (lf 3490133) (lf 97867541135396) (lf 130303739125901))) (node (node (lf 9463472261) (lf 1712209) (lf 711647907975233552) (lf 9463472261)) (node (lf 1140957193) (lf 6510321693) (lf 109959619084316) (lf 1140957193)) (node (lf 10671538318) (lf 16577896691) (lf 116556554829908) (lf 10671538318)) (node (lf 7852040213) (lf 3506553) (lf 7852040213) (lf 7852040213))) (node (node (lf 40133852274697) (lf 941365585509941392) (lf 819734303461523472) (lf 40133852274697)) (node (lf 5704491029) (lf 1925351) (lf 837756398552432670) (lf 5704491029)) (node (lf 1035920284480454790) (lf 135805928259766) (lf 129751768203276) (lf 1035920284480454790)) (node (lf 1523884) (lf 13087473688) (lf 1523884) (lf 1523884))) (node (node (lf 2885787659) (lf 2023623) (lf 10201333784) (lf 2885787659)) (node (lf 12282159251) (lf 15906676901) (lf 100067101294636) (lf 12282159251)) (node (lf 10994736873683535806474) (lf 3375389) (lf 129753378816036) (lf 10994736873683535806474)) (node (lf 8412634141899923931268) (lf 819744752982736926) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 1597573) (lf 130305886822541) (lf 1597566) (lf 1597573)) (node (lf 918828891447050372) (lf 614427) (lf 92367432777756) (lf 918828891447050372)) (node (lf 12550627475) (lf 1941613) (lf 837769594705231926) (lf 12550627475)) (node (lf 1062944631225090188) (lf 3539291) (lf 9003074047650059616292) (lf 1062944631225090188))) (node (node (lf 10000375941) (lf 53331750412361) (lf 79171279880208) (lf 10000375941)) (node (lf 114908697043081) (lf 8389369933) (lf 8322285596) (lf 114908697043081)) (node (lf 1400995) (lf 8389566549) (lf 6125057697579801018376) (lf 1400995)) (node (lf 1107986125593821334) (lf 3416479) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 110511187370119) (lf 134704738771093) (lf 918813495263854608) (lf 110511187370119)) (node (lf 116558434312338) (lf 1925315) (lf 86869740879902) (lf 116558434312338)) (node (lf 2751782949) (lf 8389615675) (lf 97865930522636) (lf 2751782949)) (node (lf 8523276319) (lf 107212987154460) (lf 8523276319) (lf 8523276319))) (node (node (lf 13624254603) (lf 1777753) (lf 819738703521300504) (lf 13624254603)) (node (lf 1261056275853262868) (lf 7449944167) (lf 918828890439909420) (lf 1261056275853262868)) (node (lf 1053944578863022218) (lf 3522845) (lf 134151828045866) (lf 1053944578863022218)) (node (lf 57729796874309) (lf 954870333990141982) (lf 57729796874309) (lf 57729796874309)))) (node (node (node (lf 1597575) (lf 8707800064226900869260) (lf 13087244384) (lf 1597575)) (node (lf 87420906365067) (lf 2056413) (lf 12482723868) (lf 87420906365067)) (node (lf 1279072873654468628) (lf 1067481769849749676) (lf 918836585008037946) (lf 1279072873654468628)) (node (lf 102816619585683) (lf 3490145) (lf 129754318340146) (lf 102816619585683))) (node (node (lf 13221666949) (lf 53331750395921) (lf 6862900443329807499280) (lf 13221666949)) (node (lf 114358941221000) (lf 14832795852) (lf 756691607138664478) (lf 114358941221000)) (node (lf 1026915284316102818) (lf 134706416615636) (lf 127552476479496) (lf 1026915284316102818)) (node (lf 12550824091) (lf 3359103) (lf 12550824091) (lf 12550824091))) (node (node (lf 92919001391241) (lf 1098999269854716052) (lf 6715326495137909162008) (lf 92919001391241)) (node (lf 1237015) (lf 7047258181) (lf 6863008542915004121128) (lf 1237015)) (node (lf 7046766629) (lf 138004951548090) (lf 114358739402766) (lf 7046766629)) (node (lf 1663171) (lf 102265520603164) (lf 1663171) (lf 1663171))) (node (node (lf 13624500363) (lf 5973385241) (lf 83571340443672) (lf 13624500363)) (node (lf 972861642219094152) (lf 16040911015) (lf 12214845494) (lf 972861642219094152)) (node (lf 7315234859) (lf 3244337) (lf 1900648) (lf 7315234859)) (node (lf 8560262142083443769480) (lf 92369916493864) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 1597587) (lf 936862535504150670) (lf 5829855753602429288464) (lf 1597587)) (node (lf 927828394254614662) (lf 137453719077018) (lf 100063880069148) (lf 927828394254614662)) (node (lf 1302559) (lf 1941737) (lf 918844281589432392) (lf 1302559)) (node (lf 1089973376418857106) (lf 3252619) (lf 134155988795496) (lf 1089973376418857106))) (node (node (lf 10134610055) (lf 14027448465) (lf 774698309201002512) (lf 10134610055)) (node (lf 801725406134829203) (lf 1892581) (lf 102265185058846) (lf 801725406134829203)) (node (lf 100616656707719) (lf 1040503) (lf 90169349013516) (lf 100616656707719)) (node (lf 102816351084699) (lf 13087408144) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7379382255801213173892) (lf 581655) (lf 756688308737998872) (lf 7379382255801213173892)) (node (lf 10671562903) (lf 15638241477) (lf 837761897989619752) (lf 10671562903)) (node (lf 92919873962120) (lf 3522833) (lf 129752305074196) (lf 92919873962120)) (node (lf 97926681115943859833552900) (lf 13087014940) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 42334217805837) (lf 729161) (lf 86869740339228) (lf 42334217805837)) (node (lf 118757524668552) (lf 13282128667113555558440) (lf 14227865684) (lf 118757524668552)) (node (lf 7315234829) (lf 3391821) (lf 134154378182736) (lf 7315234829)) (node (lf 13758980235) (lf 13423370312) (lf 13758980235) (lf 13758980235))))) (node (node (node (node (lf 1138821) (lf 100344237589254090412032012) (lf 1597536) (lf 1138821)) (node (lf 774698310208405636) (lf 1007709) (lf 918826688060915740) (lf 774698310208405636)) (node (lf 10671579283) (lf 15906726059) (lf 1032316) (lf 10671579283)) (node (lf 11611185293) (lf 3539285) (lf 127554355527716) (lf 11611185293))) (node (node (lf 10000343173) (lf 44535523156041) (lf 9663905808) (lf 10000343173)) (node (lf 5435957261) (lf 6241820749) (lf 112158508154908) (lf 5435957261)) (node (lf 352291) (lf 16846332147) (lf 8456732768) (lf 352291)) (node (lf 100617260679318) (lf 3219847) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 84122371432583) (lf 1744981) (lf 819734305340571664) (lf 84122371432583)) (node (lf 117108257235091) (lf 1990887) (lf 900806793335734302) (lf 117108257235091)) (node (lf 8486322021408760414342) (lf 206716105818200) (lf 134149814779916) (lf 8486322021408760414342)) (node (lf 3959873567) (lf 918841536568459288) (lf 3959873567) (lf 3959873567))) (node (node (lf 9597722763) (lf 1630359) (lf 10201563160) (lf 9597722763)) (node (lf 12282224791) (lf 16443547845) (lf 11543511084) (lf 12282224791)) (node (lf 1053944578930204834) (lf 3391773) (lf 1359910) (lf 1053944578930204834)) (node (lf 13490512007) (lf 878301993499017246) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 1138823) (lf 130306960629901) (lf 112163273048140) (lf 1138823)) (node (lf 918828891648401540) (lf 1007643) (lf 11543085084) (lf 918828891648401540)) (node (lf 12550627467) (lf 68726792233005) (lf 100063880413238) (lf 12550627467)) (node (lf 3020234769) (lf 3375457) (lf 127554489745446) (lf 3020234769))) (node (node (lf 11074117765) (lf 53331750412305) (lf 79173158928400) (lf 11074117765)) (node (lf 79724123619464) (lf 6241755165) (lf 8456503324) (lf 79724123619464)) (node (lf 1466531) (lf 1024117) (lf 8560027915313891016712) (lf 1466531)) (node (lf 135252212498582) (lf 3441021) (lf 135252212498582) (lf 135252212498582))) (node (node (lf 84122371432581) (lf 134705007206549) (lf 918813497142902800) (lf 84122371432581)) (node (lf 954846693886673028) (lf 1925283) (lf 86869875097630) (lf 954846693886673028)) (node (lf 2751782921) (lf 8523833403) (lf 127552744914956) (lf 2751782921)) (node (lf 565315) (lf 92369915805724) (lf 565315) (lf 565315))) (node (node (lf 10403045515) (lf 6510288981) (lf 837753100017549336) (lf 10403045515)) (node (lf 84122774184073) (lf 16577798375) (lf 102266795671606) (lf 84122774184073)) (node (lf 1417261) (lf 3359007) (lf 1458226) (lf 1417261)) (node (lf 128106595131529) (lf 107212987695134) (lf 128106595131529) (lf 128106595131529)))) (node (node (node (lf 1204363) (lf 8707854109071898083468) (lf 13087260768) (lf 1204363)) (node (lf 711647915559436422) (lf 1810587) (lf 13825064988) (lf 711647915559436422)) (node (lf 1279072873654468620) (lf 1957999) (lf 102262903668794) (lf 1279072873654468620)) (node (lf 133603213631667) (lf 3514795) (lf 134152364916786) (lf 133603213631667))) (node (node (lf 13221798021) (lf 53331750363153) (lf 711647914283483152) (lf 13221798021)) (node (lf 10403094675) (lf 1585320401323098192) (lf 756691607272882206) (lf 10403094675)) (node (lf 8412490009117514285188) (lf 16443654372) (lf 134149546344456) (lf 8412490009117514285188)) (node (lf 16845856947) (lf 3383707) (lf 16845856947) (lf 16845856947))) (node (node (lf 110511187435657) (lf 1098997070629994644) (lf 711652312329994264) (lf 110511187435657)) (node (lf 2080579607) (lf 6778560549) (lf 819747497601056808) (lf 2080579607)) (node (lf 7046766601) (lf 1711436586065756252) (lf 1212436) (lf 7046766601)) (node (lf 1613893) (lf 116559171977244) (lf 1613893) (lf 1613893))) (node (node (lf 1155085) (lf 6510288969) (lf 756691601501437980) (lf 1155085)) (node (lf 118757524684948) (lf 16577781927) (lf 12483035194) (lf 118757524684948)) (node (lf 24741897609229) (lf 3547567) (lf 1933420) (lf 24741897609229)) (node (lf 5302231115) (lf 92369916510248) (lf 5302231115) (lf 5302231115)))) (node (node (node (lf 7158066364012550996100) (lf 1071971074416656526) (lf 6346364587667236257808) (lf 7158066364012550996100)) (node (lf 1187857) (lf 6510321749) (lf 100064014286876) (lf 1187857)) (node (lf 1288046537603203086) (lf 1941713) (lf 109959485063240) (lf 1288046537603203086)) (node (lf 3422855189) (lf 3408249) (lf 134156257230956) (lf 3422855189))) (node (node (lf 11208351879) (lf 14027432137) (lf 116557896908816) (lf 11208351879)) (node (lf 1220629) (lf 1925349) (lf 10603986974) (lf 1220629)) (node (lf 127005875314855) (lf 974903) (lf 93467883945996) (lf 127005875314855)) (node (lf 138001260109995) (lf 107212048171024) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 7379454313395251101828) (lf 974871) (lf 94568200896536) (lf 7379454313395251101828)) (node (lf 10268893319) (lf 15638241445) (lf 92367299018792) (lf 10268893319)) (node (lf 127554691580068) (lf 3408153) (lf 134150351650836) (lf 127554691580068)) (node (lf 117111747322053) (lf 13087244316) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 95117487743115) (lf 729113) (lf 86869874556956) (lf 95117487743115)) (node (lf 1269787) (lf 15638012073) (lf 14228095060) (lf 1269787)) (node (lf 11611234469) (lf 3359055) (lf 91270471270436) (lf 11611234469)) (node (lf 13893197963) (lf 13691805772) (lf 13893197963) (lf 13893197963))))) (node (node (node (node (lf 1204357) (lf 100344827939109294114947084) (lf 1335420) (lf 1204357)) (node (lf 918813498284261508) (lf 761883) (lf 92365419511836) (lf 918813498284261508)) (node (lf 10671579275) (lf 16040943787) (lf 837769592691966006) (lf 10671579275)) (node (lf 15906218149) (lf 3359067) (lf 129753378816036) (lf 15906218149))) (node (node (lf 11074084997) (lf 53331750412365) (lf 819734300642738192) (lf 11074084997)) (node (lf 10035389073414974177288) (lf 8389369941) (lf 112158642372636) (lf 10035389073414974177288)) (node (lf 1351843) (lf 16443662515) (lf 93467615510536) (lf 1351843)) (node (lf 135252212596902) (lf 3375485) (lf 135252212596902) (lf 135252212596902))) (node (node (lf 92918464454791) (lf 12544308438262711230532) (lf 837748701971038224) (lf 92918464454791)) (node (lf 117108257235077) (lf 1892547) (lf 918821191845249054) (lf 117108257235077)) (node (lf 1035927981061849222) (lf 206716105719896) (lf 90169349013516) (lf 1035927981061849222)) (node (lf 8523309111) (lf 954870333587488792) (lf 8523309111) (lf 8523309111))) (node (node (lf 10403029131) (lf 2023575) (lf 10201579544) (lf 10403029131)) (node (lf 12282159239) (lf 16443547813) (lf 11543740460) (lf 12282159239)) (node (lf 1053936882281627786) (lf 3440925) (lf 1392682) (lf 1053936882281627786)) (node (lf 13893165191) (lf 837759151492251678) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 1204359) (lf 8707854109071898132676) (lf 116561319559252) (lf 1204359)) (node (lf 1171471) (lf 1558312547454107674) (lf 837764092583575580) (lf 1171471)) (node (lf 1279038238836817932) (lf 15906726093) (lf 100064014630966) (lf 1279038238836817932)) (node (lf 167128720539664) (lf 3408225) (lf 134151559610406) (lf 167128720539664))) (node (node (lf 13221601413) (lf 53331750395977) (lf 79173293146128) (lf 13221601413)) (node (lf 114358941237388) (lf 8389369885) (lf 8456732700) (lf 114358941237388)) (node (lf 3020234789) (lf 958549) (lf 91268592222216) (lf 3020234789)) (node (lf 1531963) (lf 3506557) (lf 1531963) (lf 1531963))) (node (node (lf 92918464454789) (lf 1098999269854716100) (lf 10200776728) (lf 92918464454789)) (node (lf 116558232961156) (lf 1990851) (lf 94569274638376) (lf 116558232961156)) (node (lf 7046766631) (lf 16846315707) (lf 129751768203276) (lf 7046766631)) (node (lf 1614019) (lf 1597468) (lf 1614019) (lf 1614019))) (node (node (lf 11476787339) (lf 5973385289) (lf 918817895323631640) (lf 11476787339)) (node (lf 119307280490633) (lf 15638257863) (lf 12214599734) (lf 119307280490633)) (node (lf 3020251173) (lf 3195179) (lf 1605700) (lf 3020251173)) (node (lf 8560262142083443769540) (lf 89620801880094) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 1335435) (lf 12322785372643846045710) (lf 13087260796) (lf 1335435)) (node (lf 7600770206283894702214) (lf 2056395) (lf 786460) (lf 7600770206283894702214)) (node (lf 10478164980977407000588) (lf 1958125) (lf 102263037886522) (lf 10478164980977407000588)) (node (lf 1089973376620322978) (lf 3539297) (lf 127556503011396) (lf 1089973376620322978))) (node (node (lf 9597689991) (lf 14027448525) (lf 711647914417700880) (lf 9597689991)) (node (lf 12013707411) (lf 193520556802136) (lf 94568603549726) (lf 12013707411)) (node (lf 1026913085091496068) (lf 16443654356) (lf 78074720927756) (lf 1026913085091496068)) (node (lf 12550758555) (lf 107212047613968) (lf 12550758555) (lf 12550758555))) (node (node (lf 110512261177481) (lf 1098999269653250196) (lf 711652312464211992) (lf 110512261177481)) (node (lf 3691192343) (lf 15906709733) (lf 819747499480105000) (lf 3691192343)) (node (lf 92919941079177) (lf 1711436586065690716) (lf 90169885884436) (lf 92919941079177)) (node (lf 46734412161093) (lf 116561319460892) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 24740957921293) (lf 794713) (lf 10603446300) (lf 24740957921293)) (node (lf 972861642219094152) (lf 15503777959) (lf 12483264570) (lf 972861642219094152)) (node (lf 3020201997) (lf 3195205) (lf 1949806) (lf 3020201997)) (node (lf 13893214411) (lf 13087719478) (lf 13893214411) (lf 13893214411)))) (node (node (node (lf 1089541) (lf 1071971074416623758) (lf 83572547584016) (lf 1089541)) (node (lf 1140973581) (lf 6510321741) (lf 109957605818396) (lf 1140973581)) (node (lf 87421510402190) (lf 1908945) (lf 927853681746493516) (lf 87421510402190)) (node (lf 7852154917) (lf 3424633) (lf 7852154917) (lf 7852154917))) (node (node (lf 13355835527) (lf 14027432081) (lf 9664462864) (lf 13355835527)) (node (lf 1946361877) (lf 1990885) (lf 10604216350) (lf 1946361877)) (node (lf 819747502366670982) (lf 16577880247) (lf 1146892) (lf 819747502366670982)) (node (lf 1126002723126591642) (lf 107212048400400) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 7379454317793767399558) (lf 2023641) (lf 7527046284777389129752) (lf 7379454317793767399558)) (node (lf 12282175639) (lf 16443613413) (lf 92367433236520) (lf 12282175639)) (node (lf 127554691580040) (lf 3424537) (lf 93469494558756) (lf 127554691580040)) (node (lf 125908377247941) (lf 13087260700) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 112709673787531) (lf 14564368585) (lf 11274616860) (lf 112709673787531)) (node (lf 2080612379) (lf 1049465172316979368) (lf 14228111444) (lf 2080612379)) (node (lf 11611234445) (lf 3391829) (lf 8560036937906308562980) (lf 11611234445)) (node (lf 1679437) (lf 13826023502) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1335429) (lf 130305886871693) (lf 1597564) (lf 1335429)) (node (lf 918828891648401546) (lf 1007691) (lf 92367298560028) (lf 918828891648401546)) (node (lf 12550660251) (lf 15772246187) (lf 837769594571014198) (lf 12550660251)) (node (lf 130303739076749) (lf 3391835) (lf 134151425392676) (lf 130303739076749))) (node (node (lf 13221568645) (lf 44535523155985) (lf 837748699420655632) (lf 13221568645)) (node (lf 79724190736521) (lf 6241820701) (lf 113258154016796) (lf 79724190736521)) (node (lf 1368227) (lf 2007157) (lf 1114120) (lf 1368227)) (node (lf 135252212596886) (lf 3391869) (lf 135252212596886) (lf 135252212596886))) (node (node (lf 92919001325703) (lf 12544308438262711230484) (lf 900799098633388048) (lf 92919001325703)) (node (lf 83572884127876) (lf 1990891) (lf 918821193858514974) (lf 83572884127876)) (node (lf 1384489) (lf 8523849851) (lf 93467883945996) (lf 1384489)) (node (lf 8523309087) (lf 107212585271320) (lf 8523309087) (lf 8523309087))) (node (node (lf 11476770955) (lf 135254427353238) (lf 819738703387082776) (lf 11476770955)) (node (lf 1253401) (lf 15369543845) (lf 11543756844) (lf 1253401)) (node (lf 8633913990596238000266) (lf 3490077) (lf 129753781469226) (lf 8633913990596238000266)) (node (lf 8486430125394151096454) (lf 918841536971112478) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 1335431) (lf 8117504253868195217548) (lf 116561319805012) (lf 1335431)) (node (lf 43432789811215) (lf 1810635) (lf 94566456066076) (lf 43432789811215)) (node (lf 10478164980977407000588) (lf 15906676941) (lf 900822186498523194) (lf 10478164980977407000588)) (node (lf 20401455120) (lf 3440993) (lf 9003074050948594499626) (lf 20401455120))) (node (node (lf 11074183301) (lf 44535388905489) (lf 6715326490739862650896) (lf 11074183301)) (node (lf 114358941237384) (lf 14832804045) (lf 756691605259616286) (lf 114358941237384)) (node (lf 774711505958748292) (lf 8389566549) (lf 8560036922513145774088) (lf 774711505958748292)) (node (lf 12550824107) (lf 3539325) (lf 12550824107) (lf 12550824107))) (node (node (lf 92919001325701) (lf 990910679573102740) (lf 900803493189877784) (lf 92919001325701)) (node (lf 116558434312324) (lf 8929278100447367282850) (lf 11275305000) (lf 116558434312324)) (node (lf 2751766537) (lf 16846250171) (lf 134149814779916) (lf 2751766537)) (node (lf 1630403) (lf 100066497314844) (lf 1630403) (lf 1630403))) (node (node (lf 11476885643) (lf 729173) (lf 83571340214296) (lf 11476885643)) (node (lf 84122707067016) (lf 15638257831) (lf 12214829110) (lf 84122707067016)) (node (lf 3020251149) (lf 3211569) (lf 1704016) (lf 3020251149)) (node (lf 7969930299079227113608) (lf 107212987924510) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 1597579) (lf 1071971074416656582) (lf 684626310076760080) (lf 1597579)) (node (lf 927820697673220230) (lf 1663131) (lf 1015836) (lf 927820697673220230)) (node (lf 1279072873654419468) (lf 1958097) (lf 102263038115898) (lf 1279072873654419468)) (node (lf 1089971177395601554) (lf 3211625) (lf 129757942218856) (lf 1089971177395601554))) (node (node (lf 11208302727) (lf 14027448521) (lf 756683910691487760) (lf 11208302727)) (node (lf 12013756563) (lf 193520556802128) (lf 7527046288075924013086) (lf 12013756563)) (node (lf 1026915284114751620) (lf 16443539668) (lf 81373255860236) (lf 1026915284114751620)) (node (lf 16845856939) (lf 878288798419763216) (lf 16845856939) (lf 16845856939))) (node (node (lf 110512261243017) (lf 729111) (lf 756688308603781144) (lf 110512261243017)) (node (lf 10268893331) (lf 16443580645) (lf 837761896110571560) (lf 10268893331)) (node (lf 128104447385737) (lf 1720444884832141422) (lf 97866467393556) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 10939531292) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 42333143965709) (lf 6510288921) (lf 86867861291036) (lf 42333143965709)) (node (lf 118757524684936) (lf 7047028777) (lf 13690994764) (lf 118757524684936)) (node (lf 7315234853) (lf 3227973) (lf 1998964) (lf 7315234853)) (node (lf 15772262603) (lf 13087752250) (lf 15772262603) (lf 15772262603)))) (node (node (node (lf 4630814725) (lf 1071970524325265550) (lf 6715299469142098378768) (lf 4630814725)) (node (lf 5435957263) (lf 8389402717) (lf 109959484866588) (lf 5435957263)) (node (lf 10671571094) (lf 130857723298000) (lf 112158508318796) (lf 10671571094)) (node (lf 7852154901) (lf 3449251) (lf 7852154901) (lf 7852154901))) (node (node (lf 11208417415) (lf 14027399313) (lf 6863008529720864587792) (lf 11208417415)) (node (lf 5704458261) (lf 1876163) (lf 819742001921966110) (lf 5704458261)) (node (lf 1035927981128999074) (lf 16577781943) (lf 114358605185036) (lf 1035927981128999074)) (node (lf 1532077) (lf 107212048416784) (lf 1532077) (lf 1532077))) (node (node (lf 7379454317793767399556) (lf 1777815) (lf 102264782405656) (lf 7379454317793767399556)) (node (lf 10671546515) (lf 15906676933) (lf 92367433465896) (lf 10671546515)) (node (lf 127554691563656) (lf 3490073) (lf 1343524) (lf 127554691563656)) (node (lf 117111747289221) (lf 13087522846) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 95117487743109) (lf 14564368537) (lf 819747494782369820) (lf 95117487743109)) (node (lf 3959660571) (lf 7449960491) (lf 1015904) (lf 3959660571)) (node (lf 15906218155) (lf 3424597) (lf 9002776810074652622884) (lf 15906218155)) (node (lf 59928820162629) (lf 14228676692) (lf 59928820162629) (lf 59928820162629))))))
set_option maxRecDepth 524288 in
private def p11384 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16a0c6c0370281043e07e82a1021d048e2c381510b31018603082ff031a0db4091406b816601ac00d465784e6195a330c27f00960314078452982a205340a985288bc3005c004808882630b94098406580ca187a2c4c3630bc115fe2bf81710b11013e02780470035164e00980cc805b019401680828aaf164c2ab81a10b01197e1708130850b00a40664117855601e408a410d821a0a1408b42eb85d60d0232ec29d0565196e01782548cb300bc019824e8caf0a7c15940e984f603a2179c32505c70b741994031849a00c4128427d855e0952117c33305c6093a0fdc251049a02d4018c031018d07c611f81f0814b01dc11780a4830f07ec00d411f84fa0bca016c029005a093a081c02b030d037e08180df023d195611f80b08ca7037c2d1465181a618fa2edc0d50bb517b613785ec8c9f0cac2f4436f853e0dba2e4c5c9048d1936185835486df0cac1b7464b85ca04da2fcc3b10565061e1708187026d0e061c085be874f000c0b2436f874e17e21b6c36d06dd192607f82ad022518e615082750c7118b6150862c8c8f015c06e85aa8b5302f407440cf8b52180a064c0cf000a0322322c3290685190e17781448c830ca41a940598006016231fc0bd0bb518f6036801a860f019c0b24071860e01c40b241e185be078210ac361052e0dec08dc215023518ee16183328c73169415a432386460cca31bc08f0aa118d603180828c67037407b463181220e8a317c38d0b8f0d8c2e685c6840b0a1c102462d81fa0442315c1f3070918a613280f28c4f0144077425980a203da10ac259042917ce01681e0817f0a9405f85f28c4b0034063462381d2188612d83428c3f00a404145ed8c060cb42f6461d84f6177a1abc34706720d5a30dc013018d1866036830483ef07dc14c461780c602221d4c0e5075118462d4824486d70dac08d45e1871a0aca2e3c60506a50cde17181e0866b0cdc15e83348b8b0ab42e945af80660b9e17381368a57008c013824e876702ec12943a981c2006a1d1c27f0c210a9e15385c4873f0a6c2e3439d855a17821c9c2ad0b7d075e0a5852a82c304a42d74123824605820e5c1cb03ad07660e581d886cf0e4c1b3437587460dd21c4c39f07390e1e1d4838686f30ea41bc438587660e12146c38905190e161c2828c870f0e1c146461585ae0cca2eac27d055e17522dcc1290b7116ce09385b2826b049409a406f825201ba098c1250261050e0938142828b049c0a24141824e050209fc127027d04f6093813c83c307340f041e7839e079a0b4c12902d1058e094816282cf04a40b34165825205920ccc12b0331065e0958196832b04ac0ca459d825616720c0c1290301184e06b80f08c2303cc07b80c30bd5172e19785ca8c1f0cbc30745cb855a172a1c0c3810759172e1a980c10b95183e15685c48bd30d242f441a5834a0d4a2efc339068e0ab419583a706a50dce09285de86d30dcc1b4460d80ee14fa305c0810035182603b81128b8b03042e2430582520c12303c053047e02ba131c28100a602c40578063011200b401481ef04c603c21c0c39307010d661b9835886f70ecc1bd439982520e62302c28b05060442301c26f01820cb41538246874f0d0c0d2c1a5074d017e15680bd0bc2017c07445ed8bda0d0a300c3470bff0cac2f445fd81fe1782130c26304c2069a0fac1f50531170613a8203065a17020d2c3a90735068e0d18265034917ee1b38393075917e61a485f786560d4a2fac0dd04fe03ca2f9c329048d17c6149811c8bdf014c2d545ed86fa0e6a2f5c04b0086006a2eec0f701e6008c2ee45e984ea170e14f85c28bcf0cac1a145e584ea178e15082b48bc302f408845df85b604c22eec5dd006a04822eec11d05ea040c00d45cf8542173a2edc2a104ee173c074838f06bb0e7c1ae45d98052031c00980888baf0abc12845d583b609321c8c39307210d6e088805f86c60d6a02ec05d0002017a2e9c34906a50476071811e820b0e4c1b3811081230414048811c87630e2c1d983b08ba3038c2d145cf84ee0ad22e6c3a9074d172e1d5837f048d17261c08393075a0d4a1bfc39f06fd171e13582470b52080a2e2c24706fe0e7c1b281108b870d4c15a82fb85f60e9a1b1c3a906c517061a1839107260e822dfc34706a50dae1b583b306c10bd6082811e85e70abc0ed824e85970bd41798266816f0b1c16580b7033116f6014808886bf0e4c1af41818606019c0c0816681170b741884087810e000c04545bb85c60cca2dcc06d02c9081e103820b053116de01480c683c7078c00d45b58216042400d459f805604de0928136830704942cf403d807a099a097c1250056060c09745b3807605022d8c17b024a16c415d82bd035e066400981668b63049409b8003000a06bc0cc82c702cd0db61d1836c8b5f00040018141058205921ccc30302c9084e12f81aa8423084c147821086ef0e641bb45ad824a04ba099c12500660b9c0994305860a059214bc3b306d5083e14b820e8a5705340a4852a869b0d3c1a682ce86430c8419940f5850203d22d5c28101ed16a61c6837d87520df22d3c37f073e0d922d2c36305f70ea41c641f185f607c207cc307053103be07c825f01dd01be0da806f02cd168e083811e840709ac14d82b480d30a74118820280cb019403482988b430b2c15d859f805e04da2cec0b5032d) (ReplayFast.packedGroup 6 0xeec07f8275077a01fe1a4807e810b06b41408009002e07f404282cd057e07cc1ec83eb00ee099c149852f0662104420683290a8507ce0d682810012005c1fe81f30032004413a8613071a0d8c2ab83c9044a099c14980fb070e14bc1e9422586960f720d6c22507fa09bc20a81ad076a0eec07f807e835b105412181fd05620a8c13781f3035a0d4407d828d00fe0da41ec841100ee1922112c1fd04820ff4112827f044e14bc20a829304ce0d841e482ab076d089e1fe80170022046404a8227038e0efa113c2270c6d0896004801703fa021420683d5087608943064267823a099a205c1f30815099e06c82668ab70abc297455781fe15f22aac26b0b91055e0ab8557033a155204bc0170022036404b812086c3040407f83c8855707cc155857d070a0d8220ac34b069210520abc5570ab6066c2c3413582ae04d22b4c5cf017a18ba2aec2790bbd08a61fc822907f914ee0ac864302bd14ae2e7845a8a4b0cf40c981a687db0fb4273451580ee139c2d2810c8803196432543ed8b4a15f207cc0f9037909b6152826c85870b0c19f8199034d05460a8858a84db09b412343e585860bf21f0c13105fe16b2069c2ab01a50f3e16c85f282e305c42b242e784fe0932019c03302d60b9a19dc0250b59009e01381e082df05ac19d836f07a20f3c01283e102de149405083e50ad20fb403c832b08950fb6195842a87cb0b8419943e186de14f21e8c3d10a7605b429c43d182ea05bc2ae43cf82d6184419d433386660e5e163831086df05ac043433b82d60cec0438546867705e419bc16f0acd04ce099825285ff00cc32d42cf855a1932089c1130516165a106c2ad017a18220fbc5fb072504562fd811481a703f403b822701a504ae0958127034507be15781db041907ae06e81ab01ee03cc01bc03705fd078e0fb82ce83530c3c167410f8a560cda03fc2250cba0e5c1c5407b83d601ea02dc00b0006016a03dc2d905f9012614081e3003601240f74007800e014c2d580ef01ae145403f80cc800f014c2c7807b0256049c28a860700e6023420085ab01de174c0d480d1017606fc003810f079e070c1e84007800e005400783e107da0f9419d836e8803100403dc52900a6163c28a807b01b617ba1b5c2ab055a147a087c0fd06d6043a15bc363071a0ada270c6230abd00d607b80f3006a008c0354135804a0b6c09a44b5859a00240cc80cd0b52069a078c27f018a03c2154c2a900ee162432443838c0603041c1836902190dd62708375096908be13f82af045e175a17dc2fb0b890c16182800b028118ae2c1814d0af515562aa819f0b0d188e0a885708ba703642d544e7853a08c415b4397853a18aa059c0b3018d05ee16a82fc82cf001400181af02f6059c163819886f70c0c2dc436f84ea0dba1bac1c909cd00fe0d182c3067a00fa05cc109017108ae135822a85f309ec311429b853e174c1534211863a0c6410840cb80320024065429785b6060a0eec64b03ba04da143c34706a9093e14f85be8173064405c424585f60d52115c29b0489046e115808f06f60a5c14582870235077e0ef824e83970be40e58375072d19fe115829d05660e2c14b837b0cfd1a061a682988cff07cc047811a8a3b112c115851c819f033c101434585ee0d1219bc24f066e094233ec02f0b5919ee0c880cc8cf30d8c302467786560e241a1462d8bea02ec316467586560d0a1d0c32704a50e461c883a08ce70144058406f860601ba1c8c3910c410cbe152832e8ce30c240bc85468cdf0ca42f4464584de1912336c23d0161044e1558079022507760ee82548cd701d4089463b82ca06f2310c275054d16ee2da829886b7018c0584295866a0a54148832303ba0b7410642a7853e0ad212bc2570c41085612785bb04a1034e04781f3042a044a02fc0fd01a609ec02f40f584de0cb407a40e986b603a207ac0fd054d015e06e805701e9165e154864c8a430cac196852083c7073c0f142df8672179a0f6c2df05aa07b22cac2b90c75152e15f82cd0665099e16282cd0682099a1a8c2cd059207441a842018b2e152c1008594862f087c18b82188cab06ac0d1833d033114560298654807f050401f81a6808b011409c81588a1b072427645058a0a071c0e1850c8a0b14540e485048cd30b8409a466784ba097c0d3466585760b1c1994663864a0a0a26bc1c309ad18a609685868c130cac3044613844a1972308c2e1026d183e13a829d065a17222e9c2fb0ba5084e12e8212828b0ae40a2460984ea0ad41c7838906ba188a1a1c33b0685172e01b805a8b9308b40ea861105650a0e172833281e314ac078420585060812133c1cf04cd01ee03d807f0035163e13f80c30c2515fe2bf817702da163a05cc0d7017116a612e8628835303740d480f6870f0a8c1c343d387a60f5400d43e381ba09621f0c3e107c6006a2bec2ab0c1109c606a85a8817f09c405f421d81b2168a0f2c26f0af9061e10e821b03ca061a2bec60f0516172a048c0d901ee02442f541a984ba06a2197c32f0b9114be0e682cd057e09fc199824c86a30d4414c40eb81d6099a294c23f0cc5075e29481d70afa053c2974663839a073c029828103dd151e2a681710a8d17f62d285fc8b830ce42e040998002000c04c4405880a101c167436d85820592030c16f00c1050e1778142807700ec09e42ff8046)) (q (ReplayFast.packedGroup 6 0x454264855d098502de15e8396811b1404230821d0a1a12ea03ec0d7074500662308501000e006411d808d00fa07241c1850b016e0b4a03ec34701fa01f422482cf03920afc1d6844105a60d9c2fa80bb022d02360038461011a03b4264408d8032001c11d816b010e118404680ed82d6024e10e81c0811b05ac262832b0616153c0f7854c803310f427f800708c2140403e82ad000e1404046801901da0b4a00cc07504fe156c2fa80bb05160cac049812b00321302046c08d097503d613f85af08020b9a076c0c103c9036e05a828480fb0cac0fb81da80d701f41d180d701b60b32024c1cd0091006606c85dc800f13fc00c805f09c6006400380f505a5001e00c81bf01da1404282806b000e071c08241698a36089c26d41058a261574287406b81fa071c2228513055a0d1c195835300d60eb415783670afa1442076c46f038e11aa05bc0fd09fe10f4195806b07260abc1d6827909ed02960d881a680d70ab4195839300d60eb405d8104803309bc00c408d8a02023410e84f2811b071427640198032138a035c27f01ba0294128833d064a069a01ac3390bd9006612b82a308c212ec06e811d025617c406f82f501c6048432a813906620064027803500d60a140768667005e02dc0af816901190cc613f852f0069095e15184ed04ae1402151c4610517087425d41ab867e06aa0eec1d903b90a0632884bc84df03a427f4257838a13ca123c32b072508ee03a8330805b021c157802c83f3087c27a41f3843e11420f2c26f0652091a0c3c217030d04ce33e813282ff05f415140a7814e0792045c17f0115073613f81cc8033006425a41ef85ba0cca0edc2ad03e5042e04381de81ff042c0fc868081d30cac07f80bd05160a04074839b04ad02e606180b8809308ec0f781f9023e076c11d80c300910a260048239042d074e2f98252839b03140e640778cf20e32034c4e70a2a0fb4034838d01760a2c0e985cd07420d4a034c07709ce0fb41c6828906f201a20f1c34d03c50cde0d781a6866301e42244317802e006a07bc0db008603da189c127024a0562123c381048d03fe15680bd01fd0bee06d80f685f30d6c05741138b9a0d8c08942d385a613e20d4c30d03510b4e16984fc85cb00bc33d42d38c0213ea088c11101f60472166c07d0c15038e2e880e2833705440cd80250cd10b2e057802101590b2615e83e4858b00040058088842f073c0e88217001108660e781d1001208e410c426380ce098a10cc2170c3201c410c40ab820602ac30842c380260014044426380420222055c025015508fe11f8262857f030430185a7022d03ae07680ea856f05b403381de82ef16040bb859082e305c42b942b3805200ac0ab42b18b5a19f4025416d82e205b40b8856682db05b42b041df83be15840ba854082ab00940aa85ac849b100412642ab8026001404142a98006164a151c0670b790a7601180c6853705e42c2418d85ca167a09bc2cb0319038e06f80e3024204dc16185b2851b12cc22c805f09bd012e02580ee83870a3414d84d90962070c26a429b84ea0cac153829b071e19dc268428d89a6135c257404f809e03ba074c2ad01d10696152834706720ca40d2864482c70594038816302160a62140c2ad0b8d05ce0b885410ace05cc2b0418585c206140c1427d85420adc086427b82820004312427986ce15f20d5c13b035508de001861a843f09d419583910685062616c82d70499045606e85ee81ff0cac2fb83ad07560d7c1c482f8814b09fc10a4093855a03fc08a85c4811b0c640c440418ce20cdc2a34017839e00240e88403080e09ec110840904fa0c4c10f808d04ea0a7c159839506b208e41dc823707f208d41fd8017079a09e405283f7008208741e04017801209ec11c81d1039e004600b801101260c5a13ec29f04ea17e41ab427b881200240e781d1042e0c4c2018275080e0a9c1d8835684f308c41544267853a155200fc2d3003d0906150836a80df05fc03742298b660b042dc41dd855e0772113c2790689089613d85e683e301540f841d9805e031a00fc01f03b107ce07e866a83cb008431a4133826204ca0efc17702f214e20e6c2af03bd066e0cd852d02a6162a0cdc14b029a14c20a8c151029218aa0a8c1510af5022e181808a8333066c2b5413781c61952066c2cd03310216066801b01b60e8a004c009079a0ff409b8084835b037413f8258826f0b2416682c5057e101407e81ad0a9617941c68363039a033c2ff83470c0a04dc20741ad8822104c156834703ca0cac20685bf0ab60e942058384826f09fc1d9408580120f341e0805f010901fe150856880130f7c03f8009043a0fda004c07f00120fda065c0c704a900262e88009059a006415f81ad03e6065c06581bf026e055a0f9c2cd057e0cc20d6c5a304be04060e680090032031c2a5825281a7065c0de408585920b3416282bf080901fe201808507fa0f3404b83c7054203fc13a81cd0cde17a431083c5064e0e341b1807f02220f0c05d827c812f173c15085fc80ff03fc03f4085879a021420481c707bd021604284030a520b2416682c5057e025c2f8852f04520fe41ff84050cae0ca417d4097881207141fa40858806021404b80d307ce0fbc2ad866f07d1034e0e38408810b0ff4042810101a609d40e3867f077d034e1ec80d3077502161fe8085076a) (ReplayFast.packedGroup 6 0xc6c3088103062a0c6410b8003004a0574058813b073205bc157820f00b102ce05981df02da06d40db81af00ce09843338165005a0aec33280f903e20abc2ec81d2816704ac14f830906360c5418c821702b6057c09c813b0042013402a85b500b207bc0f080770bb2094c13482a7071a1734089828702d101de1e8837b0159016609582af061e0c340d4834d03250086010816f035e0c0c1cc82610cce0c440f68058804304ac157830f061a00841a680b2807f00c406e827f07c604840798633007e03d402dc155055e068c0d7816e807f02ec01f804983be07e40b6403f8612188403b80fe8063048402d803f01ca012409080ed00620914070816d09c206bc131831d034608a405740ed8632138412240e5809200fc090802f014a05b413f802f01ee02e418a8319051203940828141033611f2072c12b059a0f42024c1210092016e09985ad0cbe04bc33381670081012602d803f009204ac09080e10bc2039409f816d035e019c0d181610751039602d803f0092048407082c5027e05b412381af067e0622070c12103be0f4418d81af015a08a40d1405b807e012409080dd04fe00bc07980bb00b5029613f863301ba06bc09b81a280b7016c03986390219016e09081df07a2041418d81af015a16cc0d1404982420abc02483e1006300c412e825f0cce029419b82470366087a018c2af047a04ac090810100b6099407280e100620b3433282950167058c1e8405b82020abc11e812b0242149410a8019018e02cc05a81a7067e078c0d4807902da03f418f4049847a04ac06e827f0cc202e407b802f0ab6006c16680ec807f00fc02d4037809200da02dc245031607da01fc121007e021c02d812102de06bc333813303be04fe18c84e10c020a3202dc03f006f048413f8133010e18cc06e80f3024205bc0ef81af06060c6c13081a3062207b401b403f855e0484024805b04be099409980310cca00fc10a82e3046e187c0b2817280b7149402482af0012016c33381a3034e085419f827a80b7149409581af0366016c0b680f1825e010202dc1210cbe06a419f822280930abc095812101ba09fc01780f10ab6149402d804905c6175202dc0dd0a4a18cc079812b024207ac2e5805b067e068c30f81a902e606ec0dc813e849b0cdc0b84247866e05b2122c601091102f6295838d06c6090405e845a8327064c0b181bc848318142ff40cb85fe032a11dc5af044e0a44149822d04a608dc0ec85a1016a18ea116c6650cc6192c1d381bc844f16bc12640fd835e03f40d1405f896e017c22e4225841a106a111c12103820cdc052816d02de087e10383d083f7180424741f980ce187a0f2c27704e6113a027c4e9009e10e20a6c1210915052e25082670949036606c8630826b16340a4814b029a161c29981350b3100c601881fb01c2069a0e8c2af05cd073e23384710392114a068c65101a106fe212800d0881011e00384288023011c17d4009839e07440088008824304840df81e48243048424a40bf84060e341be80bf089907de215842d0c0210a20f9c4c9019e11e20f2c069000d04860df812083bb003400341db839210c20bac069024312443278496823b1214241860f0901044628e8231045a111a07dc4ad08f2072424c40e3843e126a068c00d01a209dc00682a1056a0e3c1c480d1017a18fc2ed825b044a12fa068c1f308a500fe0c9803e812f0d8c0ba4069812e01a4071809701a1038e27a80978c9e003425c864f012e09d42f1838f07120e341b180e30cea180428440e38c5a033a04bc09709ea083422f8097812e03ea068c1c70a05033e06782d2819b07142174069801a12f2027c2a100d1003602780d1043a00340718110801b013c00680cc8223142410f851681c707e43008506819b140c10f84f0801b0d2c0e285ff09dd0006000800d0109013e068811d01b204842f8812b05420cc41698203071a0d8c07180d905ea037c095821d022202ec079804f019a199a0eac21f08d103ee327846281a3075407d85a301a218fa07dc5cf071e0d7413b8271012e13ac2e7838d06c6174408e80fb012e0e7427a41d588ca118c0d8c2750bbd05d61c6862081ff0a7c0ba4085810a031a00ac01501fd03e61a780f88337051c0cd41898282068a0bac2450c4105a6236805f098d028629380a10a7904fe0388298822f0a94320410585720b041884083820602c2010c0210106016411b811e80b3002c02c40fd85e20c12073c16b02c9035e01582ab03b903060b58082812b04f409f800b06d901e61578188807b01e423a403980da025401e80390129023e25284a10446129a03cc423011e124a03ac4a503aa1282011c07500f2112a00cc029004619b2003c00702d6070406085d10032035c07340e982f214f2060c0190182039c074850b03921322073c4cb00be148a06bc61d09fd0306003816b0382006405e80e70ca6154c0ec80c70abe00a40ba853c811b05d414d402f867616b401780ee80330064003803582d6070200cc019011a1744280800702d6118406b80fd018200d415883e30c4e09fc17286668183090408282d30182079415f851e820b045406e827f0bea096405d8339020a045c1b2836907120ebc1238168820b147c2ae8518806b140400c808d08c2001c082803505a5041609580dd0ab601ac1d1823d01db02b403683d081af))) (q (q (ReplayFast.packedGroup 6 0x2c003400f802e0052003c0070929002e007800d092e1804005400f8016000400780030c02073a007c00b0002180400180d101f5002e28185010002002c00181d48017000c10680e28003000400581ad05a6000c29081150c4e02ec003849d095212ac010826c801700ac000c0010016003c16981a50035003e24480cf09b9002e0168017001601ac005866d008608f405681cd0242007c01783d1002e01b403e800e8037000426d84df090e0034258800303921352005c00b0002048411f82d300460472005c01b001600be090802e8017048400f82b703be002c01d401b824208fc13f801b00960784129803f824207ba00dc121016e006c029859d007d014e0018006807f005c13f802d0186024400081c3002e09fc07b802d018a16d4090823f03c2030c04280b7020a07bc1a0831b062a0b9c17c828f052203ac0de81e7001e086a01dc121003e0adc04481de8037005c00083cb090a0364001847308fe07242444001824207040008003022a03740a38121003e00bc29280070952127409682f70656160c30a85868003048402f803b0002018c30b800b8b7a012a000c0170036011402f8121003e00040a3803b047e002c0a8805305860b240cb83cf058a00b401f82cb00ba16d417e81bd05ae0a442bf82e700b5017600b80010036011402f803b028e002c0a882ed024208fc16182c9032e0bac162802d059602bc2da81bd00ba0a44075827f021d014e082817a80170484162800a8077051c11e8053015e00ec029805f003600040eb8017005a01a4035833480a7051c000804300be014c005801b02a201c417e82d700d101c600d80010086017c00581510b2a01a600b802d0242007c18c806b00b615fa02fc01b0002015200dc001028e048400d801e807f0c7405481d68003005c0168147024200bc000805d00be054418e803f015a02c4036807d0bd500fe00b806b007d017e09081470129017619a805b028e048c0a1813480b70cb416940598aa606642af40578aa6157c0d0857680ab04841e8801e80a3067c2bb404f8ab216440cf859a809b001c23b403f82fe098c077403782ee02342a7819d0a8900b6016800707ad00b6090801f025204940b68125024e0c640ad819b07960fcc0d883f0801f005c094863c8017049c005813c8003003c021800101dd00ae0288313001704843138051000200ac29d81450305000600b800b000100ae0ae829702b1009e09081df003d008e067800680430dfc1d58347022d007e245801f06ea000c271401f801a138a00cc17d060d00260ce855e8007000c03480088007007c24b801f0ba2000c14084628007000c00f8115025600840d683e30c4e033c169866705520f6c24f8191010a183c00c84a28043007c01080cf05a6170425640218242139401780a502da0c6427084ce8037197c07840038006002600f84968007007c09084e50012033c090801b0006008200dc0cf003e048400d8023026600c432f825d04be0cdc020402389c20c64016401b801a12c432884568013007c09084e5004e033c13f81210c66002402d82268013033c2fa80c5017609fc008864701ba06ac00f800d0a4a04ac05c81210012006c15b831b062a06a4011816f06f609f40c38110804f00dc067401f803e00ac013803e808b04840e04027804e045400f82d3019e048419a8329008a052c11e804d07c6189c33980db0ccd0136244802f0c51011600f82d3065209ac12783ab07120b7a013c027007a00fe00f82d3019e02fa01ec1210125009e00f80cf0242009c245402b819e0532013c01f05a6033c05f8027003e0b4c067833506520e7c05d805704060e341be822b0b9a0e2c135824f0b8610b423d84a100ea046c11984a7046a15e2013c01f05a6033c101838d0b9a0ca4127842d0316122200fc121004e007c034864f0919007e00f8027024200ac0d680bd03f500ae01381210916009c090803d0179007e013803f0242133400f85af02660cec2d6867d0cbe04c41b9825504fe00ac15781fb00be08040a98526807f048400681fa807b0374292827f007e00f4117403f8c02013a00fc03f0136009c1218121099a13842af831d0632053c0a4856f0ae6149c2b182ef031e01ec1b8856d06ee07fc00f403f8242009c0fd80270242133401f852b044a0e34270855f06c60c740a782410ade149c05d823100ba047c02f403f84fe0374079803d8176025c120403181ae021a013c1750ba2048401385af006200f4070823b04ba097c33382130322198c0aa80cb055e05bc126831b010500f6090827f07c603d402d8632804f009c01f80310242008401e80450256077c0b682b7036e06bc10c82610cce01c40b281f101660aec332817f03a500f6022812b06360c5418c828902b6057c09d804d00aa16d40f2805906120a7c03b82a700e6029c161838d030e0de42e6828706aa1294047820480430084016c1df02da06dc0d786670059008618d83150632085c0ad815f02760082013c03101ba149413f83e3007e04ac09080270216037413f80f3018a004405c855b056e006a013c27f0c66191c06e81ab02560c6c18a82e3042e06a401382e7051e021c211816f06f6086c01e853501461542059c2af010216ea01fc03f00620484059800381c2000c0b840e18b5e06d40db81af045a199c12982370b420592001c1210b5e) (ReplayFast.packedGroup 5 0xa40db81af003e0024005802f0cca016a006c019001a037c01e81d8801b007c00e8033003202ec006804d0036015400f80070061008601584c880370b4c0f9802304d60cbc1a3847a801b004c00f8019030a010400d831f004202b4024800c80370064110801a805711e40688452804b11ec03f8454802300dc13f80108037013400f8185017615cc0bc827d08e9006600f8019062a013c00e8103003600ac01d8147004a16c401a404f80ae0bcc02c4019803e013c00c8058809f007401d85b102e100ee2b580510aa500de0628070806b02842ba856500c214f200bc0b1014207da009c013003e011418c8017035e006401d8040803300d402240178632007c00b8615003a0b1c01b8019005100de00f801d004d005e18c801f0026002402f803b009e05e400b853680270b6c16a82d70026007c0228029035e055c01b866702fe0acc033807901820004064401385b60b5c15e80530b3a0b6416a82bb003e00dc00985b7050a015600081d106dd004e00f801301ce00a2029c2d705b60af40ab8195006b06bc01440178a9e067c2a4400d801a10d200ac437001b011c0018015008e005c01a8417001a072420c4035808e005400b80d5008e18fc300842a802f10940df842f0ca2107a00ac047002a005c001800d0866072422140178c02011a00ac015008e087400184210392109200ac017002a00d406681c5037d00d60e38017802a011c21f8427001a076a00ac003008d001600f80050606005417082dd003e00d40d78008800b001400b8054800b005c00f802b004a00140b780b100ca08e404c4005803e00ac00282e100d6005401a8301020e174406940178206007c01a836f0002005c02981af0116055a029c103005100fe16e82e30646081c0354029803e0f440298001007e015c01480c7016a0022029c03f00ba007c02a836f00a6082c104805700d20a141738236807f007c01a805d05ba0bcc017803f064606f4084806d07a2018c02c406d803e00041e880590102031a02ec16d003d0126039809f014614d200ec05d003a010e0748572805f01241578334803b010c0a3802f003a00cc02e828300d607f418a831b042215bc2b6857500da15c203ac17f00de06040db8206801315dc004856a80e714fc04e855080e3030c18b406d85a207a417481ca80d705ac05b401f8242007a018c16b006101a60b5861e80cb05ac055406382d6019202fc16b052d01760b5818c80b705ac0b1405382d60aaa025c16b06f501260b581ee808705ac098403b82d6167a017c16b0c9500ae0b58610804305ac30c401b82d6197a00bc16b0bb100560b5831080170484024801e800f)) (q (ReplayFast.packedGroup 2 0x138419a824b04921654190803f03ea003c01c801100920052006c31b000600a400c8075003e012c0568049083a011c32881f68007006400180df007a0a742db81dd001a0c6c00b400d801a000c00c803d01be16dc0134003808a013400d800d005206bc001802100120c9c3008024803700640228001001a) (q (ReplayFast.packedGroup 1 0x640c28043000e01a41b7823703a20aa2000c0010032001c0054001800604640148013000a0c6c037800d008a06dc0d78001061e007c01680190012) (ReplayFast.packedGroup 0 0x7c0008033003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11384 : (runProg 5 (evenMask 217) (s11384,get4 s11384 0) p11384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h60 h64 h78 h87 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u94 Z1655 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1664 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1666 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1667 94) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u41 := (R (R (R (R Z6253 u16 16) u28 28) u80 80) u92 92)
  have u105 := (R (R (R (R Z6254 u16 16) u28 28) u80 80) u92 92)
  have u47 := (R (R (R (R Z6255 u16 16) u28 28) u80 80) u92 92)
  have u111 := (R (R (R (R Z6256 u16 16) u28 28) u80 80) u92 92)
  have u24 := (R (R (R (R (R Z7333 u16 16) u28 28) u80 80) u88 88) u92 92)
  have u31 := (R (R (R (R (R Z7354 u16 16) u28 28) u80 80) u92 92) u95 95)
  have good : Claims4 f s11384 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1962,(R (R (R Z4402 u23 23) u87 87) u112 112),(R u65 Z19 65)⟩,⟨Z286,(R u107 Z2277 107),(R Z5079 u78 78),Z286⟩,⟨(R u45 Z634 45),(R u113 Z2712 113),(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127),(R u45 Z634 45)⟩,⟨Z1131,Z3713,(R (R Z7434 u28 28) u92 92),Z1131⟩⟩,⟨⟨(R u65 Z62 65),Z2049,(R Z4751 u78 78),(R u65 Z62 65)⟩,⟨(R u24 Z365 24),(R u45 Z2333 45),(R (R Z5164 u78 78) u127 127),(R u24 Z365 24)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u113 Z2921 113),(R (R Z5855 u112 112) u126 126),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u26 Z1327 26),Z3863,(R u26 Z1327 26),(R u26 Z1327 26)⟩⟩,⟨⟨Z159,(R Z2097 u112 112),(R Z4844 u112 112),Z159⟩,⟨(R u26 Z478 26),(R u113 Z2511 113),(R Z5263 u112 112),(R u26 Z478 26)⟩,⟨(R Z985 u87 87),(R (R Z3047 u124 124) u127 127),(R (R Z6928 u16 16) u80 80),(R Z985 u87 87)⟩,⟨(R (R u94 (R (R Z1570 u78 78) u90 90) 94) u126 126),(R (R Z4068 u23 23) u87 87),(R (R u94 (R (R Z1570 u78 78) u90 90) 94) u126 126),(R (R u94 (R (R Z1570 u78 78) u90 90) 94) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R u107 Z2238 107),(R (R (R Z4974 u23 23) u87 87) u112 112),(R u1 Z200 1)⟩,⟨(R u107 Z554 107),(R u113 Z2555 113),(R (R Z5419 u23 23) u87 87),(R u107 Z554 107)⟩,⟨(R Z1065 u23 23),Z3451,(R (R Z7303 u16 16) u80 80),(R Z1065 u23 23)⟩,⟨Z1780,Z4206,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1988,(R (R (R Z4420 u23 23) u87 87) u127 127),(R u65 Z23 65)⟩,⟨(R Z298 u78 78),(R u45 Z2310 45),(R (R Z5087 u78 78) u127 127),(R Z298 u78 78)⟩,⟨(R u109 Z663 109),Z2734,(R Z5662 u127 127),(R u109 Z663 109)⟩,⟨(R Z1144 u88 88),Z3741,Z7484,(R Z1144 u88 88)⟩⟩,⟨⟨(R u65 Z66 65),Z2054,(R (R Z4763 u78 78) u112 112),(R u65 Z66 65)⟩,⟨Z392,(R u45 Z2337 45),(R (R (R Z5185 u78 78) u112 112) u126 126),Z392⟩,⟨(R u113 (R u65 Z875 65) 113),(R u60 Z2958 60),Z6779,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1410 u92 92),Z3875,(R Z1410 u92 92),(R Z1410 u92 92)⟩⟩,⟨⟨Z176,Z2197,(R Z4878 u112 112),Z176⟩,⟨(R (R Z508 u78 78) u90 90),(R u113 Z2516 113),(R (R Z5305 u112 112) u126 126),(R (R Z508 u78 78) u90 90)⟩,⟨(R u24 Z990 24),(R u45 Z3115 45),(R (R Z6982 u28 28) u92 92),(R u24 Z990 24)⟩,⟨(R u31 Z1591 31),(R Z4124 u78 78),(R u31 Z1591 31),(R u31 Z1591 31)⟩⟩,⟨⟨(R u65 Z227 65),Z2242,(R Z5001 u127 127),(R u65 Z227 65)⟩,⟨(R (R Z588 u16 16) u28 28),(R u49 Z2576 49),(R Z5487 u127 127),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1094 u87 87),Z3458,(R (R Z7330 u16 16) u80 80),(R Z1094 u87 87)⟩,⟨Z1849,Z4232,Z1849,Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1992,(R (R Z4704 u112 112) u126 126),(R u65 Z27 65)⟩,⟨Z328,(R u109 Z2316 109),(R (R (R Z5104 u23 23) u78 78) u87 87),Z328⟩,⟨(R (R Z694 u16 16) u30 30),(R Z2785 u126 126),(R Z5727 u112 112),(R (R Z694 u16 16) u30 30)⟩,⟨Z1292,Z3762,(R (R Z7693 u28 28) u92 92),Z1292⟩⟩,⟨⟨(R u65 Z70 65),Z2064,Z4773,(R u65 Z70 65)⟩,⟨(R (R Z405 u80 80) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z5206 u126 126),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z931 u90 90),(R (R Z2993 u124 124) u126 126),(R (R Z6843 u28 28) u92 92),(R Z931 u90 90)⟩,⟨(R u94 Z1498 94),Z3880,(R u94 Z1498 94),(R u94 Z1498 94)⟩⟩,⟨⟨Z184,(R Z2204 u105 105),Z4925,Z184⟩,⟨Z512,(R u49 Z2525 49),Z5352,Z512⟩,⟨(R u24 Z1002 24),(R (R Z3153 u126 126) u127 127),(R (R Z7062 u16 16) u80 80),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4146 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z2246 43),(R (R Z5056 u126 126) u127 127),(R u65 Z239 65)⟩,⟨(R Z613 u80 80),(R u113 Z2614 113),(R (R (R Z5531 u23 23) u87 87) u127 127),(R Z613 u80 80)⟩,⟨(R u24 Z1099 24),Z3547,(R (R (R (R Z7357 u16 16) u28 28) u80 80) u92 92),(R u24 Z1099 24)⟩,⟨Z1888,(R Z4306 u126 126),Z1888,Z1888⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2044 u111 111),Z4734,(R u65 Z32 65)⟩,⟨(R Z352 u87 87),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z5136 u78 78) u126 126),(R Z352 u87 87)⟩,⟨Z724,(R u128 (R u120 Z2877 120) 128),(R Z5791 u112 112),Z724⟩,⟨(R Z1305 u90 90),Z3854,(R (R Z7761 u28 28) u92 92),(R Z1305 u90 90)⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z2085 120),(R Z4812 u127 127),(R u65 Z125 65)⟩,⟨(R Z455 u105 105),(R u113 Z2506 113),(R (R Z5224 u23 23) u87 87),(R Z455 u105 105)⟩,⟨Z970,(R u60 (R u43 Z3005 43) 60),(R (R Z6917 u16 16) u80 80),Z970⟩,⟨Z1509,(R (R Z3996 u23 23) u87 87),Z1509,Z1509⟩⟩,⟨⟨Z189,(R u43 Z2223 43),(R Z4951 u127 127),Z189⟩,⟨(R u107 Z545 107),(R u113 Z2551 113),(R Z5371 u126 126),(R u107 Z545 107)⟩,⟨(R (R Z1036 u88 88) u92 92),Z3399,(R (R Z7253 u28 28) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1756,(R (R Z4172 u78 78) u112 112),Z1756,Z1756⟩⟩,⟨⟨Z267,(R u60 (R u43 Z2250 43) 60),(R (R Z5071 u78 78) u126 126),Z267⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2651 u56 56),(R (R (R Z5572 u23 23) u87 87) u112 112),(R (R Z617 u80 80) u92 92)⟩,⟨(R u24 Z1111 24),Z3672,(R (R Z7386 u16 16) u80 80),(R u24 Z1111 24)⟩,⟨(R u109 Z1925 109),(R (R Z4388 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1965,(R (R (R Z4404 u23 23) u87 87) u112 112),(R u65 Z20 65)⟩,⟨(R Z294 u78 78),(R u45 Z2300 45),(R Z5080 u78 78),(R Z294 u78 78)⟩,⟨(R u109 Z657 109),(R u113 Z2714 113),(R (R (R (R Z5586 u23 23) u87 87) u126 126) u127 127),(R u109 Z657 109)⟩,⟨(R u94 Z1138 94),Z3715,(R (R Z7448 u28 28) u92 92),(R u94 Z1138 94)⟩⟩,⟨⟨(R u65 Z63 65),Z2050,(R (R (R Z4754 u23 23) u78 78) u87 87),(R u65 Z63 65)⟩,⟨(R u24 Z369 24),(R u45 Z2334 45),(R (R Z5170 u78 78) u126 126),(R u24 Z369 24)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u113 Z2924 113),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1407 u92 92) u95 95),Z3868,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩⟩,⟨⟨Z172,Z2155,(R Z4847 u126 126),Z172⟩,⟨Z489,(R u113 Z2512 113),(R Z5280 u112 112),Z489⟩,⟨Z986,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z6930 u16 16) u80 80),Z986⟩,⟨(R u31 Z1584 31),Z4092,(R u31 Z1584 31),(R u31 Z1584 31)⟩⟩,⟨⟨(R u65 Z221 65),(R u107 Z2239 107),(R (R (R Z4977 u23 23) u87 87) u126 126),(R u65 Z221 65)⟩,⟨(R u107 Z557 107),(R u113 Z2556 113),(R (R (R Z5426 u23 23) u87 87) u112 112),(R u107 Z557 107)⟩,⟨(R Z1090 u87 87),Z3452,(R (R (R (R Z7310 u16 16) u28 28) u80 80) u92 92),(R Z1090 u87 87)⟩,⟨(R u107 Z1819 107),Z4208,(R u107 Z1819 107),(R u107 Z1819 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1989,(R Z4632 u112 112),(R u65 Z24 65)⟩,⟨(R Z299 u78 78),(R u45 Z2311 45),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z299 u78 78)⟩,⟨(R u109 Z664 109),Z2754,(R (R Z5700 u112 112) u126 126),(R u109 Z664 109)⟩,⟨(R u24 Z1213 24),Z3758,(R (R Z7526 u28 28) u92 92),(R u24 Z1213 24)⟩⟩,⟨⟨(R u65 Z67 65),Z2058,(R (R Z4766 u78 78) u126 126),(R u65 Z67 65)⟩,⟨(R (R Z400 u80 80) u88 88),(R u45 Z2338 45),(R (R (R Z5186 u78 78) u112 112) u127 127),(R (R Z400 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u60 (R u26 Z2959 26) 60),Z6788,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1411 u92 92) u95 95),Z3876,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩⟩,⟨⟨Z178,Z2200,(R Z4881 u126 126),Z178⟩,⟨(R Z509 u90 90),(R u113 Z2517 113),(R (R Z5306 u112 112) u127 127),(R Z509 u90 90)⟩,⟨(R u24 Z995 24),(R u45 Z3121 45),(R (R Z6996 u28 28) u92 92),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4126 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u65 Z231 65),(R u43 Z2243 43),(R Z5007 u112 112),(R u65 Z231 65)⟩,⟨Z593,(R u113 Z2603 113),(R (R Z5521 u23 23) u87 87),Z593⟩,⟨Z1095,Z3460,(R (R (R (R Z7343 u16 16) u28 28) u80 80) u92 92),Z1095⟩,⟨Z1879,(R Z4236 u112 112),Z1879,Z1879⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1995,(R (R Z4708 u112 112) u127 127),(R u65 Z28 65)⟩,⟨(R Z347 u87 87),(R u109 Z2317 109),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z347 u87 87)⟩,⟨(R (R Z695 u16 16) u30 30),Z2787,(R (R Z5745 u112 112) u126 126),(R (R Z695 u16 16) u30 30)⟩,⟨Z1293,Z3763,(R (R Z7695 u28 28) u92 92),Z1293⟩⟩,⟨⟨(R u65 Z71 65),Z2067,(R Z4782 u126 126),(R u65 Z71 65)⟩,⟨(R u65 Z437 65),(R (R Z2457 u16 16) u47 47),(R Z5207 u127 127),(R u65 Z437 65)⟩,⟨Z932,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z6846 u28 28) u92 92),Z932⟩,⟨(R u94 Z1499 94),Z3881,(R u94 Z1499 94),(R u94 Z1499 94)⟩⟩,⟨⟨Z185,(R Z2205 u105 105),(R Z4935 u126 126),Z185⟩,⟨(R u43 Z519 43),(R u49 Z2532 49),(R Z5358 u112 112),(R u43 Z519 43)⟩,⟨(R u24 Z1008 24),(R (R Z3181 u30 30) u64 64),(R (R (R (R Z7178 u16 16) u28 28) u80 80) u92 92),(R u24 Z1008 24)⟩,⟨Z1731,(R Z4166 u78 78),Z1731,Z1731⟩⟩,⟨⟨Z247,(R u43 Z2247 43),(R Z5057 u78 78),Z247⟩,⟨(R (R Z614 u80 80) u92 92),(R u113 Z2616 113),(R (R (R Z5537 u23 23) u87 87) u112 112),(R (R Z614 u80 80) u92 92)⟩,⟨Z1101,Z3620,(R (R (R (R Z7358 u16 16) u28 28) u80 80) u92 92),Z1101⟩,⟨(R u45 Z1892 45),(R Z4310 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2046 u111 111),Z4736,(R u65 Z34 65)⟩,⟨Z353,(R u45 Z2330 45),(R (R Z5137 u78 78) u127 127),Z353⟩,⟨(R (R Z746 u16 16) u47 47),(R u128 (R u120 Z2880 120) 128),(R (R Z5809 u112 112) u126 126),(R (R Z746 u16 16) u47 47)⟩,⟨(R u26 Z1315 26),Z3859,(R (R Z7764 u28 28) u92 92),(R u26 Z1315 26)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z2087 120),(R (R Z4820 u23 23) u87 87),(R u65 Z126 65)⟩,⟨Z459,(R u113 Z2507 113),(R (R (R Z5230 u23 23) u87 87) u112 112),Z459⟩,⟨Z971,(R u60 (R u43 Z3009 43) 60),(R (R Z6919 u16 16) u80 80),Z971⟩,⟨Z1510,(R Z4032 u112 112),Z1510,Z1510⟩⟩,⟨⟨Z190,(R u43 Z2224 43),(R (R Z4952 u23 23) u87 87),Z190⟩,⟨(R u107 Z547 107),(R u113 Z2552 113),(R (R Z5410 u112 112) u126 126),(R u107 Z547 107)⟩,⟨(R (R Z1037 u88 88) u92 92),Z3433,(R (R Z7255 u28 28) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1768,(R (R Z4184 u78 78) u126 126),Z1768,Z1768⟩⟩,⟨⟨Z276,(R u60 (R u43 Z2252 43) 60),(R (R Z5072 u78 78) u127 127),Z276⟩,⟨Z618,(R u120 Z2673 120),(R (R (R Z5575 u23 23) u87 87) u126 126),Z618⟩,⟨(R u94 Z1126 94),Z3680,(R (R Z7401 u28 28) u92 92),(R u94 Z1126 94)⟩,⟨(R u109 Z1931 109),(R (R Z4392 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1967,(R (R (R Z4414 u23 23) u87 87) u126 126),(R u65 Z21 65)⟩,⟨(R Z295 u78 78),(R u45 Z2301 45),(R (R Z5083 u78 78) u112 112),(R Z295 u78 78)⟩,⟨(R u109 Z659 109),(R u113 Z2720 113),(R Z5658 u112 112),(R u109 Z659 109)⟩,⟨(R u94 Z1139 94),Z3733,(R (R Z7449 u28 28) u92 92),(R u94 Z1139 94)⟩⟩,⟨⟨(R u65 Z64 65),Z2051,(R Z4756 u78 78),(R u65 Z64 65)⟩,⟨(R Z375 u16 16),(R u45 Z2335 45),(R (R Z5171 u78 78) u127 127),(R Z375 u16 16)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2928 113),(R (R Z6766 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1408 u92 92) u95 95),Z3873,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩⟩,⟨⟨Z173,(R Z2176 u41 41),(R Z4854 u112 112),Z173⟩,⟨Z500,(R u113 Z2513 113),(R Z5287 u112 112),Z500⟩,⟨(R Z988 u87 87),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z6936 u28 28) u92 92),(R Z988 u87 87)⟩,⟨(R u31 Z1585 31),Z4100,(R u31 Z1585 31),(R u31 Z1585 31)⟩⟩,⟨⟨(R u65 Z225 65),(R u107 Z2240 107),(R (R (R Z4978 u23 23) u87 87) u127 127),(R u65 Z225 65)⟩,⟨(R u107 Z558 107),(R u113 Z2557 113),(R (R (R Z5429 u23 23) u87 87) u126 126),(R u107 Z558 107)⟩,⟨(R Z1091 u87 87),Z3454,(R (R (R (R Z7322 u16 16) u28 28) u80 80) u92 92),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),Z4210,(R u107 Z1828 107),(R u107 Z1828 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1990,(R Z4676 u112 112),(R u65 Z25 65)⟩,⟨Z300,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R Z5091 u78 78),Z300⟩,⟨(R (R Z692 u16 16) u30 30),(R u120 Z2763 120),(R (R Z5701 u112 112) u127 127),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u24 (R Z1224 u23 23) 24) u56 56),Z3759,(R (R Z7529 u28 28) u92 92),(R (R u24 (R Z1224 u23 23) 24) u56 56)⟩⟩,⟨⟨(R u65 Z68 65),Z2060,(R (R Z4767 u78 78) u127 127),(R u65 Z68 65)⟩,⟨(R (R Z403 u80 80) u88 88),(R u45 Z2339 45),(R (R (R Z5192 u78 78) u126 126) u127 127),(R (R Z403 u80 80) u88 88)⟩,⟨(R u26 Z894 26),(R u60 (R u26 Z2962 26) 60),(R (R Z6796 u28 28) u92 92),(R u26 Z894 26)⟩,⟨Z1466,Z3878,Z1466,Z1466⟩⟩,⟨⟨Z179,(R Z2202 u105 105),(R (R (R Z4907 u23 23) u78 78) u87 87),Z179⟩,⟨(R (R Z510 u78 78) u90 90),(R u113 Z2518 113),(R (R Z5313 u23 23) u87 87),(R (R Z510 u78 78) u90 90)⟩,⟨(R u24 Z996 24),(R u109 Z3150 109),(R (R Z6997 u28 28) u92 92),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u65 Z232 65),(R u43 Z2244 43),(R Z5035 u127 127),(R u65 Z232 65)⟩,⟨Z606,(R u113 Z2604 113),(R (R (R Z5527 u23 23) u87 87) u112 112),Z606⟩,⟨(R u24 Z1096 24),Z3519,(R (R (R (R Z7355 u16 16) u28 28) u80 80) u92 92),(R u24 Z1096 24)⟩,⟨Z1884,(R Z4246 u126 126),Z1884,Z1884⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2018 u47 47),(R (R Z4732 u126 126) u127 127),(R u65 Z29 65)⟩,⟨Z348,(R u109 Z2325 109),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z348⟩,⟨(R Z696 u30 30),(R u128 (R u120 Z2868 120) 128),(R (R Z5746 u112 112) u127 127),(R Z696 u30 30)⟩,⟨(R Z1302 u90 90),Z3764,(R (R Z7749 u28 28) u92 92),(R Z1302 u90 90)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z2078 120),(R Z4783 u127 127),(R u65 Z115 65)⟩,⟨(R u65 Z440 65),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z5208 u23 23) u87 87),(R u65 Z440 65)⟩,⟨(R Z933 u90 90),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z6885 u16 16) u80 80),(R Z933 u90 90)⟩,⟨(R u94 Z1500 94),(R Z3980 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩⟩,⟨⟨Z186,(R Z2206 u105 105),(R Z4936 u127 127),Z186⟩,⟨(R u43 Z522 43),(R u113 Z2549 113),(R Z5361 u126 126),(R u43 Z522 43)⟩,⟨Z1018,(R (R Z3182 u30 30) u64 64),(R (R Z7192 u28 28) u92 92),Z1018⟩,⟨Z1742,(R Z4168 u78 78),Z1742,Z1742⟩⟩,⟨⟨Z261,(R u60 (R u43 Z2248 43) 60),(R (R (R Z5059 u23 23) u78 78) u87 87),Z261⟩,⟨(R Z615 u92 92),(R u113 Z2617 113),(R (R (R Z5540 u23 23) u87 87) u126 126),(R Z615 u92 92)⟩,⟨(R u24 Z1107 24),Z3633,(R (R (R (R Z7359 u16 16) u28 28) u80 80) u92 92),(R u24 Z1107 24)⟩,⟨(R u109 Z1918 109),(R (R Z4376 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩⟩,⟨⟨⟨Z35,(R Z2047 u111 111),(R (R Z4737 u23 23) u87 87),Z35⟩,⟨(R u24 Z356 24),(R u45 Z2331 45),(R (R Z5160 u78 78) u112 112),(R u24 Z356 24)⟩,⟨(R (R Z772 u80 80) u111 111),(R u128 (R u120 Z2883 120) 128),(R Z5821 u126 126),(R (R Z772 u80 80) u111 111)⟩,⟨(R u26 Z1316 26),Z3860,(R u26 Z1316 26),(R u26 Z1316 26)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z2091 120),(R (R (R Z4821 u23 23) u87 87) u112 112),(R u65 Z127 65)⟩,⟨(R u26 Z471 26),(R u113 Z2508 113),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u26 Z471 26)⟩,⟨(R Z983 u87 87),(R u107 Z3041 107),(R (R (R (R Z6922 u16 16) u28 28) u80 80) u92 92),(R Z983 u87 87)⟩,⟨(R Z1518 u95 95),(R Z4044 u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩⟩,⟨⟨Z192,(R u107 Z2229 107),Z4958,Z192⟩,⟨(R u107 Z548 107),(R u113 Z2553 113),(R (R Z5411 u112 112) u127 127),(R u107 Z548 107)⟩,⟨(R (R Z1040 u88 88) u92 92),Z3434,(R (R Z7294 u16 16) u80 80),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1774,(R (R Z4188 u78 78) u127 127),Z1774,Z1774⟩⟩,⟨⟨Z277,(R u107 Z2270 107),(R (R (R Z5074 u23 23) u78 78) u87 87),Z277⟩,⟨(R u45 Z622 45),(R Z2678 u124 124),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u45 Z622 45)⟩,⟨(R u94 Z1129 94),Z3708,Z7406,(R u94 Z1129 94)⟩,⟨Z1943,(R (R Z4396 u23 23) u87 87),Z1943,Z1943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1979,(R (R (R Z4416 u23 23) u87 87) u126 126),(R u65 Z22 65)⟩,⟨(R Z297 u78 78),(R u45 Z2309 45),(R (R Z5086 u78 78) u126 126),(R Z297 u78 78)⟩,⟨(R u109 Z660 109),(R u113 Z2726 113),(R Z5661 u126 126),(R u109 Z660 109)⟩,⟨Z1140,Z3735,(R (R Z7451 u28 28) u92 92),Z1140⟩⟩,⟨⟨(R u65 Z65 65),Z2053,(R Z4757 u78 78),(R u65 Z65 65)⟩,⟨Z380,(R u45 Z2336 45),(R (R Z5177 u78 78) u127 127),Z380⟩,⟨(R u113 (R u65 Z872 65) 113),Z2946,(R (R (R (R Z6769 u16 16) u28 28) u80 80) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1409 u92 92) u95 95),Z3874,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩⟩,⟨⟨Z175,(R Z2178 u41 41),(R Z4874 u126 126),Z175⟩,⟨(R (R Z506 u78 78) u90 90),(R u113 Z2515 113),(R Z5291 u127 127),(R (R Z506 u78 78) u90 90)⟩,⟨Z989,(R u45 Z3108 45),(R (R Z6961 u28 28) u92 92),Z989⟩,⟨(R u31 Z1588 31),(R Z4116 u126 126),(R u31 Z1588 31),(R u31 Z1588 31)⟩⟩,⟨⟨(R u65 Z226 65),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z5000 u126 126),(R u65 Z226 65)⟩,⟨Z565,(R u113 Z2558 113),(R (R (R Z5430 u23 23) u87 87) u127 127),Z565⟩,⟨Z1093,Z3456,(R (R Z7328 u16 16) u80 80),Z1093⟩,⟨Z1833,Z4224,Z1833,Z1833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1991,(R Z4692 u127 127),(R u65 Z26 65)⟩,⟨Z309,(R u109 Z2315 109),(R (R Z5101 u78 78) u127 127),Z309⟩,⟨(R Z693 u16 16),(R u120 Z2772 120),(R Z5720 u112 112),(R Z693 u16 16)⟩,⟨(R (R (R u24 (R Z1225 u23 23) 24) u32 32) u56 56),Z3760,Z7628,(R (R (R u24 (R Z1225 u23 23) 24) u32 32) u56 56)⟩⟩,⟨⟨(R u65 Z69 65),Z2062,Z4772,(R u65 Z69 65)⟩,⟨(R (R Z404 u80 80) u88 88),(R u109 Z2360 109),(R Z5203 u112 112),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z930 u90 90),(R u26 Z2965 26),Z6801,(R Z930 u90 90)⟩,⟨(R u94 Z1497 94),Z3879,(R u94 Z1497 94),(R u94 Z1497 94)⟩⟩,⟨⟨Z181,(R Z2203 u105 105),(R Z4912 u78 78),Z181⟩,⟨(R (R Z511 u78 78) u90 90),(R u113 Z2521 113),(R (R (R Z5338 u23 23) u87 87) u126 126),(R (R Z511 u78 78) u90 90)⟩,⟨(R u24 Z1001 24),(R u109 Z3151 109),(R (R Z6999 u28 28) u92 92),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4142 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u65 Z237 65),(R u60 (R u43 Z2245 43) 60),(R (R Z5050 u112 112) u127 127),(R u65 Z237 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R u113 Z2605 113),(R (R (R Z5530 u23 23) u87 87) u126 126),(R (R Z612 u80 80) u92 92)⟩,⟨(R u24 Z1098 24),Z3546,(R (R (R (R Z7356 u16 16) u28 28) u80 80) u92 92),(R u24 Z1098 24)⟩,⟨Z1885,(R Z4248 u126 126),Z1885,Z1885⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2043 u111 111),(R Z4733 u78 78),(R u65 Z30 65)⟩,⟨(R Z349 u87 87),(R u109 Z2326 109),(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),(R Z349 u87 87)⟩,⟨(R (R Z697 u16 16) u30 30),(R u128 (R u120 Z2874 120) 128),(R (R Z5752 u126 126) u127 127),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1304 u90 90),Z3794,(R (R Z7759 u28 28) u92 92),(R Z1304 u90 90)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z2081 120),(R Z4798 u127 127),(R u65 Z117 65)⟩,⟨(R u65 Z449 65),(R (R (R Z2459 u16 16) u47 47) u64 64),Z5214,(R u65 Z449 65)⟩,⟨(R Z934 u90 90),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z6907 u28 28) u92 92),(R Z934 u90 90)⟩,⟨(R u94 Z1501 94),Z3984,(R u94 Z1501 94),(R u94 Z1501 94)⟩⟩,⟨⟨Z187,(R u43 Z2214 43),(R Z4950 u126 126),Z187⟩,⟨(R u107 Z542 107),(R u113 Z2550 113),(R Z5368 u112 112),(R u107 Z542 107)⟩,⟨Z1031,(R (R Z3232 u47 47) u64 64),(R (R Z7238 u28 28) u92 92),Z1031⟩,⟨Z1754,(R (R Z4170 u78 78) u112 112),Z1754,Z1754⟩⟩,⟨⟨Z262,(R u43 Z2249 43),(R (R Z5068 u78 78) u112 112),Z262⟩,⟨(R (R Z616 u80 80) u92 92),(R u60 Z2648 60),(R (R (R Z5561 u23 23) u87 87) u112 112),(R (R Z616 u80 80) u92 92)⟩,⟨(R u24 Z1108 24),Z3635,(R (R (R (R Z7360 u16 16) u28 28) u80 80) u92 92),(R u24 Z1108 24)⟩,⟨(R u109 Z1924 109),(R (R Z4380 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2048 u111 111),Z4739,(R u1 Z45 1)⟩,⟨(R u24 Z363 24),(R u45 Z2332 45),(R (R Z5163 u78 78) u126 126),(R u24 Z363 24)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u120 (R Z2889 u88 88) 120),(R (R Z5830 u112 112) u126 126),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u26 Z1317 26),Z3861,(R u26 Z1317 26),(R u26 Z1317 26)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z2094 120),Z4838,(R u65 Z128 65)⟩,⟨(R u26 Z475 26),(R u113 Z2509 113),(R Z5256 u126 126),(R u26 Z475 26)⟩,⟨(R Z984 u87 87),(R u107 Z3045 107),(R (R Z6926 u16 16) u80 80),(R Z984 u87 87)⟩,⟨(R u96 (R u94 Z1547 94) 96),(R Z4048 u127 127),(R u96 (R u94 Z1547 94) 96),(R u96 (R u94 Z1547 94) 96)⟩⟩,⟨⟨Z193,(R u107 Z2230 107),(R (R Z4968 u23 23) u87 87),Z193⟩,⟨(R u107 Z551 107),(R u113 Z2554 113),(R (R Z5417 u126 126) u127 127),(R u107 Z551 107)⟩,⟨(R (R Z1041 u88 88) u92 92),Z3437,(R (R (R (R Z7297 u16 16) u28 28) u80 80) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1775,(R (R Z4200 u23 23) u87 87),Z1775,Z1775⟩⟩,⟨⟨Z285,(R u107 Z2272 107),(R Z5076 u78 78),Z285⟩,⟨(R u45 Z628 45),(R u49 Z2694 49),(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),(R u45 Z628 45)⟩,⟨(R u94 Z1130 94),Z3710,Z7421,(R u94 Z1130 94)⟩,⟨Z1955,(R (R Z4400 u23 23) u87 87),Z1955,Z1955⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11384 ok11384)
