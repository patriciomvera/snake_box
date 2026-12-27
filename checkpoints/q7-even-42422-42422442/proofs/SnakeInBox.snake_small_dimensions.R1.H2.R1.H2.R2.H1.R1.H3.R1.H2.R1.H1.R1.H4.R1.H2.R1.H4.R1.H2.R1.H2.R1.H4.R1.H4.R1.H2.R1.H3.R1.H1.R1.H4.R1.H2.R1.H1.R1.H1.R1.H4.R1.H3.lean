import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 127555966140476) (lf 57349)) (node (lf 10846928731713944436742) (lf 105564055994432) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200551833759) (lf 9371810772940340330536) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 6936741458422261956616) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 936849888569327652) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 6715326490739862650896) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 900819989085880374) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 6936741460621285212172) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 3408255) (lf 8707709972986590625834) (lf 113810124972175)) (node (lf 1071961176328683662) (lf 7379409281792660979736) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192777) (lf 1144030862041350228) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 7231970431693979353102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671562903) (lf 864780749256523806) (lf 1062957276547874884) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 8855193846986918133790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 1044957720908464176) (lf 1630359) (lf 1630359)) (node (lf 1040507) (lf 107763145932836) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3178789) (lf 129756331606096) (lf 1335435)) (node (lf 26940786663433) (lf 954876383787122766) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728441) (lf 1144006672785539112) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 7231970428395444469768) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3375457) (lf 8560226089090658467876) (lf 110511187435657)) (node (lf 59927477723149) (lf 8855193839290336739344) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769480) (lf 8265042170506912530496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1044936278015803404) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 819744752043212816) (lf 1044936280431722544) (lf 44531361882121)) (node (lf 91882494649641645356941328) (lf 7084324427007554584600) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14027399313) (lf 1004392886789505044) (lf 14027399313) (lf 14027399313)) (node (lf 141303419314385) (lf 97866467393556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122774184073) (lf 878301994170105896) (lf 1153025970828460092) (lf 84122774184073)) (node (lf 12819341491) (lf 819742001653530654) (lf 12819341491) (lf 12819341491)) (node (lf 14564368537) (lf 1098994320172548156) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227967) (lf 130853024677926) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 7674593222366639472676) (lf 9463472261)) (node (lf 128104447402121) (lf 1144030864524427348) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940559313576148996) (lf 7600959372857044434988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 1152999579327774732) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3178861) (lf 846777896155971622) (lf 11476787339)) (node (lf 130304812884133) (lf 8855256889685120040976) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027366541) (lf 1080969471739166784) (lf 14027366541) (lf 14027366541)) (node (lf 69826438291535) (lf 81373390077966) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114910844559497) (lf 79172890812432) (lf 8560226095687728234544) (lf 114910844559497)) (node (lf 8855301943827363070096) (lf 7822284261949826400280) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 64327135043605) (lf 14966816828) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131123) (lf 9002749779680795328532) (lf 8121131123) (lf 8121131123))) (node (node (lf 1540244) (lf 1080958479508570156) (lf 1153055657642852412) (lf 1540244)) (node (lf 4362575917) (lf 8855364983772758523934) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 6936615357632695353352) (lf 2056415) (lf 2056415)) (node (lf 9445881518900173848766) (lf 12349472816) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 6936768495413189017636) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 139646433427523) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 1008900882584829996) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 130851279847436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988677) (lf 3424633) (lf 8560081977201117233194) (lf 11610988677)) (node (lf 16040583345) (lf 8855364976076177129488) (lf 16040583345) (lf 16040583345)) (node (lf 114912858300559) (lf 9372026963314640552008) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 17181032462) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46730922074117) (lf 954870333587488792) (lf 1098979476094484530) (lf 46730922074117)) (node (lf 7852040213) (lf 8855392002071987912728) (lf 7852040213) (lf 7852040213)) (node (lf 974919) (lf 950362886474530852) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 846777894948012052) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 1008906383028650038) (lf 1153055660864077932) (lf 352291)) (node (lf 12953575583) (lf 7600833269868454576168) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 17180983304) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 129754318340146) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3522833) (lf 107764890763326) (lf 548883)) (node (lf 10847144912192639614982) (lf 927851485340483656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 8855337967672552390696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 7674638242969750470664) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3244369) (lf 1098979475154960420) (lf 92918464454791)) (node (lf 33538124898317) (lf 7822131135164449013776) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035269) (lf 927841586850152502) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 6936768482219049484300) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 3539327) (lf 8707800044979138199594) (lf 10671480967)) (node (lf 62125695672361) (lf 8855148807692109463576) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540187664) (lf 1144046255204139120) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419363561) (lf 1153024868229808142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159251) (lf 954852741804097566) (lf 1098992670636671056) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7084324430306089467934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 140751649767472) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 130852890460196) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 113262784872526) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231151800) (lf 7822239236948668891180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 8781496930589865377800) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 8781695104366632828964) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 7084324422609508073488) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 7822347334334842257472) (lf 1695947) (lf 1695947)) (node (lf 7584194605) (lf 140749837533196) (lf 7584194605) (lf 7584194605))) (node (node (lf 10035389073414974177288) (lf 878307490117713936) (lf 7010609521500759752752) (lf 10035389073414974177288)) (node (lf 16174686381) (lf 8264916047727113371672) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 14966620196) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 107762072190996) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119309428007061) (lf 1080971124227833896) (lf 8560226102284798001212) (lf 119309428007061)) (node (lf 16845873331) (lf 8265006123018195828766) (lf 16845873331) (lf 16845873331)) (node (lf 778333) (lf 140753327775852) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 97867943788586) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 6494019616045590200356) (lf 10000375941)) (node (lf 101716168319113) (lf 123153356161059) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369576645) (lf 900814491527741484) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 90169349013516) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652990688889487364) (lf 3211631) (lf 140749837746214) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 7600923328666862616592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114362766885004) (lf 8265069196502723313736) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192090831) (lf 93468018163726) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936845489248256140) (lf 1144021517400522768) (lf 1153035865627951152) (lf 936845489248256140)) (node (lf 16308953267) (lf 9371810764144247308312) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 15570985064) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131093) (lf 828755799856988180) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 94568939716652) (lf 8707908152260916215888) (lf 1302559)) (node (lf 12953559213) (lf 8855392005370522796062) (lf 12953559213) (lf 12953559213)) (node (lf 137453853360330) (lf 91268592222216) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304358772929) (lf 114361021104176) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8560081973902582349860) (lf 13355835527)) (node (lf 10994736873683535806474) (lf 6346364587667236257808) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259987013) (lf 1144008871808794668) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 6493992581253686394892) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43431850270731) (lf 3539321) (lf 1153018273038991402) (lf 43431850270731)) (node (lf 12819193999) (lf 8855391997673941401616) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 9371900865823608832078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 1153011674090078222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 89620399194136) (lf 1153055656971763762) (lf 117108257235091)) (node (lf 34638307680295) (lf 1008889887468552216) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 1098994318561935396) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 1153024868632461332) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 107214598504502) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 774711502937882664) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348688) (lf 828752500516749320) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 12617973820) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 130854635290686) (lf 1204357)) (node (lf 12282290311) (lf 1008916280780783688) (lf 12282290311) (lf 12282290311)) (node (lf 175926223011888) (lf 8265069178910537269288) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892515) (lf 1153018270757289992) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3473749) (lf 8560136017098110894116) (lf 110512261111943)) (node (lf 26941055082509) (lf 9371657637358869921808) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 8855446061760190873654) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 8781442889593360089100) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 878285499884830736) (lf 9003074050948594499626) (lf 1187857)) (node (lf 35737416572945) (lf 7084306412609045069848) (lf 35737416572945) (lf 35737416572945)) (node (lf 16174948559) (lf 1004399483322499084) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363505) (lf 1153035863346249742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 1080953531370700830) (lf 1099005864776204392) (lf 1253401)) (node (lf 101717107875993) (lf 8264916051025648255006) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288969) (lf 129756533555308) (lf 6510288969) (lf 6510288969)) (node (lf 7852630077) (lf 96768163708966) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 130857722298476) (lf 2483101701)) (node (lf 101716168335525) (lf 1008922877850550356) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 9371765739143089799212) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 3228003) (lf 1153052357497307172) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 8264916043329066860560) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 9371873836529263165504) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 8707718963693170966540) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 8707709976285125509168) (lf 79724190736521)) (node (lf 12953460881) (lf 7084369463003828371480) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609906933904) (lf 14966669354) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818463007429755056) (lf 130851816718356) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878684850667668) (lf 864785690951942188) (lf 1153035866433257532) (lf 972878684850667668)) (node (lf 16845889707) (lf 7600959365160463040542) (lf 16845889707) (lf 16845889707)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (node (lf 141304358985919) (lf 107763548586026) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 7674611236765148987428) (lf 13221666949)) (node (lf 128105521225897) (lf 1144037461594194016) (lf 128105521225897) (lf 128105521225897)) (node (lf 14295801989) (lf 8855364991469339918380) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 97865930522636) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 3408241) (lf 8560226090190170095654) (lf 9731940491)) (node (lf 11879669927) (lf 864770301345923088) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 103363622961166) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 774708756306296856) (lf 1153049059767681072) (lf 3422724115)) (node (lf 4094058517) (lf 8855337958876459368472) (lf 4094058517) (lf 4094058517)) (node (lf 1098997070630109332) (lf 16376291444) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443654372) (lf 828759098391920660) (lf 16443654372) (lf 16443654372))) (node (node (lf 10551960982613777399822) (lf 1144008874291871788) (lf 1153051260938453072) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 1008893186003435550) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 12349145096) (lf 794719) (lf 794719)) (node (lf 141304291655872) (lf 134152230699056) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1153018272636338212) (lf 1122313)) (node (lf 11611234443) (lf 7600743184681767469072) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 8707601870102859120652) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9961593097067841052678) (lf 3391869) (lf 882806693443436586) (lf 9961593097067841052678)) (node (lf 16040583335) (lf 1008885489422041104) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 1080977168320561230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 6936768483318561112078) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235077) (lf 1144021517937393688) (lf 1044938479991849020) (lf 117108257235077)) (node (lf 101717107957927) (lf 1143997876692516888) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1004399485335765034) (lf 1777815) (lf 1777815)) (node (lf 1144050111280365750) (lf 1153051256911921172) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 8264961092519480180776) (lf 1564855) (lf 1564855)) (node (lf 123709958062288) (lf 8707601867903835865096) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326217) (lf 15570763880) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 129755526299716) (lf 1204359)) (node (lf 1384489) (lf 109964249989192) (lf 1384489) (lf 1384489)) (node (lf 106115691389105) (lf 8855392010868080934952) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 1062950676256882696) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3424599) (lf 8707718976887310499876) (lf 92919001325701)) (node (lf 59926672416781) (lf 7379454313390888255504) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769540) (lf 9372026953419035902006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 846777894411141132) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 756694357259911184) (lf 8707664940288851722288) (lf 26939175854089)) (node (lf 11215908654132547092496) (lf 8855193843688383250456) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132506252353743) (lf 140752454778892) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856689) (lf 90169885884436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056275853262868) (lf 1144003926154002462) (lf 140753327554668) (lf 1261056275853262868)) (node (lf 105565532897432) (lf 7084369466302363254814) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973286937) (lf 17181597880) (lf 5973286937) (lf 5973286937)) (node (lf 1711434935858593852) (lf 104464745218086) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 17181868148) (lf 4630618117)) (node (lf 97318121824393) (lf 116556286296099) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3211625) (lf 828759099599880230) (lf 2885804043)) (node (lf 103915728511117) (lf 7084369458605781860368) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906463941) (lf 9371900858127027437632) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 1153035863212032012) (lf 16175177901) (lf 16175177901))) (node (node (lf 114908697059465) (lf 1080943082922860560) (lf 8707718983484380266544) (lf 114908697059465)) (node (lf 132504104607917) (lf 819738703118647320) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 14966734898) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 6567779561946705330196) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 954870334929666092) (lf 1153049060572987452) (lf 2080595987)) (node (lf 137451705696426) (lf 900806794946347038) (lf 137451705696426) (lf 137451705696426)) (node (lf 614427) (lf 8707493781512778776584) (lf 614427) (lf 614427)) (node (lf 140204578889967) (lf 130853293113386) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2617319431) (lf 3277119) (lf 9002776810074652622884) (lf 2617319431)) (node (lf 8560118009301034123428) (lf 1144046257687216240) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6912860231) (lf 8855392013067104190508) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 3506545) (lf 828759099868315690) (lf 11610988683)) (node (lf 12819243175) (lf 8855337954478412857360) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 8855446071655795523656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718443) (lf 127552879132686) (lf 17114718443) (lf 17114718443))) (node (node (lf 945853788350218387) (lf 864780748853870616) (lf 1153052358302613552) (lf 945853788350218387)) (node (lf 7852154901) (lf 8855364980474223640600) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 950356289404665892) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 828760197903564820) (lf 2023543) (lf 2023543))) (node (node (lf 122058542669966) (lf 900819985864507427) (lf 9003074085033454960744) (lf 122058542669966)) (node (lf 1432179870104207390) (lf 1144001175227400222) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1843423) (lf 127552476479496) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 104465550524466) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3457353) (lf 9002812838871671652388) (lf 40134926016521)) (node (lf 1417261) (lf 684626316250775568) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 7600959378354602573878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404841) (lf 6936723446222775697420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365063) (lf 3506557) (lf 140749837778986) (lf 87420906365063)) (node (lf 1071961176731369638) (lf 1143993478646005776) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523123217) (lf 1008922872817385556) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488510992464) (lf 1044936278150021134) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080579607) (lf 774706001822973982) (lf 140750106329148) (lf 2080579607)) (node (lf 105015777091735) (lf 7379454321087469649950) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 950367285326413872) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 97867541135396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2089151) (lf 7822284270745919422504) (lf 2089151) (lf 2089151)) (node (lf 876647) (lf 6936723444023752441864) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 2097336) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3440913) (lf 129754989428796) (lf 90119)) (node (lf 10847144912192706764834) (lf 107215269593152) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325151) (lf 7600959370658021179432) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 8707628889501600137224) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3490127) (lf 1044936279626416164) (lf 79791760605869320014209030)) (node (lf 33538124898341) (lf 7084261372214724771856) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 9371846809433940754486) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 8707628891700623392780) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892722831) (lf 3441023) (lf 8781496949281563050026) (lf 13892722831)) (node (lf 1450033) (lf 7600770210677578252312) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 1080987063925211232) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 7674692289463813898254) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 140750643200068) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 756691606870229022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 1062965522348212272) (lf 2023575) (lf 2023575)) (node (lf 1007731) (lf 114360215797796) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597579) (lf 3195173) (lf 130855843250256) (lf 1597579)) (node (lf 57727649128487) (lf 1008919579315667022) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728433) (lf 7084369473998944649260) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 7674692286165279014920) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261177481) (lf 3408225) (lf 8707800041680603316260) (lf 110512261177481)) (node (lf 90671650296583557193433100) (lf 756683910288834576) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262142083443753096) (lf 8855337980866691924032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1062950676525318156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 819734301515366416) (lf 1062950678941237296) (lf 44533509398541)) (node (lf 11879686313) (lf 7379472332187444281368) (lf 11879686313) (lf 11879686313)) (node (lf 16175079633) (lf 1062965520469164052) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314353) (lf 12349243412) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715094462613) (lf 864783498371137576) (lf 7674728343549600366652) (lf 101715094462613)) (node (lf 12819341483) (lf 7379562407478526738462) (lf 12819341483) (lf 12819341483)) (node (lf 15101272265) (lf 140751649865788) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 134151559610406) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 101716705222821) (lf 1144030866671910996) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 7822320301741961707564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 81373255860236) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3195245) (lf 1044936279760633894) (lf 13624270987)) (node (lf 130303739076749) (lf 819734305072136208) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513037) (lf 9372026958916594040896) (lf 15906513037) (lf 15906513037)) (node (lf 13503584177088541573222) (lf 7674512145478718750734) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 792713258540826760) (lf 107212048367632) (lf 8707800048277673082928) (lf 792713258540826760)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 14161526846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958579) (lf 1153011674492731412) (lf 958579) (lf 958579))) (node (node (lf 1540236) (lf 1080958476085649452) (lf 9002947964452679057476) (lf 1540236)) (node (lf 532541) (lf 927828392710619166) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 81372987424776) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 103365904662576) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 7010555471708161441828) (lf 13355786375)) (node (lf 1400875) (lf 139651063988344) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 9371954890327439704108) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 134149814779916) (lf 1908841) (lf 1908841))) (node (node (lf 1155205) (lf 3449251) (lf 8707655929791062081578) (lf 1155205)) (node (lf 16040468623) (lf 927820696129224720) (lf 16040468623) (lf 16040468623)) (node (lf 114912858267791) (lf 1144024264971583560) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 828752500919402510) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 1008913529116033048) (lf 140749837844530) (lf 5704458261)) (node (lf 1387172460931465236) (lf 954846691940007960) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 581655) (lf 1004406082002976804) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 1062950677062189076) (lf 8523800679) (lf 8523800679))) (node (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 7822194198753371848744) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 130853829984306) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 114361960628286) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 954873083104755784) (lf 12282306727) (lf 12282306727)) (node (lf 175926223028284) (lf 900812292504485928) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 8560081958509419560968) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3375445) (lf 140749837729828) (lf 110510650499207)) (node (lf 59927477723179) (lf 8264852992934283558928) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455598217) (lf 8265096208204882935862) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 7010555458514021908492) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13892706439) (lf 89619861889040) (lf 8707908131370195288106) (lf 13892706439)) (node (lf 35737416605713) (lf 711652312061558808) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901350691461298454544) (lf 1004392886252634124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 7674728318260832927758) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 140751448506448) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 7379472335485979164702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 140752455073840) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 134151425392676) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3162407) (lf 130857453863016) (lf 1089541)) (node (lf 57727112224777) (lf 1144027568137027662) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151792) (lf 8264961094718503436332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 9002857859474782650376) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 1153049058962374692) (lf 7379454313395251101828)) (node (lf 103915460059301) (lf 7379472327789397770256) (lf 103915460059301) (lf 103915460059301)) (node (lf 1925323) (lf 8265069192104676802624) (lf 1925323) (lf 1925323)) (node (lf 7315693613) (lf 7674692288364302270476) (lf 7315693613) (lf 7315693613))) (node (node (lf 82209907429028706310520840) (lf 900799095143686160) (lf 7231970450385677025328) (lf 82209907429028706310520840)) (node (lf 12953460905) (lf 8855211858086892765208) (lf 12953460905) (lf 12953460905)) (node (lf 123709085524113) (lf 14161330214) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107210014896) (lf 114359142055956) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119309428007049) (lf 107213658980392) (lf 8707800054874742849596) (lf 119309428007049)) (node (lf 16845873323) (lf 8855301933377975222302) (lf 16845873323) (lf 16845873323)) (node (lf 761931) (lf 140753327874156) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 12349423658) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 6567806592340562624548) (lf 11074117765)) (node (lf 128105521160357) (lf 123156242038880) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495621) (lf 9371846803936382615596) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206973497100812292) (lf 3285391) (lf 7674692302657953431590) (lf 1206973497100812292)) (node (lf 8707709976289488486540) (lf 7822284257551779889168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756332376204) (lf 8855365006862502707272) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175194347) (lf 96766553096206) (lf 16175194347) (lf 16175194347))) (node (node (lf 936845489248256136) (lf 734173610880778264) (lf 8707908134668730171440) (lf 936845489248256136)) (node (lf 133602945163411) (lf 7600959361861928157208) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 15571083368) (lf 134704470204565) (lf 134704470204565)) (node (lf 958565) (lf 8707628896098669903892) (lf 958565) (lf 958565))) (node (node (lf 34636696870927) (lf 94566053601324) (lf 8781695128555888640080) (lf 34636696870927)) (node (lf 1581245) (lf 954849990474891294) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 93467615510536) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 127555160834096) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 8707655926492527198244) (lf 11208417415)) (node (lf 10994736873683535806474) (lf 6715299469142098378768) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 828752500785184780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789811215) (lf 3187075) (lf 828760199379959850) (lf 43432789811215)) (node (lf 16040583339) (lf 954842293893496848) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 8855446074954330406990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 8560036925811680657422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 107212585238552) (lf 855787295641944124) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 9371954879332323426328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827033) (lf 1099000915631702052) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 1153029266679037972) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 1144021519950659638) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 9371720700947792756776) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 6936714436824497684488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 12752191550) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 134153170223166) (lf 1335429)) (node (lf 15503646887) (lf 1080973872671359048) (lf 15503646887) (lf 15503646887)) (node (lf 106115691421881) (lf 8855364989270316662824) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990891) (lf 846777894142705672) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3490133) (lf 8707709969688055742500) (lf 84122371432581)) (node (lf 59926672416805) (lf 6346436645261274316816) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 1008906380142968886) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 9002803818478277361676) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 1153051258388316202) (lf 9346855575561)) (node (lf 62126769446953) (lf 7379454317788934766616) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448465) (lf 950362884863918092) (lf 14027448465) (lf 14027448465)) (node (lf 132507191877809) (lf 8707908115977032499214) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 1080971123556745246) (lf 140753059119208) (lf 13745439023113)) (node (lf 106115288604825) (lf 8855211861385427648542) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120967257) (lf 134152767570003) (lf 8120967257) (lf 8120967257)) (node (lf 1711434936395595868) (lf 97867675353126) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 134156257230956) (lf 4630585349)) (node (lf 92919941079177) (lf 1080980466318344227) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8781695088973470040072) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3309923) (lf 1153055656032239652) (lf 1138699)) (node (lf 103915728511141) (lf 8855211853688846254096) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415749) (lf 8265096213702441074752) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 1153029266142167052) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015053) (lf 1008885487811190800) (lf 8781496952580097933360) (lf 97316511015053)) (node (lf 16174817457) (lf 7379517368183718068248) (lf 16174817457) (lf 16174817457)) (node (lf 696403) (lf 14161412144) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 17181081620) (lf 1990771) (lf 1990771))) (node (node (lf 7969822186296669536392) (lf 878307491996762156) (lf 8707908141265799938108) (lf 7969822186296669536392)) (node (lf 16845791403) (lf 7822320294045380313118) (lf 16845791403) (lf 16845791403)) (node (lf 1007699) (lf 6493884492663606050824) (lf 1007699) (lf 1007699)) (node (lf 141304358953199) (lf 114360618450986) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 8560054952304818077732) (lf 13221798021)) (node (lf 128104984289417) (lf 1144037463741677664) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 927836089292013612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 12349177868) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 3441009) (lf 8781695105466144456742) (lf 95117487743115)) (node (lf 12819243179) (lf 9371810759746200797200) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806735) (lf 8855392028460266979400) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 104463134605326) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 878296495538143256) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 7852236851) (lf 900803496411463704) (lf 7852236851) (lf 7852236851)) (node (lf 9002984002601856041108) (lf 2097363) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443654356) (lf 8707655917696434176020) (lf 16443654356) (lf 16443654356))) (node (node (lf 10551960982613777367054) (lf 1144008871808360492) (lf 1153052360450097232) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 9371954882630858309662) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 103363220307976) (lf 778319) (lf 778319)) (node (lf 1157564758318907584) (lf 17181311024) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 828760198977306660) (lf 40133852209159)) (node (lf 15772000427) (lf 7822104113566684741648) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 8855301946572114755638) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 9002749775282748817420) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 3416479) (lf 1044936280029069354) (lf 87420906365067)) (node (lf 16040386703) (lf 9371954874934276915216) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 9372026966613175435342) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 9002803819577788989454) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 756694358199435294) (lf 1062952878501363772) (lf 14295408773)) (node (lf 101717107957911) (lf 6346436652957855711262) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1004406082405629994) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164312) (lf 91270471270436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 95119098552453) (lf 954868685058244672) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 8855256902879259574312) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 8781388844198808289288) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178765) (lf 15839199340) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 134153572876356) (lf 1335431)) (node (lf 26940786663461) (lf 1144024264971190307) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 1008898683561574440) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 1098979473275912200) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3490135) (lf 7674728330355460833316) (lf 110511187370117)) (node (lf 33538124849165) (lf 7600815242275805528080) (lf 33538124849165) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 1144014369366933558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 855785093665898508) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 756683906732064784) (lf 9002812845468741419056) (lf 44531361898505)) (node (lf 11216124835161333661736) (lf 756688308335345688) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709085573265) (lf 14161182740) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347153) (lf 91269397528596) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573011789929414664) (lf 1144021518340046878) (lf 140753461772398) (lf 10330573011789929414664)) (node (lf 101717040758936) (lf 7379517371482252951582) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901657) (lf 950373883201585212) (lf 8120901657) (lf 8120901657)) (node (lf 1711431637323710524) (lf 114360350015526) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 128104984289447) (lf 116559172272212) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 828740406157099020) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3228009) (lf 6936768496512700645414) (lf 9597722763)) (node (lf 130304812916909) (lf 7379517363785671557136) (lf 130304812916909) (lf 130304812916909)) (node (lf 13624713357) (lf 8855446067257749012544) (lf 13624713357) (lf 13624713357)) (node (lf 1080994218402152620) (lf 1153049057351761932) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97316510998665) (lf 1080971122617221136) (lf 7674728336952530599984) (lf 97316510998665)) (node (lf 132503030833297) (lf 9371765728147973521432) (lf 132503030833297) (lf 132503030833297)) (node (lf 1990867) (lf 1728696) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 828752501322055700) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595979) (lf 1008900885470511148) (lf 8781713131959281877052) (lf 2080595979)) (node (lf 137451571396778) (lf 9371846796239801221150) (lf 137451571396778) (lf 137451571396778)) (node (lf 1007643) (lf 1152998479547695112) (lf 1007643) (lf 1007643)) (node (lf 9445881521099734106334) (lf 134151828045866) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 1153014974101405732) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 1144046259834699888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 954857687056285740) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 114358605185036) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 3252619) (lf 6936768498711723900970) (lf 9731940485)) (node (lf 11879637135) (lf 900799098364952592) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 1008916275747618888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 129751902421006) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1153055656837546032) (lf 1220629)) (node (lf 4093943829) (lf 927825094175735832) (lf 4093943829) (lf 4093943829)) (node (lf 974937) (lf 1004399484933111844) (lf 974937) (lf 974937)) (node (lf 8121147507) (lf 6936777493816350752788) (lf 8121147507) (lf 8121147507))) (node (node (lf 999903581552427150) (lf 900819991971561526) (lf 1153051262549065832) (lf 999903581552427150)) (node (lf 1432213954964668446) (lf 6715389554328785485864) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1827023) (lf 129751499767816) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 107764085456946) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 1153019372147982372) (lf 40134926082057)) (node (lf 26941055131685) (lf 9371630615761105649680) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527523827993837576) (lf 7822320307239519846454) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608430249) (lf 1153012773467504652) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956871) (lf 3539325) (lf 7231970447087142141994) (lf 9731956871)) (node (lf 1071953479747289230) (lf 6198817661073102192664) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192783) (lf 9371954912317672259668) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 1062950676659535886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691192343) (lf 878296495940796446) (lf 1062953978012991550) (lf 3691192343)) (node (lf 135802505339063) (lf 7600815249972386922526) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023647) (lf 950373882396278832) (lf 2023647) (lf 2023647)) (node (lf 1693419988264484952) (lf 12349374500) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325151) (lf 8265006128515753967656) (lf 17114325151) (lf 17114325151)) (node (lf 876611) (lf 8560036922513145774088) (lf 876611) (lf 876611)) (node (lf 3211535) (lf 104466221613116) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3457297) (lf 134153036005436) (lf 548871)) (node (lf 10847144904496058220550) (lf 1144019869408149568) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1581121) (lf 7822320299542938452008) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 6936768480020026228744) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3539279) (lf 1062950678135930916) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 7379409277394614468624) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 8265069186607118663734) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461608) (lf 1153014972490792972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671480971) (lf 3473791) (lf 1153024870108856362) (lf 10671480971)) (node (lf 35737416605737) (lf 7822131139562495524888) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843385361) (lf 9372026976508780085344) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 8560136005003482988558) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282175639) (lf 900827138461597726) (lf 1044949475108126800) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 9371702681051725103134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002143725928598) (lf 1071972721602969648) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1007723) (lf 127554355527716) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335443) (lf 3227941) (lf 134154378182736) (lf 1335443)) (node (lf 57727112241161) (lf 1080977167783411747) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197695665) (lf 7379517379178834346028) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 8560136001704948105224) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3440993) (lf 1153035864822644772) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 9371702673355143708688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 900825486644019264) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1071957875780075532) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 1098979475960266800) (lf 44533509398537)) (node (lf 12953460909) (lf 7600833261072361553944) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 140752454844436) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 103364025614356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 900827139132686376) (lf 8560172059089269456956) (lf 101715094462601)) (node (lf 16845889725) (lf 7600923336363444011038) (lf 16845889725) (lf 16845889725)) (node (lf 15101272217) (lf 140752455172156) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 17181229094) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8781397866791225835556) (lf 11074084997)) (node (lf 97318121808009) (lf 1080987066810892384) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910645915652) (lf 8265042159511796252716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041038983332) (lf 828743704692031500) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624500363) (lf 3342701) (lf 1062950678270148646) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 9371765723749927010320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906414733) (lf 1144019866925072448) (lf 15906414733) (lf 15906414733)) (node (lf 13503521126143666995278) (lf 90169483231246) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 936828446616682632) (lf 1144003925214478352) (lf 8781587024572645507120) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 8855301930079440338968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632852) (lf 14161674320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 828753600833699860) (lf 8121131093) (lf 8121131093))) (node (node (lf 12617678988) (lf 1080971124496269356) (lf 1153051260133146692) (lf 12617678988)) (node (lf 4362575917) (lf 9371873817837565493278) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1153002877594271752) (lf 2056403) (lf 2056403)) (node (lf 141304358904033) (lf 104465416306736) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 1342096881098178570) (lf 5829855753602429288464) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8486430125394151096454) (lf 1080958476622889004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 17181016076) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1417357) (lf 3473785) (lf 8781442906086034505770) (lf 1417357)) (node (lf 11476983951) (lf 9371873810140984098832) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 8855392031758801862734) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 8560027918612425900046) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 1080953530968047640) (lf 9002857882564526833714) (lf 5704425477)) (node (lf 1387172460931350548) (lf 9371900836136794882072) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 974871) (lf 1004417077119418404) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 1098979474081218580) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351843) (lf 1080963977066709046) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8264916056523206393896) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 6272631650169745866760) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 127556100358206) (lf 1106053)) (node (lf 11342766215) (lf 954873085252239432) (lf 11342766215) (lf 11342766215)) (node (lf 1441187619047702576) (lf 9371846801737359360040) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 8707655911099364409352) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3391829) (lf 7231970443788607258660) (lf 92919001325703)) (node (lf 59926403964941) (lf 8855148803294062952464) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 8855392018564662329398) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992018976014504) (lf 7674638245168773726220) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13892837519) (lf 734170311808974864) (lf 8781695107665167712298) (lf 13892837519)) (node (lf 62126769446957) (lf 9371657641756916432920) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 1004396184787566604) (lf 14027448521) (lf 14027448521)) (node (lf 132507192074417) (lf 8781587005880947834894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282224791) (lf 1008895937332641822) (lf 1062977067757174888) (lf 12282224791)) (node (lf 106115288719529) (lf 7600833264370896437278) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 1062965522482430002) (lf 8120901717) (lf 8120901717)) (node (lf 2056435) (lf 17181212708) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3211559) (lf 134155988795496) (lf 872488965)) (node (lf 57727649128457) (lf 1008922871206674467) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 8855256905078282829868) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 1153024867827154952) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3539297) (lf 9003074047650059616292) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 7600833256674315042832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 8855365002464456196160) (lf 1663115) (lf 1663115)) (node (lf 13429734148749317144620) (lf 8707709956493916209164) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457605750792) (lf 900827137522073616) (lf 7674692308155511570480) (lf 10035389090457605750792)) (node (lf 11879653521) (lf 774702706844860440) (lf 11879653521) (lf 11879653521)) (node (lf 132505178546321) (lf 14966636582) (lf 132505178546321) (lf 132505178546321)) (node (lf 8892402629997261095088) (lf 127553281785876) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 828746454143238280) (lf 864785690750451747) (lf 8781587031169715273788) (lf 828746454143238280)) (node (lf 12819259563) (lf 864777997927317534) (lf 12819259563) (lf 12819259563)) (node (lf 1007709) (lf 140753864646772) (lf 1007709) (lf 1007709)) (node (lf 141304358985975) (lf 103365502009386) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 828755800930730020) (lf 13221601413)) (node (lf 128104447385737) (lf 123153356161091) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 7822347323339725979692) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 93467883945996) (lf 7449927719) (lf 7449927719))) (node (node (lf 1206988890263601156) (lf 3342703) (lf 8707709970787567370278) (lf 1206988890263601156)) (node (lf 8707709974640019669132) (lf 8265006115321614434320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129755929673868) (lf 927851482454802504) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203907735783) (lf 97866064740366) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936845489248239752) (lf 878288798956634136) (lf 8781695110963702595632) (lf 936845489248239752)) (node (lf 1089971177395601554) (lf 7822320290746845429784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098997070630109380) (lf 15839420524) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 958549) (lf 1153014973027663892) (lf 958549) (lf 958549))) (node (node (lf 10551960965571011592206) (lf 107213927415852) (lf 1153049061915164752) (lf 10551960965571011592206)) (node (lf 1548461) (lf 9371900839435329765406) (lf 1548461) (lf 1548461)) (node (lf 794717) (lf 96766150443016) (lf 794717) (lf 794717)) (node (lf 141304291786976) (lf 129754184122416) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8781442902787499622436) (lf 13356032135)) (node (lf 1342130965958639626) (lf 7084234350616960499728) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57729259986953) (lf 7600923349557583544374) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 6936714439023520940044) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789794827) (lf 3219847) (lf 8707664936990316838954) (lf 43432789794827)) (node (lf 16040419471) (lf 9371900831738748370960) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 1008919574282502222) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 828755799454334990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876933) (lf 1144003925751349272) (lf 882808893406216252) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 1080947481506611224) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777863) (lf 140751649669156) (lf 1777863) (lf 1777863)) (node (lf 17114783927) (lf 1153035863748902932) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 900825489529700416) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 7084369471799921393704) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441489) (lf 7231862342004387381256) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178761) (lf 13154844740) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 17181425726) (lf 1597573)) (node (lf 15503515783) (lf 1080973874818842696) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 927833890268758056) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 855785093397463048) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3539285) (lf 9002857874867945439268) (lf 92918464454789)) (node (lf 33538393350157) (lf 6715371526736136437776) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035209) (lf 9371954895824997842998) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1153018271025725452) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 711647910458277904) (lf 1153055656434892842) (lf 26939175854093)) (node (lf 62125695639569) (lf 7822176175558769311768) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573321) (lf 1004406080392364044) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347177) (lf 1153051256509267982) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261021641035644936) (lf 89620801847326) (lf 1071986466035187820) (lf 1261021641035644936)) (node (lf 864792845495894168) (lf 774706005379743774) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288921) (lf 134152767570015) (lf 6510288921) (lf 6510288921)) (node (lf 1711434936395595836) (lf 12349390886) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 17181802604) (lf 1409392645)) (node (lf 128104447402149) (lf 1080980466318344259) (lf 128104447402149) (lf 128104447402149)) (node (lf 614467) (lf 7600923344060025405484) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1153051256106614792) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3342691) (lf 828755801064947750) (lf 1006739467)) (node (lf 97318390243469) (lf 774698308798349328) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513099) (lf 8855392024062220468288) (lf 15906513099) (lf 15906513099)) (node (lf 16175177957) (lf 8707800028486463782924) (lf 16175177957) (lf 16175177957))) (node (node (lf 114908697059469) (lf 1008913528579162128) (lf 9002857881465015205936) (lf 114908697059469)) (node (lf 16174686353) (lf 8264961083723387158552) (lf 16174686353) (lf 16174686353)) (node (lf 680003) (lf 14966718512) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 6272631656766815633428) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667656) (lf 927848737165393964) (lf 8781695117560772362300) (lf 972878684850667656)) (node (lf 104466222563498) (lf 8265042151815214858270) (lf 104466222563498) (lf 104466222563498)) (node (lf 679963) (lf 828739306377019400) (lf 679963) (lf 679963)) (node (lf 141304358953151) (lf 127554758180906) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1105927) (lf 3506487) (lf 8707628904894762926116) (lf 1105927)) (node (lf 128105521160329) (lf 131952335061104) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 9371873825534146887724) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 103363488743436) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 3457393) (lf 1153051258119880742) (lf 11610988683)) (node (lf 11879669903) (lf 7600959357463881646096) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 954873080219074632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 107761669537806) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 9003074054247129382960) (lf 12013707411)) (node (lf 3422855189) (lf 9371846792941266337816) (lf 3422855189) (lf 3422855189)) (node (lf 1098995421161226388) (lf 2097375) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134706416615636) (lf 9002803822876323872788) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 122056462221454) (lf 1144021519279570988) (lf 1153055658985029712) (lf 122056462221454)) (node (lf 69823350956063) (lf 1080950780041494558) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 104462731952136) (lf 1040479) (lf 1040479)) (node (lf 1157564758318907584) (lf 12349489202) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 22541666230281) (lf 3375433) (lf 6936777502612443775012) (lf 22541666230281)) (node (lf 1400971) (lf 8264825971336519286800) (lf 1400971) (lf 1400971)) (node (lf 57729796874249) (lf 864791192066850870) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 1153011673955860492) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956875) (lf 3441021) (lf 1062950678538584106) (lf 9731956875)) (node (lf 16040583311) (lf 1080943083460100112) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 1144027563506466894) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 1153018271159943182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954846693886673028) (lf 774706000279396382) (lf 1071960077756121148) (lf 954846693886673028)) (node (lf 135802102669491) (lf 6715371534432717832222) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 950362887279837232) (lf 2023635) (lf 2023635)) (node (lf 1693419988264583272) (lf 93469494558756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 774711505958748292) (lf 954870336271843392) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325175) (lf 7379562412976084877352) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668560) (lf 1153011673687425032) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244301) (lf 15973417070) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 17181474884) (lf 1597575)) (node (lf 22542605918217) (lf 1144024264971190339) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 9371954888128416448552) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 140749837500424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3391835) (lf 8560172045895129923620) (lf 110512261111941)) (node (lf 59927477723173) (lf 7822176171160722800656) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 7600959383852160712768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 882806691430170636) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 774708755769425936) (lf 846777896827060272) (lf 44533509398543)) (node (lf 11216124835161333661712) (lf 9371702677753190219800) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101206729) (lf 14966489108) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347121) (lf 93468420816916) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1261056275853262856) (lf 774711505823563816) (lf 140753864425588) (lf 1261056275853262856)) (node (lf 864792845495894168) (lf 8264961087021922041886) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272277) (lf 1004417078730031164) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 127554489745446) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 828753601907441700) (lf 4630683653)) (node (lf 101716168335497) (lf 116556286296131) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 864785694508711980) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 6936615359831718608908) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3309929) (lf 8560081975002093977638) (lf 11476770955)) (node (lf 130304007577741) (lf 7822239221555506102288) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906463885) (lf 1008911877701107776) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 1153051256375050252) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 79172890550288) (lf 8560172052492199690288) (lf 114908697043081)) (node (lf 132503030800529) (lf 7379562404179991855128) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728659) (lf 1827000) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 6936714443421567451156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684796045) (lf 1008913530458210348) (lf 1153051259596275772) (lf 12684796045)) (node (lf 137451705614506) (lf 7822347315643144585246) (lf 137451705614506) (lf 137451705614506)) (node (lf 104576584825608356753915930) (lf 78074452492296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099733975230) (lf 17181261866) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 6567833613938326896676) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 139646433427491) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 9371900847131911159852) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 127552744914956) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611021453) (lf 3375481) (lf 7231916403891613597738) (lf 11611021453)) (node (lf 16040468647) (lf 9371846788543219826704) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644899552838074382) (lf 9371954905720602493000) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 130851414065166) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677893651) (lf 927831143637172248) (lf 846777896961278002) (lf 1677893651)) (node (lf 7852236837) (lf 9371873814539030609944) (lf 7852236837) (lf 7852236837)) (node (lf 729111) (lf 950357388916310052) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 9002812830075578630164) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 900819985864613942) (lf 1153052362060709992) (lf 303139)) (node (lf 12953575607) (lf 7084324435803647606824) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 130851011411976) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 114361155321906) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 846777896021753892) (lf 79791760533807327459983364)) (node (lf 33538393350187) (lf 6198817656675055681552) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 8265042165009354391606) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 6494019602851450667020) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113809185431687) (lf 3359103) (lf 7674692304856976687146) (lf 113809185431687)) (node (lf 1071961176731369614) (lf 6346391613663047041048) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412305) (lf 1080980466855444564) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488242360368) (lf 1098979473678565390) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691241495) (lf 819744752982736926) (lf 140750240546878) (lf 3691241495)) (node (lf 101717107859607) (lf 7822176178857304195102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 1004417077924724784) (lf 1826967) (lf 1826967)) (node (lf 1693419988130267224) (lf 103365099356196) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1026915284114751620) (lf 1080969474624847936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 8855301938875533361192) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 8781397851398063046664) (lf 942147) (lf 942147)) (node (lf 3244303) (lf 107764756545596) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548875) (lf 3490065) (lf 17181409340) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1144021520621748288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 8265042157312772997160) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 7231916385199915925512) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3178833) (lf 1071957877390688292) (lf 84122371432583)) (node (lf 59926403964965) (lf 7600770206279531741200) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 8855364996966898057270) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 828759097855049740) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892706443) (lf 3506559) (lf 8560226092389193351210) (lf 13892706443)) (node (lf 26941055115281) (lf 8264852997332330070040) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192721) (lf 1144037459111116896) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 9002857862773317533710) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 927848736225869854) (lf 1062963873617641552) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1098994319367241776) (lf 1777753) (lf 1777753)) (node (lf 17114816755) (lf 129753378816036) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597587) (lf 3309861) (lf 17181573200) (lf 1597587)) (node (lf 26940786647049) (lf 1080977167783411779) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 7600878308063751618604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 8707709954294892953608) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 8707908128071660404772) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 6715389541134645952528) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181295691) (lf 9371846814931498893376) (lf 7181295691) (lf 7181295691)) (node (lf 7315742765) (lf 1098979473544347660) (lf 7315742765) (lf 7315742765))) (node (node (lf 10035244958226898321416) (lf 864770297789153296) (lf 140749837828144) (lf 10035244958226898321416)) (node (lf 11879686289) (lf 7822194189957278826520) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 14161313828) (lf 16174948497) (lf 16174948497)) (node (lf 141303419117745) (lf 104463537258516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715094446217) (lf 954870334661230632) (lf 1153029269363392572) (lf 101715094446217)) (node (lf 12685041835) (lf 7822284265248361283614) (lf 12685041835) (lf 12685041835)) (node (lf 14564270233) (lf 1099008065611399276) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544365527102) (lf 96768432144426) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 1153012775078117412) (lf 13221568645)) (node (lf 128104984289445) (lf 1080987068958376032) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295834821) (lf 8855337969871575646252) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 1153002877862707212) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3162479) (lf 1098979475289178150) (lf 1155085)) (node (lf 8707709976289488486564) (lf 7379562399781945344016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332376260) (lf 7822347338732888768584) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203907735787) (lf 91268994875406) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638247921714299016) (lf 1143993478645571600) (lf 9002947953457562779696) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 864774699392434200) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 14966980688) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 6494019607249497178132) (lf 991349) (lf 991349))) (node (node (lf 12617678988) (lf 94566053412899) (lf 1153055658179723332) (lf 12617678988)) (node (lf 499757) (lf 8265096195010743402526) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 90169080578056) (lf 2056395) (lf 2056395)) (node (lf 141304358904001) (lf 107763951239216) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 7674638258362913259556) (lf 11208351879)) (node (lf 1342130966025822242) (lf 6198790635077291409424) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 6272631652368769122316) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 3506553) (lf 9002803834970951778346) (lf 1171471)) (node (lf 16040419495) (lf 8265096187314162008080) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 954876378753957966) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 8781388847497343172622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 1153024870645727282) (lf 10268876947)) (node (lf 1499191) (lf 8855446045267516456984) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1062965521542905892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 9002857866071852417044) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 1080971125167358006) (lf 1368227) (lf 1368227)) (node (lf 106115691372703) (lf 8855211866882985787432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348696) (lf 6493992579054663139336) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 17181327410) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 129755123646526) (lf 1138821)) (node (lf 15503532199) (lf 1008916278633300040) (lf 15503532199) (lf 15503532199)) (node (lf 175926223028272) (lf 7822347321140702724136) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 9002803816279254106120) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3424597) (lf 7674692301558441803812) (lf 110511187370119)) (node (lf 33538393350181) (lf 711647914015047696) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 954863184614424630) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 684626312694005776) (lf 1153049059365027882) (lf 7600770206283894702214)) (node (lf 62125695672337) (lf 6346436649659320827928) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206735) (lf 950356287794053132) (lf 15101206735) (lf 15101206735)) (node (lf 141303419363537) (lf 9002947934765865107470) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282159239) (lf 1008913529518686238) (lf 1071984267011932264) (lf 12282159239)) (node (lf 106115288719513) (lf 7822194193255813709854) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 140752455090226) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 93469628776486) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 17181769832) (lf 1409359877)) (node (lf 97318121824421) (lf 1008922871206674499) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 819749698234925100) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 3162467) (lf 1153051257985663012) (lf 7379454317793767399558)) (node (lf 130303739125925) (lf 7822194185559232315408) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 927847084408291392) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 1153024868095590412) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389090457605734408) (lf 927820693310562320) (lf 8560136023695180660784) (lf 10035389090457605734408)) (node (lf 16174686377) (lf 9371720692151699734552) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 14161362986) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 129752305074196) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972861642219094152) (lf 864785697394393132) (lf 9002947960054632546364) (lf 972861642219094152)) (node (lf 16845889715) (lf 9371810767442782191646) (lf 16845889715) (lf 16845889715)) (node (lf 761883) (lf 140753864745076) (lf 761883) (lf 761883)) (node (lf 141304358985967) (lf 104465013653546) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 6936741473815424745508) (lf 11074183301)) (node (lf 101716705222793) (lf 123158389522528) (lf 101716705222793) (lf 101716705222793)) (node (lf 15369674949) (lf 8265069181109560524844) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 96766418878476) (lf 16040927463) (lf 16040927463))) (node (node (lf 1206988890464952324) (lf 3375473) (lf 1153024869840420902) (lf 1206988890464952324)) (node (lf 8707709976289488437388) (lf 8855301925681393827856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756332327052) (lf 9371873840927309676616) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507192058063) (lf 12349194254) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 878294296514854936) (lf 9003056039848619868208) (lf 1204243)) (node (lf 4094058533) (lf 8265042148516679974936) (lf 4094058533) (lf 4094058533)) (node (lf 972894631594852500) (lf 15839518828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 134706416615636) (lf 6567833605142233874452) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399830) (lf 1144008871808172067) (lf 8781713142954398154832) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8855446048566051340318) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 97865662087176) (lf 761941) (lf 761941)) (node (lf 141304291786944) (lf 130853695766576) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 9002803831672416895012) (lf 7305658333200028598407)) (node (lf 1417387) (lf 7379382255796850196496) (lf 1417387) (lf 1417387)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 7010501415318493364236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 846777896424407082) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 8855446040869469945872) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 9371954909019137376334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 8560054940210190172174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295441557) (lf 1143997876692082712) (lf 936852088934760508) (lf 14295441557)) (node (lf 105015777091763) (lf 9372026936926361485336) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 140752454975524) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 1153049057888632852) (lf 16577781943) (lf 16577781943))) (node (node (lf 3020234789) (lf 900827140743299136) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117023) (lf 7379517376979811090472) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564909264) (lf 8560027915313891016712) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293449) (lf 13960151120) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 114362363281476) (lf 1138823)) (node (lf 8486322021408760414342) (lf 109962102505544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744829) (lf 9371873823335123632168) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925283) (lf 1044936277747367944) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3359063) (lf 1153024869706203172) (lf 110510650499205)) (node (lf 59927477755949) (lf 7084306408210998558736) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668906121) (lf 1080963974181027894) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 828760197366693900) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 878288798419763216) (lf 828760199782613040) (lf 44531361898509)) (node (lf 62126769446929) (lf 8264898033328603856920) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595529) (lf 140751649472524) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 1153055654555844622) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573011789929414664) (lf 107212987891742) (lf 1099008063799459948) (lf 10330573011789929414664)) (node (lf 105565532897448) (lf 9371720695450234617886) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 17181376595) (lf 8120901705) (lf 8120901705)) (node (lf 1711434936395464764) (lf 103365233573926) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 134156391448686) (lf 2483134469)) (node (lf 101716705222823) (lf 1080980471888609364) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 7822284272944942678060) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1153055654153191432) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3178857) (lf 6936741474914936373286) (lf 2885787659)) (node (lf 130304007577765) (lf 9371720687753653223440) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415693) (lf 954868682172563520) (lf 14027415693) (lf 14027415693)) (node (lf 132507057823917) (lf 8781587004781436207116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316511015049) (lf 1080953530431176720) (lf 1153024870511509552) (lf 97316511015049)) (node (lf 132503030833321) (lf 8855256894083166552088) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 14161428530) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 6493992585651732906004) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850651272) (lf 954857689941966892) (lf 9003056046445689634876) (lf 972878684850651272)) (node (lf 137451705696434) (lf 8855337962174994251806) (lf 137451705696434) (lf 137451705696434)) (node (lf 1007691) (lf 6936606350433440595976) (lf 1007691) (lf 1007691)) (node (lf 141304358887615) (lf 129753781469226) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006706695) (lf 3244351) (lf 8781415881189735350308) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 131954482544752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302198343) (lf 8265096202707324796972) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 104463000387596) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155211) (lf 3482023) (lf 6567833617236861780010) (lf 1155211)) (node (lf 16040468651) (lf 7822320286348798918672) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 9371900862525073948744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 114358739402766) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 1153051258790969392) (lf 12013723795)) (node (lf 7852154917) (lf 7822347312344609701912) (lf 7852154917) (lf 7852154917)) (node (lf 778329) (lf 1004396186398179364) (lf 778329) (lf 778329)) (node (lf 16443539668) (lf 1153018271562596372) (lf 16443539668) (lf 16443539668))) (node (node (lf 122058542669974) (lf 864791194952532022) (lf 8781713156148537688168) (lf 122058542669974)) (node (lf 69823216672799) (lf 9372026940224896368670) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 114358336749576) (lf 778271) (lf 778271)) (node (lf 141303352131776) (lf 103366038880306) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 8707664933691781955620) (lf 40133852274697)) (node (lf 1925291) (lf 8855121781696298680336) (lf 1925291) (lf 1925291)) (node (lf 99135754527527676485877828) (lf 9371810780636921724982) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 828753600296828940) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431691) (lf 3473789) (lf 1098979475557613610) (lf 113809185431691)) (node (lf 855780697633505422) (lf 9372026932528314974224) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434569) (lf 8855446078252865290324) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 846777894545358862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1098981675520393276) (lf 1237015)) (node (lf 105015777091751) (lf 7084306415907579953182) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1004406082808283184) (lf 1728663) (lf 1728663)) (node (lf 1693419988264583256) (lf 96768029491236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1026915284316102818) (lf 1008911876090232867) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1564831) (lf 7600923341861002149928) (lf 1564831) (lf 1564831)) (node (lf 1153045214564909264) (lf 6494001586253917896712) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293453) (lf 16376070260) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 127557308317776) (lf 1204363)) (node (lf 57727112241189) (lf 1144024269602144328) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 9372026945722454507560) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 7010609499510527197192) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3318163) (lf 1153029267752779812) (lf 92919001391241)) (node (lf 59926403915789) (lf 8264898028930557345808) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 7822320312737077985344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 936849886958714892) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 878296495001272336) (lf 855785096081817648) (lf 26939175837705)) (node (lf 11216124835161333628944) (lf 6715389545532692463640) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16174948553) (lf 950349691261059092) (lf 16174948553) (lf 16174948553)) (node (lf 132507057660081) (lf 96766955749396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261056275853246472) (lf 878296496611885096) (lf 9002866895261339729980) (lf 1261056275853246472)) (node (lf 105565532782744) (lf 8855256897381701435422) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564368585) (lf 1062965523153518652) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 129753513033766) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 6936723459416915230756) (lf 4630814725)) (node (lf 128105521160359) (lf 116561319755860) (lf 128105521160359) (lf 128105521160359)) (node (lf 55531042054213) (lf 9371810775139363586092) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 8781289767206029213708) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3342697) (lf 828760199111524390) (lf 13624254603)) (node (lf 103915460010125) (lf 8264961079325340647440) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513093) (lf 9371954901322555981888) (lf 15906513093) (lf 15906513093)) (node (lf 69826572574799) (lf 1153055654421626892) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559501) (lf 89619862323216) (lf 9002893910262034235440) (lf 114910844559501)) (node (lf 132504104607889) (lf 7600923333064909127704) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 14161510460) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 1212556) (lf 1080958476085461027) (lf 1153052359107919932) (lf 1212556)) (node (lf 1548349) (lf 8265069173412979130398) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 6493893499862860808200) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 97868346441776) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 828759099465662500) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 139648916504696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 8855446056262632734764) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187981) (lf 3408249) (lf 7674638261661448142890) (lf 1187981)) (node (lf 12819243151) (lf 7822347307946563190800) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967755) (lf 1080973869785677896) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718415) (lf 134149948997646) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677893637) (lf 927848735823216664) (lf 1062950679075455026) (lf 1677893637)) (node (lf 7852236821) (lf 8265096191712208519192) (lf 7852236821) (lf 7852236821)) (node (lf 778263) (lf 1004400584444756004) (lf 778263) (lf 778263)) (node (lf 8121147495) (lf 1153019371074240532) (lf 8121147495) (lf 8121147495))) (node (node (lf 319523) (lf 954870335600754742) (lf 1153052362329145452) (lf 319523)) (node (lf 1581247) (lf 7379472340983537303592) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 134149546344456) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 127555295051826) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 855785095276511268) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 6346391609265000529936) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 8855337975369133785142) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 828755799320117260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671497359) (lf 3383707) (lf 8560136020396645777450) (lf 10671497359)) (node (lf 1071961176731336846) (lf 7084261376612771282968) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434513) (lf 9372026969911710318676) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 140749837549582) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893331) (lf 878301993499017246) (lf 1044942878038360132) (lf 10268893331)) (node (lf 135802102669479) (lf 8264898036627138740254) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 1044951123838697520) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 104464611000356) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 864783495485456424) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 828755799051681800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293455) (lf 114361826410556) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p34968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48129b8c0771bad4dbe05f8028a6db01dc6e6536b820a00a29b4c56108f94d9e3c09304a6cb148c2f753638bbe17543b287a50f460f3c35f8be1021a07629afc5df26bd4d3e3c0934f23d94d862c885030bc94d7e1f081d6a6bb23fc47e930aa64f217443288ff1156205c4549327039d4d6e97b8179115a073c40fc869103d4d6629285f0a6af0fcc0eb535586ba41ea9a9c8a526a3238c40752f9862e03ac97c534fa4024c129a6c16b00514b0696081cea69723cc4788798a68b4d149a4c85d10ca23fc45588171152073c2d785e6a5e70f4c979930aa57b4af447e534790ba10229a2c3c308154d0e2ef83f703ad4d062ef933f87ee4ada1f7c5dd07de075a98ed31d102d4cf63c487870c394cee29d87870e794c4e3188686903b2074989840ca67317743c583fb0f854cde3a692da8aa314dc2a85335888e1532999c0df0a2612a426453318c621aea997c5370a994cb645588a8a40b05bc2a840b1a40a0662057c0af001a02c2995c31726531b545f353278aba179a992c15b02de2f8c29985890a894c8e36c86dd0c394c860b185448d9b0b9c1da46c78d8e1b3430e52df87864b7a98fc1b501760174976531d91fe22821f3c5df07ce4bfa917c18b245d4c6e07981d4a5a7163c29992d2a63347bc98bc40b262b22a4989c8ab10c94c461e192b8a5ab4b54446530f91424c3647f88fca61717543b283d30f494c260ad81c0a60f05bc0e053058baa1d941eb87a4a60709dc30e530187e64bfe0c681d6a5fb084c1c552fb8b5e1e5a97ccbe10a322f9a97bc5950bcd4bd63d292f391fa23fc42e840aa5e30f542eb85cd25724b64478855b11e6228c2f352ef8eca0f4c96c52ed82da059c01452eb88b61282974d21b0f2d4b9e47988f0a5cb163c29985cf02c64b4a96dc58f0a66172c96d52e3a43e151296dc16325b54b8644988ab11f21e5a96fc797243647ba447c8e3111d4b76299858925b7151490f91eea5b317543c092b90f4a4b5e47892d591e62402969c54503324b4644688f310194b3e1fc87bca59b06040d852cb8f2e179c90dd21b11e14b26075812ca58f22ac40e52c58eee4b0e45488ab11cd4b0620592bf902e4af647f885ca5770f447f552b98f021e5a95bc18103ad4ad62ec924a83e300fc0f852b38b3e153a958c4470a9d4abe2cd819c8cbf197c32e8584a55b1e2c3b687bca503079c32f9280a557239c954c8ab10254a0e31f9282a54f18c434252a58c661a1223fc63508fe1a22951c1dd050e099a462c8c510454a8630986baa53f1c64318865504761a12134c693017209a2222c43108894a760f5873906994a6e0f5873b069921c644f8870a53307ac302834ca52f12f42e452958c721d42949c4bb0b914a46328861ca51f117c014528d816e0332945c4310a82110a944c1eb00320d32943c63324d14a162cf8584a507152c3ab528180da085a45dc8db117549fe34a86baa4fb18dc0fe527b91fe23723ecc7d900151f763ee800aa4d718f435d431fa4d60c7a8f4c1e523d149e625c85c8902b06743f5c7eb102949de2e384ca83f7079431b81faa4eb18f4939c1e503f549c6034858483eb079402582bf03e91f6e34881e10fb523164768842906b19040fbc1e503ed1f6e05b86ad11821f6c41a82688fcb1f94462482b91d620aa937c1e500a6190c0fd482f91821ab23f0c7e1105d22d61338691107a17fc3f288b489cf10e403484e70cb21192133c69104cd49b634b86990b9149ae41588eb108149a639c8750a4cf02dc13f8264906f23b441b52658c82498e0f2926283fb07940fe5263809607f2930c32f06662f7292fc43700a6190c229420383be080a92ec1e50c6e07da92dc8eb106949662b88388a4af006422f81750b4e12823fbc89f0fed49562cf85508feb1fd4437c8db10dd494e121925183ca07d2927c1e500a6190c0fc482591b62092926c7f3019922c63f088b10bfd492e2ce85f0a493078402d8204a48f23fc40b52458e9a2baa921c0590c960812920cbe90cda312291fc1eb005205540df40c5818a172291ec739247718cc3a7523981861722916c8e111c621823f4d22d16f22ee43358bb68fcf239447387e70fd221e4409847d0ac6066a91bc8e5246b235c43c52338bb2168c29585f0a4632c045848669161548be07c81d4a45b48b45c18669170148b6336866f17a91a36390868b8d1a1804345522b8bb214dc2ce8584a453088c10d8deea44f00640068175037d48962ec850f095213aa907c5db241d11fe246847f0b09488e1dd84a38f1e1e3430e449d894615b424e469f83ca190c0fe469d8d3e1a742e452218b4e06d290fc8a3243b23cc446521b91e6228a258c4b109e148667c082431f8d485e72482431c9d48560f281e704b9484e2ee85850f5a1722441c7e91105157e2b2855f0f4948462ed845b09521434275520f88b613ba906c78b0f7d482e2ec851d0bdd482625484c6a40f17743b6878b0f860bb41dc5205902e23fc40552038f4a480640e88ab120d06de35085c8835b06dc2b881aca3ff192434986c4a3fb18cc34151fb8afe15bc8fcc0a5093d47de2cd8776a3eb0f448f651f38dd61b9c8d951f182de16a60d781b1013e0e5a2abc5330aae16a42a251ef8ba216242e585e6a3db05f40e751eb8b2a178a05fc0bf0b9147a602781fca3cf078413351e582aa0d328f1c1dd03e1) (ReplayFast.packedGroup 6 0x4e8628084fb1866484461a481787aa1d742eb81790b364e8440b47e38016227c3f1535b8bae4d6a9e2c17903314f0e10d8fc0a78312b42e453bf80ea06728f6c5d707ae47b29b1c5dd26c54e2e27984fd271630d29dec7590ec216140c28c22a77706b49dcc1af030a0e5a449c8ab1125202643488089bfb14ac05793b31c21200e9a888029be738cc6f9821f1bf923fe47f887aa76f193c37053b586260c4455953b380ea01e4591419f955601ec5344195833e15740ca533f8bb24cfa9d8c199275f4d4443053358a6e4cd29d6c53725614eae337859700f2115c27c847ca75322b49d3c8670821235646b88d4a74b217420753a191fe217446e880b081e1dec116819ca737145c90752c18bae4b02478c77707070e0c4785399a5ce217a9c7c3f5240e4dca901c5d524054e263a3899f8b36267a97ac5d525e94dce2ef818d03b54cae334847c97cb1db42ee8be4a55b12a42e44be587ea2f925f5c66908ed2fa63c0874717b52f9e179839f07112f96956878b0f862f8e36a87d696e74cac3bb4b0f81c60712549c59323de1d2496248fd8ba217343c09388902f205c47e81cf0b761e92295ca9307962a4c29583e716e6175c5f28be907ba4d3c0e08beb02b61d749b984290f962f9c9948be3260e2c3a994c5cf26514dce549852b07ce2dcc5f4838f161f2c3c9b4c59b02f21d1c4cf5357a5561dda9a7c3dd0bb21f24956438391e6237a1c0c3810b060e0a994c7810eba14cc2c68745269d4be69b48772a407480c0e74be182de2f825f2ca930a560f9c5b992f9161e05e45f28be90b2617442e685e7114a238c407930187964c240cc52f995260f2c0e0939b17c92f860c285a103612f7e29987450a892f762ef930095274d5c5b992f9161e05e45f49329152616745f1874525c92a4e5ee92f926ae2dcc99485d90be62a4c1ea8beb0f8a0e7c5ef4a93a65217642f8852515262f749ab8b7325f22c3c0bc8be90b36175c9cc88ff102e074c075850f17c14d8e1fa92aca5f32f7499485d90b4a17cc2f8935716e614941e18a9325f2102c20883d5271d4be699485d90b4a17c42928a9326e613cc295818526ae2dcc5ee885f10c623cc46b888d100a4d8c0df81af018e01c409492f9025d4d8e5f4815b02de4d8a9cfc3f11f894d5e99485d9260214aa994cbdd0a562fa45f285d10b2617342f388a9114a22ac4718865101e4ca4587935716e605e40cc815b03820efc205839f079e0f5469e8ff917d61f5c3b6878b27414d5e295818d26ad4ca62e88be917ba164c2e685e70a5606149ab8b73115222ac4738865114623cc478939f077e1d1c205841117b64bc43bb877d0f360f3c3bf8beb0eb21bcc2ee93290f854d5e29585df26ad4afe95f840ea7474af420653a18daa1f0a9a7c545111a224c47988ab11be240447c87730f461b943c952cba43a237a92ac0df0299024e0498087005116d63ae92d88a5714ac1e585b497b717442c985cd2595267629b92548b6b2f6c4ce8b7302fa16d458781c117b62fa42cd876102b64e844cfc199255647da2dac99f17ca17644ce8b730a562f6c5f485a526e617cc3e4934f17d616bc2da936703824c1c47e815b17c623fc2c6888b0a89267629585df133e2f944ce8beb07de1f242b885f2933f2fa45ed87610ba2164c2e685e7115222ac47381c12742267c8fb8b0ea70b1d143bb536397c614cc2c685cf0a89214e47f8852933f2fa42c98bdb0ec24e844cf9325911a23cc98fc8df0eed267e2e693a1264926764cf899d0a564c7c5878781080a2fa45ed8761274247dc46e88ff11fa4e149b183cf17ce1f2c930842aa7431d1c5f4531f8bbe06042d281d703aa17cc20b841b03864c7c0e046d98db24d129cfc1c12737056c5f48593260e2f8c971c5330b9647bc3a492e2a6bb4c3446e489791fe225c2b353458ece1dac30e532b86be066295dc5bb260914ae5ed8be917ba4cac5b9817d07a214ac587839d0b363fe495d8bdf0f8a4d745f54bdf97d22f9c9cd923317be1a2c3348ff0a5772f6c5ee852b073a3fe49958b7325760fe43e8452ba68a2f942ec85a50be62f6c5ee932b16e617c429187cf26e62fa43b0939f0eee165c5ef852b072e4e6a9cfc3d102fa2fa43b088dd11c223fc471885310c20dac2058343077e4e763c583f9076d4d165ed8bdd26562dcc1e8817d0bae2fa42c99344a72f0d3c7bd53938b961d2496e532b97b62fa45ee9397161e0e740bd859b1ff24cac9c9939b0f8a2fac1e9935d8f024d749cc539b95262f745f38341062e3f02433c86910cd4e6642e880b081606641df9308a72f177c0c081d7265616942f985f10a46100c3e7532ba72e4cac3e85397872e3fe29b9cbe90e7e1d149b95395920a220646b8880a727177c5f48bdb0ec248cc5ef85970a4a4ad42f88be30ae2169429981d5161e04040bd8be10ba6115c2b3889711fe23743a291f6a69f1f249a78beaa72301dc0ce538f862e2fac3e28be6a69f175c1eb934ea71b1d1c3bb538b8da6116c25484e8a7131e9498785e6a70f14bc2fa532b97ba177c1fd9383256e07642c1839d267203fc1718a9326563f029c2c5d517d21d843c087a4a707177c1fd81d6a703165c9bfc6690ef54df62ec9300a607128c981537b87ba4de61e58426a6ef164428085e2a6eb14ec2e4530387e20edc1dc834926054dce5f192058a6e)) (q (ReplayFast.packedGroup 6 0x33e41387f7019d495e0b18b20a487116c24c52298086011c2a7520780c616120c4c189005147c62e993a0916b078445a48f38b4247c2476c5cd27d523ae2e692de91c717449a448e18ba24c9a3f3c5990fcd236e006925691af172c96e47db851a1f6a466c04b0d3d232e1f89206918f0d7c9ff48c3860a4ed245fc5d126c107c631781f09167088491448ab844a490a434c1e124cd099e0f0826683a3175c0e8420183be08022f5c5d10bd50d160f18344840b077c102420983be0822132c1e104c909ae0f0826a84db0784136444188621102221c4310885151e299854689af174c26b45458a6615122a1c5330a8517a62e885e88f4b17543d241cd8bae07320e9c5d703a51e9e2ea87a68f4717543d147ab8baa1eaa26ec5d309b9136e2e984da89ab174c26a44d98ba61362428c86910a11f7e45587de900f22ac403400b91b6002a3eec8ed0fb921b6476886c904723b441148af91da230a402c8d71009159e4718566913f238c47045bd91e616f2426c8f3109920fe479883e90b7216c466489d90b622fa439c85b10e51ffe44f87fe8fdf227c3f74859919621622ffc8eb0bfd1f6647587d8913723ac46347f991d61fe22ffc8af0bfd226645985fe8b7b22742de45679132159a3efc89b0acd002e3ef800a840f077c10353658ba24dda9acc6330ea14cee0be81cf8bae073a2f2c59506e717442f241578e72055c1b9834ca66b167c99a53218302075a3d4c5d50f5147de3b091f6a3eb175c8fa52b38bb24d62925c537256509a60f08268a45f177c917520d8bba4832258c5db0961114e21b84528e7b14ec39e41598a7a05620fcc1e503f1085e0f382168beb17642fa45f38bb217ca2f8c5d90be1155629b85548a9f14dc2a745538a6e154a275c5db09d517de2ec85f688cb10e423244ed8bb613b2274c5db09d113be2ed84ee89e3176c27847c38bba1f0a3ddc5dd0f751efe2ee87be869b07ac1a651e583d647920eac5df03a91ef62ee87bc8f8317743e0520b8ece4cea6fec5a3241521e601492ed02fe06ba2f7d2ff187511ee23d8b210a5630f42f78dfd155201d470880af1bc237f45548e11186619bc2cd85d90f8a30fc3ae877b11be239447988d710f24eac61a8519249630dc29985cf0e8a4c82708c5d90b4614a42f84dfd8b361764919852f1866492c3378c370a661d142e7877d11be23cc99045ef987a1764590852b187619ac9b2941f15520d0403a83151bfa38448a885a3092a17baa0fc5d90a4a17d29b2cc3d0a5630ec3358b2126ca2aa41a08075062a4fc4057868b1c154fc62d193f0a83b1d1c3be541b820648929b2cb210a5648cc619807b0d1630f461d866b1bb24d942b685ed203e13dc61a9225266603f402380aca6cb48cc9b2541982b606faa0bc0df03855056063812ea82706341fe81db8bbe076a0ebc5df03ad50460bc816303314e2e2ee938aa81f056c9fd540d8bbe48bc06881310052061c0ea53fb81be06fa9d0c1cd0b72135a97fc4fb2742040c61a52b1803205d28f5c17b1b2f16542e8819d26a647aa454c4a90995205640a88ac911b03fc408c3f703b3177c0ec447b873e11ea407d35d0eed179e2ee840125fd178e02080a688f714ac5908c3d187211ec2f18c330b9a20422f1c52b164230f461c859f186e178c446940c8bc7167c61b8c3d18722c84295888d0fad11ee2958b21187a30e423d85e30fae17344468c370e8e14dc2ca85d10bce22a445288ab11c6239c40787770aca06640ad92b0911b14cc2e6859523de228c45488a511e622ac471888d11ce203c9fd45e38a5630f42ca85d10b9a365c61d866b23261d1c8ce877d0c66238434288e30c16193c45286bb2336178c3739198a81b30f42958c3b0cd6464c61b8745233a18cc3a7940b8c1a1a12a04c5cd0f021d749f55321911a4c826cbc52b1b2e36642e685950ba2179c45188a9114a23cc45588e3111a239c40793fb186e1d1c3bb877d0aca06640ce815b0456153c927908aa7f71d142a187770efa10f42b28663033a01c403a93fb093915363ae8a9288f714ac5908c3d187230cc337854d08f630daa03c0db02e606faa02c66f08f515366198c3d164214ac2a691eea807034401454018bb6116c2c253ff86c241f298dc5df26354fc62ec851d0be14d962958c3318762c8403d85d926b22aa41a080af062a373297bc89311f14b3e2ec9364902717743c592ce9023174497b854d9152229445588e311ce203c9e6447b8a6e01ec2cd93f10aca15840ce88111026235c455887911ce11ec3be843d0e7e15329fec88d0aca23cc406819a81f303cc07c8028a7f714b455453cd8b3601ec33793cca7f306049c153f78ba2179a9f5c59327d54fd63b08776a7e70e0c3cb53f18a6e166c33793ef0ef6158c47288e711ae22ac43c881308f6065421e815b0a9d4fbe2cd807b0cde0674955877aa7db143c26352b78bb24ada9f5c8f10f2d4fa646f8772a7cf175c0bc81cea7cb48b420453e382b6065295ed2bd081d49ee0ad855090f749ec43d53e18cd61d743bd487791c621da9efd35303294f769d7819ca7b7203c471886108154f6635e82f8a7af01ec55553cda79a06729eac0ff0295212646d8848a70f17649c353d38eda177435e83ff0f854f463b0877aa79f4ec420853cd8aca1dea9e5c66b0cde311a9e4c45708f94f1e47088e311a5) (q (ReplayFast.packedGroup 6 0x4c7a97fcc371872162404d8c33187614042e58373114a227c61e87d70cd21d143b9875d0ec230fc9b18c228ea706040ea409b801630e497f875301422aa461b85890136056c0d3874d187a064ca12938b0fa2467204dcc3925fe1d4c4d789b30016026c04780a50b4e06fc06b802902fe05640d88347072d50562c181b4914f220445353c1872e06d29dec56309ad1d4e61b800b0b4e172c2c489af1366147c61e87450ea651cc90e88df0eee1df43ae8663187e128446d85dd0f1615cc9e092ec8ea7002c2d381af0aee15f42c093bd09361ddc21e8752a5ff30dc61c8c3b25fe2aa428385cb0b120dcc45188ad243a2024a3985070016169c4d789b3292e01c4052852b037e0c54a0a5497837e06bc07180d7292b060c43c54938b720732a48d30d11fe52363c086bf0f46158426d52ff9876002c2d380a125fe523461e548fa5da4feaa46c7450b9616240058373284a22940ad889f035e15dc2be8581277a1ddaa39c15b28e5522e21e873f265d520e2bf84f0a90314dc2e4854f28f312ec0df5449a46e11f292bd3250a891cee39d91e49643031ca0c400b9642495c279800b0b1e165461b92b51871002ea3c8c3b09e6002c554948118724ad470885f10bea30dc6198c3d0ada1f142e784f90e8a30fc61a87810eba12a427486bd0e061e8c2638901087a5122a40c4f300162aa428184fd186630d422d84a90dae13a2a3cc4f300162aa42838505187251fc61952579642495c2cd8c3ca4af495c61b948128f2520c61c94858a464ad2a41cb210b9a30f43a39482a903495c61b8b21187651e4a4085cd1872167495a93f129155206a3c8c3b24ae30dc59094810b3a4ad4a42948b9866521c0ad8c3d0cd21f9ca0e548982f203ac0cb9441a6a25102a43c54f098206faa42d3f129035204a3c8b21187230f4a41c373114a227c3bb85651b2d51e6a3c8c390b9a2c840058aa900ee30cca409257186e167c61c8373114a227c9a88c3d28c2056c9d654818e8e30f2a3fc5a30be1495e5909257187a1d14a1e8c2317ba30f43a292570b9e2c845c4817902c650842a2547d90ee11f2a3dc163284251d292bd257187251e6590800b155201dc9f88c32a8ef01440df54758b9e058ca39543b8b321cfc2aa843d08f350ec23c54738e9a1512a38c05d015151be3c0945d8eba5172a36c17928d703ac8f854698f161ef2a33c90302f6159aa32c881103550de2ca9436a8c71e043d154618332517e2b28776a4af495ca128c3ca8bb1afc3d152d1a5a20652a2dc4ab0c3951662db87a2a8af16ec3d252bba48e4c348f6d2bb23d951563a48163133d514e2ce85f6a8a31ab445788b8a89f1e04a26c75d0f45512e1d985c8a60b4c149ae91f6a89348742a15447a8664aac9e85445808602a2a21c78b0b9150d606b9434a883206443f91f0a87f209c2e4543da8664aac8fb542b87ae50ac982543b8ac60672a1cc75d0f4949ee39f927aa86f058ca125435895a1322a19c17b033950c63ae88fca85f115c26b541b82b6492a9a6c66925f117be31c86ba88f712ac2e44189831e0622005c5ef001613cc23d92b5256617d461b8587187a506c19e87c5187e173c3a2934d0eba1e04445921d111e4c3446f88f50f461dcc3c986bd0cc61a94396541ba56615b49f88c33187613dca0d8c34a857241c96381d2a69b1d142e7940f0a8917be23d85ef1872002c27989af136650ac61984f5186a0cf406f814d011202549a6542d8dae13b2a15c47b0bde30f461c800b09e62c840518681093a10f42238c370b2a487e2e5874523de487c2a145ef987217bc005534d8952037c99984cb029206fc35a80f7269a114aa13d21d11464fda965d22f026a034406d94268017002c29292ca91b3220c46c52df8c6647f496ec60d0ea14b2e590942b164230f461c859525be22949a88199187a002c59092cb00e204e496e8c390b2a205496f532b88ae4caa965cb21259650ae0bd817918462f745c452cb82b6002c4d789b324ae30dc9658b89245e501c0df813501a2509e0ea9423830e00a2965cb211872002c61e92df114223fc92392cb08f54dde3ae931f8f021e9296ec17702f207545c452cb8a42144c06f8c33186a115c8f880e7065a050a462c5950bd51d5e2b881d48ea74b2c2a14667895213a20c9c7570c0a1d4a005c19300162c8495a8c37187a0c862c787450b9e1514969921d0aca4c7a0c9c00b256a4b72005cc390016064c5c48c3d135e26cc7f78f2b28464ddc61b400b801630f423d811104323fbc6eb82550492093c051901f1f063f246198667007619a48f188c50641002e61c800b03262e24a138c37135e26cc7f793771e5550a62dc84d6a6ef48bc0b9816b00520e640c6931a83272c842ca817926ee0662005c07108f6002c5c490270fae0cf49ea400ba84e30dc0178b210326056c0388c390b2a044423d8219136226b42e68373204e22843eb92470dc60cf49da8fc9029630cc19080e700e621140e681b90376002aa13cc39187a495ca11c5cb16421654a1154258b96508e3a28373243e15123f1c7e3113150869688196a7ff082c17f53eb84160e229a4d3490ee54ed62cf93aca7431d148fb5327a64e067234fc0530d3d4dde5908c3d0b364c9e9a89326a6c34b0c2f553498ac211da993c8a50bd54b7e2cd85eaa5bb495c61b526781fe504a413c4ad0051) (ReplayFast.packedGroup 6 0x3f5e7908fd706b63de2aaec2ed03b52dce9fb88a5113e4d445b9555b8eca23f2aacc74d11ad509e2e59426a807036ca0155578eca0daaaaac0e10051554e04d8440aaa30f840ec554f830e4d7aaa6c77707061e6aaa5c18703ad4b1696293f6aa9319cc03f87ef1179551e13783b4aa8b171c3df551582f65452a11c18b2845550e07f81d8aa8316342cb8b4c87df1f242f9857107dd4c963a29324aa7f1d1481c553d821a0762a9dc07109354ef622b93bca64b4c942a1551182c654428cfd19f2a6d54e625b85c8aa6f0f2c0e04f259e4a0d3c78c55358e8e54ce0c99038a913115ca4455318b9e1d14970d2e10a8954be3b094fe909f151442783628a5b1a04296849c8aaf155ca98952f21b60a6c73e553184f60a441478e80aa5f0a0c1428e888aaf155c8308e69051241222abc5571cce0a5482752b184f60a4c14791008ef30a0c14391308aaf09fc13e8e6c8a8f0034958446d809e11ae32081fc803f003c00f817488d314cc234888b112a487444b87eb11be066c2368778816305e405893e688d314cc2ab854708d6066c40587eb112e23a4234446b88d611cc44b88dd0ef1522603b9488a61f16b49fb4491a61e0dca241c49109061612a96c6530ca21612a95c6e105f50bd617a84eaaa1b172c2a242f585ea13a2a85c1e104f607c29aac283051e43a28b4d1692a164d548b3550b86a60d5c84b5169a16645a48e05507aa1a541c1a9950aaa3f18f4a8f552980e2198c12d551f858607f2a8dc75d0ec22b12a89c5cb24ad467e1ef83cb233e070aa7dc8a502f653ea969c17b0331467e969951b07260f2c0ad804902ea054c0aa935f076e0ed43bf826f233d5436802950d1fc9467e0c98393071a544c3a39005078e30a45c7919f18b9544e2c683210b9e547ca8e550182aa05d2969c38d0726056ca8d95010796064c0e1804902ea055496983df2a514b4ea95951307ae2c2c9698bcaaa572ce49698c8eaa5354a480983531fb154061c983cb07c25402a94cffb0836401aa93c75d29fd467e3a3930507ae467c5935525a5ee4ae28cfc3c7233d548e3a3880f8f02203c3d255218eee4b0c1b9551f8eba1d8459d551d8e8a495aa8dc39307960f8c8f5951982aa545e0ba80490385539639c91e4a5a7173c3a694e525a654560bc8ba0aa2734045b88c9b2a23173ca72550f81720992a86c34f1f15542e1ae8f78aa0f541c7eb55098a3217d2a83c3571ef954162d785ad240545a61a79168aa0709bc1dc550183ae070c0c3804902e953fe2c694fd8e8a173c92b54fba6a20662a7cc17b133d213e449884ea9ef148c2fa54f5906e210aa79ce391b7a047c76554f18a0e17a2a77c3d102fa53b6471840aa9d7148406f8146889b11340b9924aa9d31f9435654e780ea06529ebc52b00ea4f5aa72c17b0e9a4b4aa71c00f015153869738796a9bf01d4096526b8d3649aaa6ec6d50f7d536e95d88a0a9b3144427654d780c2178aa6ac43b0b91534e2e6875d27ee5346452889f2719533e36a87c088d311a43bc54cd8f8e0f8c36a920ca9974e8496191eea993172c1b954c78da613a298ed31d23dd527e2c181da987b1d1461e54938eba51528f6c90323d951ce31e9262a8931d743bb541d8656082c12c467b8cf619fc30e53d38e8e316a44cc89910e211028f5c78b076d30fe06b81c4987b1e043ae87930ee61b943d14c3b81d6524c26c4c3784ee0ee261ac0eb039930ce3b0817b28a92aa603a91ea813721cc414400b80162aa40b7809a88cb11942c2409b8016026c5548c238b4a521c95a4b8981d650ba554caa917124d040054aa9a89230dc04d800b0b4a17c42878c3525662aa407585cf27e230cc22b85d30a4630ec2c584f30a6651cc445888f0e9a23fca4888f509b6135c61f85b70f2630f4372941d0f164f4c6115449986e026c9f88c33001616942f8850f186a115c2e985231876162c27985330e9a51249a08b88a893002c04d85a5187a19a4a0e8c23030a06bc0d880712892527aa0ec17d0ec250749dec7df11cd30e60be93670eca159c48149b3a77a07324d7c06908c9026e005809b135e26cc61c816f0b4215442a7863f295e53040df875101ae1cdc39c9481005215f40ac54c5a65a4fdaa5fc7370ea130e6005809b0b4205bca5f8c39035a06c491494c3030602aa61ccc39297e30cc2c8809b001616840b785510e7e1734a618aa90a060dcc452889f293e30f2a61c16f27f55306228854ea97f026c00594bd8b4205bc9d654bb901223eaa5cc78b0f8552de227854ea96b06140da54b386ba3deaa58c45b09d152be0468183035d52b6335877ca957227c43b9348a95302840d6443f8a4e10faa53c56f0b0606ba97fc5270e61026e61c92ff0135528e254816d01be4ccc26586b508a54bfe0ad8c370b96162497f9427a84e1512a50c0df266612a4a4cc4530c76132a97fc74d186d26c60ed89ad820a0424014443f81be132a04dc09b186630e421f850327f62aa221fd2ff013630cc61c8c37187a16242e583730e9a228c90e9499087e4b9c37189b1135a528433294a3077e0702a16c511095250b2a52c45728d548262889208a9472f6c3cd87830f0a20be2ff882ea943229444f877ca5f301e433792f8a93f002c3be87770cde1d8429583911845527604f81aca937060498d922f25d952663a68542a92f0d2439e538b8eca)))) (q (q (ReplayFast.packedGroup 6 0xb441c450ed8ade160c3b685a8a1cf43b4873829304f64442873d155050e439aa54c17f02b1085610a8216a773169c05093b9295158d622f806eac67017402080aaac630fe44098be329714e162d381af036202941cb40858b1a4e12041c083000202123bac7750ab61df29f5c6d7296125fe1ff876d030a0e449f5497d92fa25fc014562f8306023c0d7520f8dae483ab16c76d0ece0d32b15c3c30e8e23c2b14c1db2c4f15c42f856258ada17c22d9c5d5261a225c2d99438ac47146c3abc7570be158860c581530051587e30881e703d2185c37082f8962719ac3348b1281f70cb407d55738eba55ca972c74d25c951ee2c7947aac3b166c9df543d8b3650f2a56c59b2959511e2cd9446a85705f4a1548eb8e9a23aa10ac1e7042956b62b695ac8ef309ec3bc521f8b12487ab0dc59b2865567e3c0930a9b3b08e46ce55418c9e567a83bc04520ed51d62cd954083e3163ca3a41dd83ba07c2994c5d5265158660c0935eac2f16742a755b3871e0614ad956158d7e55f43d3561391aa1bfa3dfc76b0ece4cf436387bea50b14dc94248f18eba23c495c51cb886e186430391ca880f3fac2038fc0ac23465c8b9835d2109583e1ef8426ac1b185430390690d76582e21b843b01be149c26452e18e9a4b82a98c5892a6158261e583e323d547663418de323b14fb697392b8a08b10dc21d93ec9bf7167499749b5936a275435f89c49be737ec6f9822504564112acec4370c32181c2d091cb8ea24cba869c525099141a621b843b01be1332821d1c922821ba48e54e33848a07e26fdce3321a608748544de3ab3a291a459cde320d222cc82182271bf5557eaaf9220ac0f1e94b02c565039d580e0f69595053a5682b00d5ff21ea0a4c86c55ff84f60a1c89155fb8eda57ea6fbc5a11bed42f67438ea3050239fa834cde31c1641a410e90bcabfb091caf755fb830a1612a12c18d0711490e28b92428f370c3c9ad47958f2a16b43cd535b8d521bea6b1c5932849356e2d685bb26b5355e6ad8d631ae60a3c6ab4d6384fa358a6adcd771ab60a0c6b84d7d9ade36941478d8a9acb35f46b246cb8da21b2c30e55f99a6a350414b8d4eabef2ffc3a28bf8abeb07ac0f483baa9af34d46a0828f1a5122ae0ef88aa9b3b04eca6b4d7d9afa0a3c6ce55f391c6103a6b1c27b1ac5566e025959aabe334a469a827b1a6157be31b95ed809607e2af5cd291a9e0a4c69a4d0babd6344468a828f1a1557aeaf58d5b052a358aaf5c291053635daaf4c637049a577602281f884830904aee55e78bba176439387d2abaf17742ec871d0fa509ce1398271042a575c10b55e58cb6085aaf1c4950155085630782150051578632a8216abbf018402e82fa8fb718ac3ed55dd8caa576e0308216abb31a3c35654f589a647fa18ed4f50639083e1078258abaf007430e55d5817209aaae9c69304d5574602d95cf8c9a0812ae6c0bb021d572e02d864b0409572627e8507182553262c494c8ab8f081433995c5913a20caae1c05d021d57062d285f2819700e422087f5019556fe01891e2ab7b00dc8f1407f80fe56ee43987f0ab730facaa155b78b4a4acaadac45709ea135aad9c5a5036156c608694128d9f164c2c88cde88c31b3c23084e8ab5f12a428886b5089e131a023c48f0c6a011c22955ad8b02121c0d755ab8b2213d41b955a98b2217aaad3c0e50389229e27d86bf2b4e1e8c2ad856106e6229c26a55a7920a241c440932d09aa15641b955a5a62e4fdaab8ce8920c20a7c89853cb8eba55c26fbc16f0a9d379e23386829bc7379c1148223045a378a6f3cde70456087c6fb503ba796569489b4de7a076379aad2d07105363a529e5d3cb212e0a4475753cb851e0a5473a50e1a1c243fc848827b225d4386870827d051e414a870d06905064382920c52b2796490463240ad808602b2ad1cf791f26087c7ef5595ab46565474082871cd956561469594ab473ab4849828522015686ad0828905364152ad0ce83050639c2887d1b9221e0a0c855559f8e024a9aaceca4f0cd22842acdc63d03f1566628785f6ab2f39341418e48ab2b0a7c827559380964942ac8d19f07353d161ac8f44a23309ec140827f20e6457ca8f8e96a1db4164856828120dd435e1438f2ea077089481d5077848a4942825d04b21ae446413d9076a1af0a04143905ca09743b486b829320953d668b08f5906c241caac7c63d03ed56362ce85f2ab17126412a849aab131364ac3c5ab06e556169a99432aa0b079c0f2825aa9f3013c029854ea9b705f43b0859307ae54149bfd4db27ed49ee44f935124f54d862c9850126c24dfa9d6c59f266a4eb439f815b29f1560e33c86d10e5d560636f920caaff166c0cc527b8b3649ec8fb557d8b6e135293dd27b033153e63b094f8aaf71ce494a536baa9655ac0eb81d902e6062c9b555798ea218fc2a755778ea21552abac681094155ce3c095718eee4d743d1556f8b02076a07dc08901f6050a07cd54b01f11cee1dc873b076903e607c81d8aadb4d143e040f581ea03ec014556b83ae552c2b8818b03b206fc2a780bb009a00a2a8fc04b2a3d55a61878fccaacf148492a46d98f7a1b643df55658d3e096aab1c59527ed503606d940caac3171c263555f8ae2160424f531da63a4ceaa9fc86d0ff53f5e0c9953e8a5b028c2964f259fae3c941aa83511ef9) (ReplayFast.packedGroup 6 0x52e435e976709be5d941e685c927e212a4a3a86f9204a29bc9e2816302b65d140df8fd1252e094481986f1205929be53784ff0a0a2d2a537ca6f09ee29c237cd475095212b40e484f3096e06fc731922702b6511408793c51bbe3b7c08986f889bf1d1c81c87c51aa21e2c2ee93f10b92137c25490252ed205e49728cd319ca13e4574576996a22d6427c8a76aecf596c1e784050e8e31440c98ff707321db41cf8d510f1617742e4843b2e3214942f8857101be4fec913820b065a0e2c0a68043247d4d6e0bc92e498a3314495a85370f1617746fb84b30b913146bb18c5127e21d1c1e19765256a14dc3c5965b07a20f3c2ee935b0b3617249e2815b0966585abb2c80d26a21fac973886111d21e5420886f30ee94d6eac687c5080a4d6ca5c876d0ed60e645998ff70cd247f47f8535b8bba14dc3c585c9256a13cc2ce86bd096e070c1e686f9062e1044430886308ee23549ad8b228df329bc53486690d521be2628d7632b1a1f142ce92b50a6e596c1e883cf0e8e3144a5c93f109bd31463c585dd0eb21db459b8179133e056ca4044df89e61e2c1e187470bba1af4bb281790b36172425284df096e070c0df83cd02b64f144cf880b101a4d442b088ff109a4b9c43084d506ca1e54208829318a15d9635e84f314ee2d4436f963d16b22cac07584572ca6220c26d57638a4a4ad2b2dc3c30e8e102c430889f28be596c2d792c0a8bf1574a2f57618d7a0c349ad575f874e3f6245ac8b504de3ef2baed3f7114a227cb988776aeb71014b1857598bc22f9223bc6690b2e227c23b85612701220e4418864aeaf160cb185755880a2f92b67c68b205a5b3c669866f18315d4e7fb9025205a0e4434657518eba0f54ba7c78125e95d3638194b8ae730f44b9c574b8b2653baba4c76101095d1e5f287d0ae8b0c5c1869743ac7a2ababa0d63d06815b3e33496cead831db41fa96c0ae7f165ca91573d879a0702b9dc3f104160cbc17f573982fa03ac0e95737913e2062b9ac7d10e1e5cce3b683f529714d262cb9348aa9b1d84aa657318eb258c2b1dc3f12c754d262a18891243a48d446f9348ae5f19ac3ba572d862e1042b95c4a30b915ca61cc8fe8ae4f16742a8528f88724a3ab92d2e70f295c8e3a28a9cae430c341e08410ae3f2184b29571d8d4a1e529c4c15b27115c6e1cc919cae33007c06881bea9171d74b28477d84a20e7a23bc89f10ee1df4a458476ae2f1db41ff87c2ae2b19a437f571380ee03ac22b9441255d590e105832f2c854a160c4876d25095c462cd80770cd206749558774ae1f0ca4294970d8d021cb2b85c16325c15c2613d9096ae0f563495a852f0f9d4e1e3e29386ae0b18c4341570387aa0f4464a5701860a1042b7fc7450f2d5bf620592c12697217c2dd934aadf71ef45f187c2adf30f0420456f787e20bfab26d247261a593237cc775278e1be2b7ac6090c361d42a94c59b11f223d4954889f033a54a43ba56f380965a8ab78c60125b95bbe0c49284addb45dc1ad9088add7181c30c8750add3197c10b47718c1e18643b89636aa57079ca9556e78c12184434156e58c1218440f381e50d060962b71c76124af163492b4d8f9ade34941aa8d8e962b2c5403c8a72adc3056ca9b4803900604b2b6fc04f24e55b7624a868aadb7013cb5353578b364d5cb6cc59b02f2066a942c45f25095b5e14790aeadab07940f482c4ada70d3c84456d1aa3e0712b3ec7c907c659f42f956cf8cd63012b66d61311ed5b2e108838aad93064c7fb56c78b1a2f7ab61d19f2d855b163c583b8ad870cac21356c18dbe52e2b5fc63325ba1a12b5ec04f02e95aee22f8091093d5ae60bc899ead6f180c3098750ad6b03ac26b56b380ba029ab42c7612d095ac62b585c8acc319a4b3055358f965634a9a56af8b1a548ab56c1ef21115aae22f84a0ad530f5ca9156a78c7a07f2b52c76127115a8e3209272aa471d74a9156a183de0d92b4fd2a927895a7631c874ead37064c8f6c7472339206640c91ecad334414874828f20b55a5e13782fcad2b176c22d9284ad2709bc17c56918e8e4d5c0ce5579aaf21542b47c8e90eed5a360858028ad171d84b45520f8a2e483ab45c5930eed533e3e393628f7f1efca6756898d62187292cc56f24b14fae28b93eaad0f1d1cb4056858eba3262b10c1d703b202ecb105683966e5a062c993f7114a227c9a89460acff229444f93f4acfb15bca3456798eda0fa40c2838f038e06b40d885a72cf159ee08182feacf301042138389027608e4b3bc06101554b163ae92c4aceb19043a856738f5e0bfa062c5dd0f1603141dc56718e8e5122b37c761271959b6a5f875106920edab35c73f240b16849025669a78a599e9a99562accb48a40d7566381ba0f340e1566187061dd2b2fc30d081d5976334866b1531596e1e1840b2582217c2dd92e72cb30f0c3a38796a5d7168c28a92eaacaf230c185852aacab0c4c186852aaca70f041858410aca30f5496085bb25e9593e0b5817300515936a1c85bb27cd592e2cd877aac931dcc1c18792ac8f07a40df80bd0051591633c867d2679590e36a83ff05fd59062f8856d09dd545ea8b81c0ac7f41ac3bc90e2ac7b0fe43c5963a98ef1d843ae8c76ac770f34a81552b8c2207a430b952aac7303540e15637887214e42c255058c1218443419504a92b15c4a4a511185a6)) (q (ReplayFast.packedGroup 6 0x5e4459f579dadc259a2bcdd2511f155e662c9940f2cd15e5e19e814caf2b173c9704383878e1aa41c157938a42111cab3808b286a00a2bc8d5292b555e3e30b86baaf1b1a9485e828d05324362bb9c6692ee55e2e1e38ceeae17173cb85578991f223d4954889f2db21dd403886630cd232842909774af0f0f3c1df8426af0b1a94354843f16895e0e39187d6acd31734b34577d80ba00a2b66d6cd0f295dee293814caecb1d149fa57518d7a5d9ab92d30f28715266a4c84c8ae271cfc3318774adf7149c26756c78c0e00a2b2bc76d07fe5beab2ac44f0aa9562e3c59752aa535c94451546d90ce1032a35c5230be1230e46196572caa2a829d3c3c50616103297fc3c506164e9a8fed3af0821365e0ad94fe99df1aa43ca41cf903a073a5c4d3232e2d2b964508b89240525be2c9882889bf056c228c5cf2d8d03ee337877481130f0c3a380fb09be101404487d12072401c0c9816f1bee3ccc22784510ea21ce47f383551f1a0f340fe48b5862210422d4c3cd11e503ee26f840501121f443a3953307861d1c26f840501121f44b2d9751200e3fe481c83cf07320e7cb7596f101f622d44b785a9088e4ed42cf844d0a3e1a04a1a958b037a5aec24e85810afe5df22d4c59b02f21d1c26f840501121f4481c8d5507865d446cb85a9204e2b94677882917b6228445288ad0b76491c9a88867039a4abc08c841099df14dc66e84f90b9212a46774ae58a6e2bcc56e84f50b9212a45724d978b3605e43a383c32ea213cc28891fd25fe173441495211b2e22842b08077248e23fca368ccea5ff33bcb898cdca3fb14dc3a38af30b9a2f6cb40877f0b92056c25b81be92df05e47fc975125fe25bc22393b50b3e1134a1a958b02b605ac947957f2eca29624b7c59b02f240e4ba891fd12de40bc4148bdb1142228c45288ad0b76491c973935110ce07343ca92af082204643798af6a5ff05e4ba884f325fe4ed4286815b2d7255fc2b0880b2eca491c47f8af728d633ca97fc1791aaa5d4429b8531095225bc5ed877f0b9125be6828cdd2e222bca45ac3c30e8e2dac4b78a7b0b2620a45ed820b1146229445687831f4a4b9c44f88670f2a1dd4b2986210c9622d459740fb8e8e137c20280890fa240e4b5b96f12dd63fe41cf83992cb60f0cba892ff02f2037c07d8527067a053412a8249047a1cc4a94971c81f70f3cbbd83cf01be0cb40a4810301f55dee28980fb8dc2037c105832d01f60be417f961f0182593c9fd52ff96d6164c414832d114622947e992e7113e1e543ba86a50cc61bcc97f8b6e8113022426f84052e32064cbbd97818b4a5704b83d7070be15dee9f884052e3251d4bbd874720721f3c29190252f0205e49728aed19ae13e4bbf8ce8af034fc453d8b5509f22d74bbfc6d72ecd5c6695a958d2e0f148c3e7409587e20e62044c40509be5c1c0c985252b6e507c95987cf0ade15c406f960b2e321d1c202965b1fee0f3c1cc839f067a053404a80892efb08f491f838aaef70f54a9157798e8a173c3ba88df243a503cb6357778ae61722bbac44709395dce3ba838387061e52bb8d3e50ee95dbe22393b5286a3212b97c8f5113e5cbabb5c72d008e133abb3c50f2c4a199abaec16f28f237dabadd31510515bbe28785f0aaeb09240fa52c7889e37ea8fdcff725be3fc2642c44d2dde593a42ac76102fa2152351c4ab04ee1a8a42ac36b10aa4cb49638c84a3eb4fd446e88e7248e4cb4642d1f5171316bc9fb48f381ca070a332c1930b53171ca5f844f0c72131a26fc4df0e8e596c1e783d1080a16a437187d726c63fe481c946907320e5c0c987670ea2113c31991fb205e19a4bae45a989be1d1c1e1965b07a21014aba85972ece1994bad856f0b0615fc3ac87670eee237446f88e711d223fc973932d10ce1e5420886a5060620a46489769171216a436a872d157e199cbb584f9190916a62d488f302b653fc645576ba6b240925c4c4f30a4e144455f8b8919095da62db85ab2cb120a62e693f68ccb55d4bb3859709be1d1c1e1879d080a0e647fc8ff703265d6c3ac87670f661ddc3a893591fea23a422786390c823fc44338fed1fe63dec337866508221a3c14981dd0d86216c414557589be1d1cb2d83d1080a5da4baa975d2c62169c2c1857f0eb21d9c9c2815b29fe5dbcbb58193191a3fdc1cb81a72ae95dae99a84472ed55dbe279851f19225db62e69520aebb5d7463e576989be1d1cb2d83d1080a5d9c1cc8ff91fee1f5cb7581932d6e5da428f859f088e58c42bf87672ed74d6424c57698e8e31f459989db2c621734b40856f268a056ca5b576789be5d52baec5930b9a5d72a90c5932a415cd69b197350fad5d4e36a971691b31bf446c84daae8b0944345571382f25c4ab65d72f0626489e9d388e89aa3058c1904c518f8a53da26fd65b07a20f3c1e187470bba1e2c6288193207240146a887c509be1694adb96cb079a17242f884f327e212dc25a81bf2066056c3549745154e30a418b858d0b9e15149138410ae8b3fdc1c892412ea55b2e2d2874720721f146a88ff7078640143c585dd079a17242f8843b095a12dc25984b5037e398c80d903302b6068c3ed8fbb03d20e9c97686f915823234616858d0b9e1514b29922790ce225237cc76d2d95137e3a38c51032635447fb83c3200a1e2cb2d83cf0bba10141cc839f0eda) (q (ReplayFast.packedGroup 6 0x59540fe57e5887610dc26647998f021e62bf1c53d0a760d32b0ac7a90ac25852bf0d4352c9d5f7e2ca94eea407202c9a89247114a480abeed21105c65e62a6ec7c729b9480eab185af27cd356e2ca817907ae1d949bf8d5b0b5e480abedc76524055f663548798afaf1654b34542b81d650aaa14c8ff248e03ac0e981d10ac650a2beac17903a55f4e2ca8828aeef176c25485112eee199a9c3c593270d5e8e1f897a326052b966ad81790b261d74b268ae48b0316041c456f78cd25bdabe8c59327895f3e1e8840eaf9b1734b2c57cb8b4255e2a6ac53929a95f262e6879889971ae426557c787aa102abe2c4fd19395f0ebe18ac70a0e328abe1c5030a022b3abe0c5cd25715efe1a394a889db12a427657bd82f255fa90dc5cd1052486c3cc52e38b264b8c64657bb8b96150abdcc4a92eee13c2bdbc317061630b2bdac5e12c61502618583110a552dce3ae85930b9a1d1c5b99408ae571a0424c54d989525362230c5370bb612a428884612e554ab62ed92ac936713f407585b791fe491c2dd85b713654fae25493eaa413176c254851108c2482435a86af26e95ece28f849ca64f140c03b9326af63130c25e84e8ad1b041cb4657afa2f24664bd6c29d21155e8e10982fe98775e8c61d57ab8ce65ea6220886d117130ee27e8c3aaf4b03acbd257a78b2620a4452889f2cdd4d3603b934caf4b30ecbd1c56309b55e86354830f0dfd5e7e3a28772af3312a428694b0af2f0fe436c578980ee04b2ac3c81b248e2204450958709ad5caead7972aa6eb18742519374839b073461d85af11fe22842f255899036491c44088a12b11531e2548511298d5e162888666acc7598c1645779868e0562868c74929924b0c07d4e2f9c5e428410e90d0a6df15dc0c1936ea82b15bca0a53d18cd64f4297ec3f125f95dc60ad8554903349ec40c57358b96058c3a49680a42b5b9c90a5725850e3eb2b8ed25124de05cc2aa57059f1a086c7d256f780e211f2b6cc20b2ded5b3e3ea9006ad430a7c7e656978a0217aa9c3c8dd270e239ab47c64308a5599e1cc8fea816302c49e285af2ccd598e176872cac93216c41954c587e25a5aa50d4c510c923260279250915f22bc46445138a265282ab3c85f082154760be83d103a5528e98a91eea793055446d5387a61a4cb4b9251fb85c65c5a8fac3991ff133be3778fee97bf0c4c33597708df31db4642418f831e1be25a1d64f133921562c983d129de47d41a9885493af07ac0f483b492b7013cb51425d86061042049c9d704ba02240498b4512b616343a285cf27f6056c5ef888f11ea598cbc5800a8127256c2c687450b9e09740448093270e2d249fd815b17be223c47a92b9077e505a4adc95b13af56dc049495b84ba02245a097630125236e3b683f529720e2c17383bc910b48d49e4487980ce085a428c63b0c724cba363c7d11ff11286442881f03991176b82863101f90c9e1938142887f18ec35d43658f021d74b24425d81260974044935b01be4acc2ce93f10a4a32d464f866903261d1c8fd96cf205a0954128814c84bb024c628852f256a05e404483650eba166c12e87eb0e8e5a3a1b2ccb927f6056c190425da81e066204fc76d07ea1b1ca5c4093af2602240498365013e148405085a713f627e4a618cb30b9e1634bbc8663093a128421e844b089215cc2bc845f08ba4c9443c875d095a32fc99e85c8813f02240498365298632cc2c687450b9e037c65093fb02b6114490e888f11be23d49fa80fb18e22fec04f9663282e002c1df879525721aa465f8cbb2e6a5e5a07ec60b0d75024ebc9809281ef240c44f87728127164c1b280890e8e037ca6193fb02b605b4b319417001658341df80f71ac61144a9884f3112a4874447877f0f02214446f88f527ea1e5435286a90996133c25684a90126169c05080fd10f2275cb2b8a0481fb028446d86632ef1024e2c993f509e6059c0b6815b08a61824321863525da024c0a6814500ce03f419e825d072231ca07ec0fd09ea03ec5fb40fdad422fd207bd417077e598cb06816d2986064c06f874713e610fc05085212ace05144ad87d7196a475427d8ca901ee03f4976495b80161d1c19e8bf924a207bca0490b3211232e438888f1ae660e5a21fd417077e598c00594c301be1d1c2e68593193e10fc1b988a3114a4b9c44f92b90f2a4fd407d8cb90d5231bc5fc9735196a203604f9796887f13cc64f850109ea32d4a518ca886cb02244ad83652f262d0a1b2d7930b3602244ad80df282e4fec3a39663077e056c005843f032632cc2e781f12a3a23c444a888f0eb21d8465f885111ea31c41fa94b906ca1e549b18293053e1f5c3888e92887f02244ad966300164fec0ad9417077e1d1c21f8cbb2f1233ba21fd4070112256cb31800b282e0efc3a393fb01be27ec4fc8527087e0cf41cf978517f510fe293815b01be05340a4807100ba5b64b27880d095a4b9cb8e843e92b7256cbc9c3cb282d4b569bb92d508a1256ebcc80890e8e256c5a294172cc60efc00586a90f2a5e4647c932d12dd256e9fd815b0e8e17342c994172cc60efc4ad8b4108a24b8490e877f0f02237c5a493f52cae2cc24adc00b282e0efc29380df0e8e501c4ad833d073e2c44bc2d25103de422484592830e3a133a4adc16b01be256c4ac85cd029a0524bc9805d167a593c25680f72f0a) (ReplayFast.packedGroup 6 0x3d9c23f4d2b8b4e56b42c2447f87363dcc6958d2d20ea0aee345863302ae1ce4342952d0b3e1d5200cc7ff073600647b98f9f05760d6c7cb40559a6e0dc4bf1401985b6195494f8f871fc235346a78edb00760dc403582412bc2612c23f8ddb05a20b7400c8055204240647db9031253a11c408d862f0172134c81980ef2a7e4a2a3ffc39b1e323c8478d83710ffe57628b2cf5b20f200ac1cd91651e323c6c95195d9a53e3cba284c6e70a114a8e3168d1b1a3a195403582d105ba3c747988287254620f43f28d1b1a3a612caec8f2a8fff0b6c7608d1b1a3a195403582412bc2370c16882dd00aa3c74798984b050e3cac08d84d30ffd45967ad802b07364594c2386550c661a1439183551f1914262698508b0971c94241868a80d715c41be806ab08f0d541ac8f8a9ebb3da47c642bb857618c438c80fd1eb945960158f5b07360d547b9405380a649ca84ac32903ed0e6e31b927303ee012c15981c680573d6c7c8839b212a0dc40158fbea12b195431b8217001a49ca015c637005649ca035d281042e01ac2c2439b9e3e3ddc7c88f5b07360dc41aa8fbe87373c7c32a8217073658bc344863306c23f4283ccf5b0ade160c83c837f308e06bc1cd50799eb63c6c7c88f670ca21a1431b86331ee641d61b08fa29ecf1c8c7d24f5d8e324a9a7adc251047e3e427a0cca109f232aa79ecfc304363e5a79ccf3922ca3d6c1ae834f1eb93ce679c8f3d212a0d6483a4f3d86a20d7c83c4f399e723cf41a98f409eb745947ad83571ecd45961b0835b06aa4592c24c1171c9d568600b800f014d5656aca95a105420a2c733437b86f6095420c8396abb31b9caec584786fe0902c22d6b300ba4c8408758438356125c05747ff817209a407787ff10756106419883d04d70814001826ab07f18d434453918b324e42c1ec5a7251e00a4047849aaa7b0faca9e583b82b65432968c16325a207c2c1cc4c1038d53862d794e0a2cf0ff4990507b82de54da7b4cf3306aa3f9a7afcf691ebe3d0c1a8907a9ebf0d6c1a78f5e9ed3425c7b4835522cd60de7168473234d60d63c587ccac470f7cb1156f1a4de49cc31b849eab771d1cbb6555dade23deaa34c3fb28d248342c1955c8107189423980832b761102b63c5930cd24d949618772a39b0794b639272a2a347348a886eb2291473637786ed239959962d081712cc960ce9ca84dab063188432584750de219cac17c625304622aac13c62f10da609aab8c4fd302539b6ab88e6cada715742b1847ca2c34584b699176b05b06d42bb857d0b9160ae2ef94d48fdb23fc98687eca4030f543c087a724024f9ac14c7c92b194b361c78be088274c840e084132599609634d86970771601e02281faaf13417c841822320793cee79d8359211155c6bc49571051e0a447565571af123a3c14d9570af130a7414f82931d1139b6bc48e6d1cd20a84ab84e6d852e39b2bc4d06b1ce20a5484956f19f8208a47f844658cbe119204ac3df0129588e19283c9084d553e2819788a8b30f84aa783cb2a6e545c0e181732c4149363b687c28fdb136c26c856128b11eae0809622894313f4ac488a1300e12820e8c1d303a2158c2b285b90b7613749ca87aa83c718ccb78868880a70044006834d0c1a085a015c0531f8e012c727804f1e3e0d641a88fc11fa23f0c32098251f4e02dc01581f704f20b047e68691249a496c135402b8096393c0278f1f1f820d447e183591fa21904c128fa7016e014c7e380451b9a00ac10c824b0462078c7e58f910fda21ac239862500b20204c13c163088560960298fc7008a373401582ab03ee086412582311f963e4423986250c9601641029823905a21b422041e380a63f1c21880451b9a013c78f802b03c605447e087d9046201647c85821805a1884c0fc4730881607603280690b0a06a41cc581b9ff23f042118fe8b0330444be18ca10a0a32ea7b0cf611eca0d7479d581787a64e8cacf5815862e4ea4a7857c787865f1a9aed35d2b3d60061ea9800a67b52f46744b89a67a2e22c00d30d248e6002ac4c8ff248e5e922f4c81b2b1222042ac84da894317a42f585ab0941604e2e685e8b0230f54c07c4fd28cb50a44509464ab2356441cc54dd87da5372a86c5892a195eee2c497baa92f1da4a4b5633826258cab17c5a72c5d09ce0f3827288d3166423452f98b2e4be2a30c59b28c1493601c924caa271634a8954ab8b2e52aa61cc5d51871529627c94a4887f10fc264580da9061f02a9dc447089a4ed42cf943502b605ac947953b032d602e3a692b8b013558c451921d03e15ff61ea86bf0f515f6e0be97daa8cb03ac27e97fd0bd616bc2d5855903a25194b5a44a18aba1282c03c5af0bd1128607584a109b15dde36f97f8987703ac27e97fd0bd20f3c45087c3248e23fc35e8c3a8da71b4cbbb58058b7623aaa36d46d11595fbe95d97eeb00713f4a14580183a2074c2dd855eafff140cad457fd89fa17a4a1488a0aff71c8438a84ceab0f039435c826f06520f3416551f19142561c47f91f0aff30fe4a5c57f7a582102ca70c5bb29c2217a3d4d247261a1e9c3d485bb2c09238e1ea885d10ca238c986932d261e157abfac78107864bcabf9c2cb24ea0b12becc3c72fb139b614c8e6cafe31d34bc557ef914217a2bf6c1552d795fae54e807718095fa631b91e8afcf0e841c4565588d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc036967280d301a492240bf8b4a57043e480cd1ece02fc0c1808d08c606d41c88d3324261384830806e817f019c3f884e71ece145404c80832b821f248d687c5019a02fca8292ed017602f436f82fd1a661eca05fc1bd0bba069c41396e5080e4bb43db87b1017613c42b980be8133169403387f109ce020cae087c5209e03347b394af0fea06bc0d8809904aa0e4425b88730f6a1e2c29e97e32c8e0ef2439c5dd0f6e1ec42e4857310e52a269fc810e90e7484c2618d7f1b0a1b946c147f58f1603342ee80670fe2139c04195c10f8a038c7b093f12dca0694a8247f19ece13046fb47b58bba12dca2147b38bba1ec4a9c4067837e4d1c033451b9a661722041c74722b9019e06695c10f921f142d28f670bba1474a828067264206040ea81bf0bce1ed43d881b502da059cb1b8d33303a50fa033cf670a3a57043e2806701064b7c90240838106139e0c98fd081070334ae087c9235a25fc06787470e9a323c1e883f91f89019e0668f670a3a143cadb82190b4a06440df816d02ce05bc04184e31d96064c7e88fcb1a66393c0338dcc819f1d1c3a68bca80cf00b4033968f1f8e11ccc178f9104620bcc17794152971019e2ee825b04c23ddc03381a306ae1194b168fbe8107064c8dd8e93229e383c0168083227e12fc22991550c8641bc14f80cf1511138e72781131b990336ae087c9019a0e5c7e0407d90e61fc403e40cdab821f242d287b3277605b4273925102ce079427196f1251e0354059827924ea49bc0fd8fcb1c9e37347e38fcd005a60843fa80cc89c757043e485a50f664eec0b684e724a223ccae087c90b4a1ecc9dd816d09ce49cc300818502de064c7b381bd0bce146c699943109c63f424d7c4730195146e3d98f670b4a146c0a189af28ad139e2d284e728af34cca1844e78b4a57043e487b3277605bc0c993f128ae06f42f38fd1030a3d9cadb84e38ae61db42ee91bb1c9e37340898ecb00d2139c271810f08ca03041ff82f8a8af57042d287b30f924eec0b781931fa23f0c1ae8f768f674fc43d954318bba57ea9e0c66d15b54dbe0c192068f674dbc0ad81bf1ece57042d28041027a58cc055818300c601842ee8d330f661612611c16f18454dbe78f9347834e3f02922cd33242547ce8f98f76a4430a3482440fd8c0203f28f9cfa7050a393a3d9c7b50f660bfa8ddd245236b1d2421551ad8e8e1d3465b515d8e9a28fa849c1e703d20bea830c20d00c24f02827c7470e9a33f27b0c17f26dd209e0b3816d034e029404696e5104d2bb63ae808495d7022453f4ae995d247cc8d486e523552ba68d691b50de246ea3bccae925621de486d4ae9a0c2424c140904e918f3d8446396ec95cf0d748394adf86a6458256bd07d06ae4572565c24724b91b2636494b0957b517c0ce4aaf856641da544c62d053e56f2539c6bf306651ba43dc1c303821f1e024962088570ce4576842b078e5d0a215caeb10f62b2c19c8aed0e8e1f1c0c9878b233a47048cf841f07922a748ad8aaf06125374574433990f62b2c1e5833915ce2bac2c987c710f62b2c0c98747085629ccb0c8a892a4646741eb838f157910ae2e6922086731f1c575887b15962b5c1ee81930e8e2b7c8e08ae9078e2abc19c842a95bf2bac3e395c114e6166c3c0874727961afc56f91658a1e17d256bcaeb0f8e5704ac8969a8f8f21ec56594312c322a249a38abd15d61f1c57387c915da0f5c9f8973f15ad1f1e8b28aeb0b264d1c55e887b159650c4b0c8a8928ae2a743358ae90f8e5aa4576545790f62b2c8cf9456a2cb2bac2c9887b159650c4b0c8a89268e2af43b0877b11ba237c98692e726ce1d1c57687c72c7a45945745431a8622bac9a38abd14e605ecb52543190f65b84565534790f62b2ca9b887b1596515c5ee8a89233e2a74a188a7302b64d1aa2bc87b15960f2c5759623155e1d1c1e3819322ed50c6575887b15960e3c0c987470796588c55783c722ed4f861c7937aa68f2bac2cd887b159659a49e28ae70fd64d3c3e588e915da4f84574533b8f9653da951c3eb084d4a763e495c091c7164ca18487b87864a7454488e315da21ec573929f8b9a0f54470840aa53b238c576887b15ce17349a08a73244316549fb88a5113e59c457548e391c62a2443d840507f65d5c0eb5165af162aba83cc3d12cb521ee43d88e3151111ee23d861c89db143c276487b95d64df455e876120f22ba49f88ad7270221ec575907915d24df455e87610bb24e0446e930d2b3e2bb49c183fb0f1615c42bb858303b21f0c95685c90be2039c35e8adf094a13cc26c507995d64df455e8e1115ae165c6288aed07a6548a83ac3f72c413d9e2d285f091c7022457548e190ba238c470930d1eb7156ca2b4f2187822c52047c183011e48826a7c75d25e934b68de9097050e4412695d49f0f852c561ea87a9268d207640e933a91331ad430e47ff81b2555223fc4311131101e2038fe887373fa4791835f1fed0aee15d97eb00f601d456b42bb962a2d32035c63508a5015634895d4805711c422040199eb641e4015839b22ca1ffc00c847f05ba015416d8655057634a47628f791f1201acc2583711f064a04120839709a61b9c2778dc706660cc408d8ae08577015432a836106b60aec1cf8397030a0dc469c8fe50c6634ac34442bb883e0ccc7928d410576401223fc7ff1f26) (ReplayFast.packedGroup 6 0xd741b08fad248b06f478e4e33808a38ca91bd2371eea0a6c7d6523785120a147be5215905622aa909c2431f5545568aa8fb70512400a8aac2a1051a3eb28a7d14f1c9a09ec724514f852209fc7ba513f84fe3eb283ace5504fa3932830c467015141068208299051a3e9a820cfb704fe3f32749ce4f1cbe0a04726446584221192707d6d32721326691794028aa7493c2a94c978b1e5c2a648c7cf0be532360bd927a990f15c4439481f87aa1ea240dc81f1212206c44080eb2919026e04d81dc98ff01d42b28c738ab60672616d445015201040df4bfd871e1db41c4451b87aa146a26dc45709f2136a209c16f0b42104a5f9c5df17ba1dc2407c7450eba203a59bc181021a0752560d3af03292a26aa2980c8623143c264412d862204b24f3c4f9285d27969f1943a910701140d6487381fe0752252c18103aa0b7c9904197832e12943eb8bf3158231cc6488873115a219cb298c2d079a13961e1900689b3173c2c592e0894b2a244f289e7094a0f34b9e81c3009241d2252ca890bbe2fcc560819718e630b4bdb83c5166e32643c5938307f615c42bb858303b252e42f885c901ce1af427284f3094a321c208888309b12cde5448bf31582065c63989e513ce2ff41e792b703ae2cdc0bb936b25ca32325fec781185a0f14bdb840d10ba218c98688050f4e1af4bb393f1190e31fc27c88112686039c0c0812d00ee2cda544c197151231ca5f9c19718e622345444b9fa566507c2b893830f9d2a265cf8089192d21ce2e6882923de22fc2ca8c8d18fe52f459b4807ab1a064c8ce442dab82019c3e74309900e21920cbc1972f262b020cbc3df11862e7c1848b3702f2065c64c842d192260a45448c8c885b10b44618b9f06122cdc0bc8595105222949a88c972c3a2ff2216cc97032e3264184887330521f24ac8842c832f0f2c3ce88c3173e0c2459b81791c1e324464b96850b364fc4a9b8c7f02b601dc9f7819717e6202c92388ff294a321c195850f084e4ad48cf4e0f91862e7c1848b371b0b1654bce4bfd86562fca544d2e5166d2366ab587c70385230e4f389e510f70f2c1f0887a861341ec6468405192e16344618c9106125a14a9b815b29f9230e64696e12ab121f606f949b037d21ce64885cd0e8e54dc0ad968302b605bc971484d83d6079c1c0484b8c4a607a413c78b07f60ee2135c64d0d2609aa3dac7b52082089471747b583da08ac71746fb888e131a336c403021a1f0c2e3956f09e116d62e787450b69146e3c083c5274650e2259c9ad05d2552a22ad3df27ed0d8e3a4925683471d1ca30408d82b65c9a033c5dd0f16535403395c10f9256dc3e2974106120f0c22a83031ece169428e87b50a36056c0b683f912fe212c3fa86fb095612cc25a84ad25da068c04681b5048619149a294b905ae0ef41a18363109a559a22ad5b70b4a19b418480672b821f243e28f670a3a143c28d8455077e070c07284b7068225fc37dc5dd0f16209c2e4445582da1cfc902915d209e0c0c27985dd0f1616a4ba0884b07f225fc3fa88270b92129425584b3096a12b497681a3011a06d412184110c8a2174431934511fe2354a5c85850d7a115426a86fb0d52314a425c84b0d151ed661181928cdb1694ae08f670f8a1f2403395b70cda147428787b490975b9c1288253036a60b425694948f6b17749fc878b2e8225fc3db81930a36033c3da882787f21e2c2ba97e329720b5c1de47b58f160fe43fa815b0bba53542d493f909e6172425284b7095612cc25a84ad03860efc0d187b504a2090c32293452972161435e82d708aa0ef41a183631096213447f88df09aa1dd45d8866917811fd60f581e907791ed68cb81b5011a4bb44c886a912ed068e0b681a303424854a4a451b8f6a146a3f8c7611b2d1ede0b794808cdb0224184451b8a365cf41a0451b835e093c0d84309ab6e4fc418444df8d16094412981ac86131694ae087c90a36019c3e28f6709be33046528c23032632dc2e7858b0cda056c2a2888f11ea0c22336cca51982146c3da81af0362093c3458bff0cda40b23dac5770f6a06fa28dc73f240a46b226fd5c10f8a1f247b3850f00ce13cc3a3851b09be2b3c6568ca308ae1edc63985b127f22eaa26fc4f309be1ede4bf97408a2b48dc9d544df8e8e145455c8c6b18da19a43db83f90fe21d6426f87728fe30c0c22b866911b21af4a5c47b781ce03ac3a98b988a3716342cb8c23193d14569fa84df91be4b9c184d78b0f6d019e9f895b70612019c7b384f32b821f243e285a50a1e4fe428a87470a362b3c6568ca31756115c2cb85b118e606143f8887d10fe487444f80fb17fa0e445f081b109be32d23f8cacf08ae165c2d88c7301d6136c35e97328b63174c3b0817d27ea237447f88970b625ad228dc51b0a291ede2d4800a8f67056cbca451b8e8e16a4005830f158e5984bc5451595a23304187963d00150c269fc80672b6e145418b83092c7a2bac55a4515861257043e293f92c7a139e632808917250c269fc806706160c34ae087c52b6e03320c1c30b1275033657a80bf81122a3204cc8c3001601a45fe830f152d01a61838309159d019e0338f67017e01a406684b70131033605d8135151102660348067013217743f884e72b82146c04187b10f5e0bf484980bd25d901a603385a50bba57047b38183096e01a469992130b92)) (q (ReplayFast.packedGroup 6 0x1c347c484d301de200442d86c50c9a06f400c448d8e26094420f81bd09be12349dd4713883e1df21d4c8711f8e2334727414f9e3a0a34140807f04f2435c0a783a90e261f644388e4f24fa3f2a438c243159607d472e47d9806618ac3488f771c923e1420f82510e663e0c015886b24b60dec1a081331d8a1d0605c826c8e671c9409f83408e271c4c9f1407d80ae00cc31584710056046c03e4713829e3fc478e828d0d4a09e42ff8acb1d2517fe13c927c8753053c86b8f1d051a0a0413c83a90bfe37346d895fd1bb117fe13c95e9155e3f2a1d4c07f1b8e01fc0a78f8504f23c7486b82811eee0a34724825302760ea439983408753053c03f8f851e3a0a047bb837b8e463e320f0c7131a4e34a47bb8e491b8e3e1420f824f008204ec970984306824adc0f080af015601841bd936e83c3107c94783a8829f435c78e828d050201fc13c814f08ce11cc23785ff03c21c4e38981f524a201146d84713848609246e641e19a4e34a47bb8e491b8e3e0c20f81e1049e01041a080ab2c661c4c0308301096e0e942e446418b424cba2ffd3e3029e11cc86b8f1d05023f045578dd083c304ec09f8dd6829f435c78e828d050201fc922814f1eee07d4727414fa48a435c0a781f51e3a435c922814f0c5610c4146869103c21a9413c864124a22abc731804f1b62390c93d886b10e220ac45e88ab1c960b7473086e50c9219c43a085fe829f435c78e828d00fe39240a78f7324a60b6c76282dd1f1218ac22086490dca1a44435889b0d8647fc7c6879d09a6108c3e787271f051cce2118f8c829f01fc0a792131b8d053e945864b00fe3c741468e49248a198c86b92b71d8a18ac34881bd1e32016c05c81ff0862078423f84410e6621ac41587d9249208240a781512b460d9c1a652b7808204ec05d963305c65e6495b528b80fe3c741468e4921ae494e01e943ea48b435c78e828d00fe4a2c019803d288a494c14082452489494e14092531b994a2e78e828100fe4a2c325943b2516192c9a3807f2516192c32493dea5173c74140807f251650ec945934700fe4b8c9458ec5282b0b6c7b952e384324b8c3158f1d050201fc92497a928295116724943f837a3c62a0ac2190c5619cc372941528773ddc7c882311f8150569a393df9ee60b747c45347848608bc7ca52e38c56608a945d2131e3a0a0403f924524a6091412793e2a4a73ddc1248fc0a48b371c6e682431ba1435e78e8281051601fc35293ab1f86435c1228247045e374c8008f97242711cc019982ea1af1a9403f928b27553ec60258fa984f249427c7c72706813c7603f86a504f23dd47d58f1d22aa3eb4025829724a63e9a78ecfab24263ec47d4807f1eea1a9413c86411e3a09241218dcb2082435c9228e929e3b3eec315846724a207dc008804f008a181431b8f1d1b963ed493d886b10563e3a945c2792b26455293dc03d2515484e03f8f7520ef09e434f4fa980fe3dd493d921324f601fc7ba82791f522b2c7da4fa980fe3dd413c88c920ee372c03f8f7504f2493c7d88f1d2b263934c10886b10564944008883503ee3eec3028fab1f1f0d647d4834d06ce0dc47c7820780b2192c1128206a4f701fc7ba86a504f24104749804b24a21a948208e931f4e0a5c7d681bd04f201fc7ba86a520823a4c02590771b963c7486b8fb12caa5a3a86bc27900fe3dd435290411d26012c7d3846b1f7618a486b8871117a49ec7d5527d8c6e498a93dc2190462092c7c78fb50c9611cc3798672a1af00bc13c807f1eea1a948208e93009611ac7dd8629251611cc93e8fb4a0ef01fc7ba8fb904923eaa7dcc2791d9301149284d3184f241da03fc6a50fde4b8c149862d050e0a7c6988fa71c9a01fc6e5804102764f7c20f824f25c23b2405580af00c6069c0d5858521ae0d541cb83751f510dee386837a9d9301047d3813b049e4b8413c87ef083e0d043718d3125c6119c7dc81bd2fba49ec95b8f8f1d9208dc7da984307514b8602f81a5014d4ade16f9844a4f7093c02081e700c236740d281ab2dd20dc41bf94a92c6e00a27dcc4671f4e093c09d82790fde107c1a086e31a624b8c00b80bb2b423b240d281a70356435c1d492b7046e3e3cb748371268d0ea63868487003216140ff837b86f60c0211bc21f0c96016cae34081808e094c2479205015d01fe9ef8293050e3e9c35287ef083e07b41d492e1053e393413c808104a208dc1a0807f027e11c47d9407f806218b41a08111026604fc03f8ec91f6608740158f8f10de0b7444485091f7108de3918fbc81030a1c14f808124f501fe0888133027e3b247d9805700fe00aa040c6a505260a1c7d387ef083e0ea414f8e4d01021b8c7de81930fae06f4b0b40818d4a4adc1d48287053e39341498fa70c5a07b49708473045600c43f781bd21ae505411b8f8f0c9601640408672a82b107c1cf94039bee064a1d4c287053e393435287ef248a0a1c14f8e4d1a621a9497187ef06aa3ea41d49292a5c34b847c053e39ef64f7e1438faa8c8309e441a864124c64f7c82082431fe60a347d553df9d26090c7295155a2aa3954726828b1cbd4eae7ba8f8705163df29a3c3551f514b8e69782871a994b8680c82871f61435e86b8f1ca56f3ed414390288fdf1fbc14e97248fdf3edc1419002810322e445e98270fde0202947c24f034e0e7a93dce4d1f76) (q (ReplayFast.packedGroup 6 0x10ec869412d825a26ae30a86072c1641a42d486ba90231f5c80a41cd860a103a0c0cfd506aa3dea096c1cd025a3d641e581810bd3009ca8b41cd825a06044b58a0313e21dfc7ac8a29147d04b60e68997025a039c408412d839a265c0c0895f12d6293c4a184fd0bd20fdc2e685e5114222b4986886710124e94531949114ae04b4501833307ee0f2c1f392a303ae27a42b88aa92396467c4d5412dab3e27a46df89ab00ea04b26dfc20b065e5a4cb2989cc8bd31af42e685e5114260ac3c587ed14c507360c0895f004600740e4810f128625ac52781cd0d7a03ac27e8dbf1406519477083d10fae1f44ac589e8839b05e407584fd0bd207326dfc9430942250c4b5877114c603ac35f8a5707be0ccc17e826f139a36fcb6c8d5b13d136fe4b58943002a00744d580a700ea0c1c6df47718bba1e2ca6a41819286257c21b80270302265c0758771149e13f46fb8a3f29922284923958930061af41e7915d13d20f5ca8e8a6314065fe41e5962d23d5457635e973314c61afc1ea8a571882280a3b8c95f128606044cb80eb003a008c08786190c0e3d643a7915d1dbd06060c0933f149d06060c093f914c50606b0c8a030302177c3ce916713d21dc41e985872ab526a63a28a30934b2694334866f1351269650a866b13494f8e3a28a36a20703ac76f491789fa582c48b50e58e8a5db282bd10321ca0a3c82b50dfa1fa437c1479050a7bf13f427d893aa77f1d145214529a46614a29d5c59f265d2fce3a28f3a8a5310dc00a8439003a168c5f9852927554ece393871d130d4eae053849aa68f167c8e54f65ac2e11b46fd4f598b3a472a79dc79725ce4fa25f9c4370872168c294972a91870f9c4614ae79eca3d641ab8f3a9457580caca4a23a2c22b9c56b4a218e9a4bba189c3130811261e21b843b098d257e4af8987145527c62ec94d492bf4d1c4f88bf312be1e045118a211453163c1e1970a944710dc51196eb1bf5288e4c38a2b268e27c45f9895f1446165441488a325ce1e042e696591451261e4c393a58f1660aa4c3ca29268e27c4044898697e74d1c4f893a5145628a45f98987272f0f54b2d4bf3a74a4e5c51185a503022fca9d2d39700ce288a9cbca29268e27c4044898726420f3c9cb88e314554e5e9a389f101120fec4c3531db00a4c729b7c78111d54d1e9b79347144628a42c984371bee472ca9b895f0ae2056cb34935f130d4dbe1e59309145228849a3939314454d1e51484370c32181cb3e95371456056c3a8875d1bf653fc5104f659eb23d941aa9088a5c70934c0347ef8fde4eaa945c5c50b82161293ecaf717ae03ac679527b9cd639fc1438ea2a4a70f2c1da5249856620d235bc6b72d11491642d883c891b1a3c2465219a4da4cc2311c62308e649ea90bc2492d4547fe2c586692f3d435e08a8db09d0f3a1c735827b1cfd430e3a6950ca17320a42ad931e9faf56e40054f1da75e4e42730c31707a622f49d24e5d88ae13dc35f957d2899396603b86690a0a4e0447288e7246a4aa47074e438806550a621c52f2569310619993e0984b1d243b09512973f0e3ca5a4b238b4a1f2c2f9481982f22062080c10103a923361e992bb2749203e27f880e917b4c3447f86bf09fe5852401d3f11005203e1ea81d09007312440195c100ce312c407800b0f96311c6118c432dc24ca2407c8030b4a203ca358c46901f101440186e30859074635f881b01d60742401d3f1117a311c62893f1189622f46238b231006002c624859b0a4651ac95a85711886203c04483cf03ae2e2a45ed3f1117a2e2c401800b0112312245ed3f1100622f40058aab062e23345ee93830f160fec2c181d90f860b8c1cc8fc0919b200c00593f1117a2aac625831717ba204461280e7021a0f4c620840f09fe1afc3f6885c917b4fc44018c4901262e2c3718b9e90e316343a2954c9097022457e4803a7e22c8c624859b2676311c40187c918961e04a9b815b2652310c95a850f18821d1c35f93ca90073124ac68fd71885200607584f908ae05e4a20939088d753e423541b7836e0ef2380c5cf0e011f667ea93971fd11cce019884a8e27430c11490b88e03162c2a246439ee608a47ce44df844e3dca232c53d0a6e545a1d4c04302e90dfe1a78fbe86fb16540bd93be83c30fac9b5419f86fa0dfc232414f906a5c72099d3b3033d02e603b8803272101fe31887010d75006603f801927c501fe00c814f20ee3fb200cc14f1e3a0a34140828b00fe1a9413c801927563ff47e18243249d006600c80b91cb2485c92740b9a4c607d43219218803300647bb8e491f0202e42608f82817304cc0268d291a4e02e46e3824f25c207847b980611b3a02ac0d5848106f716141bf96e883c3093c20f92b71d8a0d04378805b0c960784104883310b653d41d48f8883c3093c20f8367072d02e6378862108ea02e476281e105b63dcc1bd82e31f110dee3248673242a22da0f0c225282902e603880e70172015c08d81e082671884088813b026604fc6e38ec51f0602e402b86f103c307847c484d323fe0dec07741e19b8e3b1423a81e105ba3dca1d4c7111f19078632582250ce65714924401983c20ea47248f8500323e02246c6e70c9a134c07786c506f7216c40040199eee107c128869100320dec1a040199eee107c12887331f0601c408881331d8a02e402b848d0dc6) (ReplayFast.packedGroup 6 0x3dfc1b48f78a3d349ec146829f20994586892905f06ae445a4d8c18d07fa26c28aed1fd0339453e2108fd288f3166443b935108f100e601c8440a293452408e81251b7945266e6811b1d9544c67e48dd7023e396a3dec7c30e221ef2891cadd199e03ac5dd5121850a0a246b051038032397c7db82851f0d0b0631e82c123d11e263c38789264655b2872c38d2839434e0ad899ea17b1a3c36150938b3a55e2841c20b071541a63a3874d191d4116b02931ea06f0fdc4d8462d8e5a1f4a24ac4950d19096612c862d0a553c5e34a85ee907b1a4cae986ed0c9220f442d86c29d5b15dc2b481b49d0f092c0fd4e718c4e087c32586729ccf119c05743a9834e0ea2717c53b0a6e48ea6dfc74d27a514e602085390a7a02ecbbe4d938ad25ac2695c21d17f900ae08d802a891b045c2464bfd8c9a5744b2486c495bf09f47564ad795ae2b7c73e828b1d112b7e150828d21b52b5e74790e3051244c254ed78d217a09fc87a4a89af1a448a539ca7305220a6413f905494e729cc738827b1d0529ce14082931ccd288e29b85c89113222456b916091132b7c511450987621722246c05b091900ae015847110de2224284448d816a1232529c7692521290e7438a4320be09fc8264a4385220a1486c4a31a29e47ca50fd45f255d12462e685930922513a506d30d289d281e239844291c30f5447049fb8f165e5a4d0c5cf134124b601f892c8a531664294462b830a2ff2034c30500d100ae315802a888b18bc222405585020152364c2af24d501fe34a807e895f12bc36449f584aa610a4f8c73526b1063e1ff818e93d7011490b49e3856a57f24efc2c32b3526d682280229357424cbd149a78b2e4d324d2c1532791236e3c588da8b671d742d949a18b1a4c924cdc5db2f71264e2cd938c81631654058498f8b225a5a4c1c595278925c63b792fc888b00fc22249618f464e5426d495f871e109a4a7c213071125263c694968aa720d42a9492d8c5e554c0ee491183de37a4841822520791c4e54e8a672a222a52336c29305323922316c66d0c5a5e22336c713207918b610d821f224117a62ef85c90aee075a19cc62d2b7d0c96302940a825b4e0c2c19338804f100c36f810d151219b43d68d2a80470c9401381c9025a257c011801d0bd20ce4bc9810f122224d407586190c0e1d444a74911af2618643038751129224b4488494f8e8e3b7a4a4c96f114a4d44a9b815b2fa124b63a3910286731864096860720f61d3c2f480270392257c011801d0ee25e4c2d4810f2a6e1d1c0ad9103126a247c4a48339078e1e04a9845e9879604b400a86150c32183c30389f11eb21e2c3a781c30bd23d9c59187470dc2401481b85a9098607f44da9033053a3e2a2f4cf59079617a2294c4f929110c9601381c9025a257c30c80230c0e0074496832513f627c47ac878b0e9e27d43a28093021e24a40758f170f9e148c7b38f0f0a5213e44f7492d864a04b401385e10392257c011801d0126043c49480eb1dc2245e3b887d08ba702240054325804e02240964027864a009c09689170ba60f9c9af89e30ae21d848e58a311b2e54dc2e9c917064a009c096892d12c6166c4af89fb129e278c3b085d312c228c404288dd261a567c3b88a5292c310dc2aa982b0e7e1e2c9fa935d14a5174e4b189e302f61d842cd85d3086e1864303815b0ea253fc51893ab07321d1c508938d1b264ef24a7cbdd004d245e0138bdd004e24b4096895f129e15c44c185f313e2472c2f8877f0f1613cc3e795512a6e039c0ad898f1326245c4b8932912c1264e4f5932913bd245e2cd876129fe290c35f8a732796115c9f88916931f5a149f18a370b9e495a4c5c7452ae5260e4a7857128d5253e9a18026925b4d04013487f90fe240c72e4325804e24b4b0c83248d131d840bd8896864b4d7c2b891cb07c207644468bdd1306007400a80a90bc204b44af860f0c0e262c195833305b60c94344894f134a14c49ef81f91c5d253e4d389a12996253a4c5d59126f1260e4c187470259260e9a383e7025a257c4c189df0ec21734a9084fd135610aa4c1c12d0b265b84a13492d804e04b44af93a5130624b4503875d0b9a164c8e5859f13de5344ad5492d93064e94096895f086e37dc8e5982b0b3e1dfc1fb954313161d744c7892d09ea56ea4c7c59309fa17ac45192e72f99262e2c98971143e252441484f5264e01dc452856510ee4d444f2976c9307260c096875d12be262c1fb9543085613f4add498b8a9a04b24c1c12d274a281c52193bf30561dfc096895f1356252427e8d6317b6056c1e2973d13a92536452889f15d9245e3a28a0c804f257c0968983132625340138015003a008c4cd897d131e164c21b8df7122e262ca6488a5113e5d924cdc94d1326260c4c7812d12be36fc4cd875d086e37dc48b90e5131525364c1895f025a25344c94dbfab16264a4a6c98f129a17342c9891706e6229444f8dbf087614e48e5856b0b921e2cb38899a9b7f50dc4c5499392be260c4c7899309f604b42c9877113361734248946e93073d646df8983025a262c3a285cf13e21e2c4cd875d010a237c97393109b7f04b47ac898b2a6e59f42c6815b13361d74a7e4aa981ca1aea0e8c4ff03a128862e783c31441206e27f881a94c700647e64a3f81ce5cea501c32929891c1638287031d7204548a449e9886e)))) (q (q (ReplayFast.packedGroup 6 0x39ba839d07326711f063eb87c0a0e70feca4f506b9f223f2c1128dcca0bf0b1c79f82caa0ab4ba441450498dbe008c991481d87a22072809d3db25a54046b608b588997148c265430982f25942093c07508220c24093500f8d721cb2806d3830ae24aca2fbc8130ade17da804c50510fe21dc2cd807726553ae627b8bbc9d2b1584a3e4e419d2a390408e8eb89f8b1bcc80f4fb78b8e0eda7ccd173052641f24b0c6bf12c106e60dc94f09ea70bb40a346c1823e3f02314c6c10c51226635788989ea30d7ca2444f189e2008a7a5c4a90dbe520cbfc4f49af4e316a3f6c51f2e191f8e27d87ec8ec7043417e474b87a6165420592f30b5a52820ddc31705be3f4a0dcc31728d900be0bc83d50f025f1c3a1874b10ba217c43092f52582491c40f92e726a2156c3b181b903765f543cc819d278a1a3c02b802f0fc53d1e2ca931710513d1695e930a910b165c33780fb00f622144724445a8b20f2c1f089d68137026c2224f3f809607ea79ac1eb03ca3ce2793ce2d212e08ac8dc4ed3851a38626bbcf45217d35ce70d8225218d35ae7a8912506b2445a22ac59508a935a68f490f524f60a1484245db8046176ca6a4d5fa1be357c1418d729abf35dc8474d5d86c2446a68fcd1f1aba0d646b44d219abe34841ac8d6a9d63579417b439387265272745d03906c23cca741c28321b93a0602c864b2a910c7e18f95ca9aef437c13e90669ae743f413d912c9ae335c46b98283051e3e9a6b9cf7704fa3dd26b8cf7d1f5a09ec7e14d15ad323454b8491369a2b4d5413e907089d310e421d84e900451de63bc8d151ae209f414b90549ae341ac14590489a2b1de4958829d2c7d344612595ee9a1b343483e90ef04f64472686cd0d21b20a3c8264d0d850609f482f4adfa70e5122365c6d700461b2a56bcad71aee34441448d7095af2b5c6b982951a192b5e13f827d1a291cf656b873d1d0209fc56f4e818e7a440414a8e828e7b0a5c14c82811d011b363668f368697186c3b4802906961cf2412d7051fa50ce641283389d0b445c839829322bd39f600c8ff29cdf26b40ec43398672417a539c0191cd229cc7e64e6980323eda539c27b1f0d19b6539866d1f0e0a4472f4a739eee5a84727484194e6210272bc27f1ea1350e022823324a12a767a490f706b243aa544d6a7125b2a74544484588d64cba421c27b05223a1233fc67f20e121068718841053e4882420ce69050e39f2412d601209a0a0484246cd86320a0479f467fa1d20a1474a403b80763a2a2fcce7520e209fc82d453185324212244c23524b90f261438f52867357fc86c43199e963d1c1498f3483db09fc1408e472a3e3dc201dceb1052639ba01cd029203211bc810400387c64e547e28039000600ec8078297274500ee01c800307c64e547e294cd00763dfc3648faf04fe547c72b403b9a861e2c2ee8291252e395a01cc3e30dba533410c8039201a1a1431b83c880730f8c10c86dd272a3f14a6693791f3208b47f58dd500c2085c9b1973306e21084366400387c64e547e286dd299a10143ce81ed20120ce480680031f5e09bc13b8319201e1b247bf803b1042208c415884300720c6c376901086331bcc18d884510821f8444d80392022192485e403985ce0bb47cc95cb1da5000e31284050006210443583190636044437686f70de64054808900b201e1f2436f85310986119c01c8e5686730f8c0f69009272a3f1436e94cd09123ebc00188212a163dfc31b83390d0912261f181ed20124e547e286dd299a101413782770a5640543e483391efe00ec411884306320c6c08884890cfe18c480786f50dd2402c80886df0a611226341846712590ce61258fea83db0f8c9ca8fc50dba533420281ed0c6a1a0c24784891baa402c0928319108a210441280031f5e09bc13b803b067107b61f193951f8a101480681ed1f5e000c420831b0dee1bcc80584bf201d07b61f1826f03da0ce634f8f7e83db0f8c13790150f9214ac13b900d272a3f1436e94cd080a07b401d882310860c6c2fc86ed04b60b9c808403b83ba402419c900d0c4e478c01d8f272506404c1ae83572ebe3fea2fcc3190636044437686f72022402c36f85f88673077480486350d061aec807848f067237522fcc48b0a61000e415925b04ca543c8f380031da617e4349820520220bcc7cc43c987c63dfc9ca8fc50dba533420293a51f5e09ec9d5900d045214ac1e482c5058e4ef4a8584c520114ef6411884306361bdc261900aa75709ec3458685254e18d4233861f201e4024133803f107221bc22053a587c64e547e286dd299a09bc9d2900d0d0a4a9c319900f202640543c88feb08423fea9d2c3e3045214ac14793a387963fea9cac3e3272a10947f5539587c640529bcc21b04463dfc80686370d091b7636e876b2ff118ae1f4862aa6bb3e547f8821f1ef54d3603b8b788f0f1e1c39a87c2a68f5634ae081748fb33fa47ea87d906a20d4c791895b1fed4a6e1da929b07714cfe7f48f7b06b63c8a993cfe929663fda992c74d207120be3e785f48c5318a441752fda29244c219fc33f2ef54a8e2d693ca8ee7229444f88a3243a1644bdd84730ee54a463c583bca1c729cc83590e3050a3a3a935c5cf0f021d743a293f3010948ee206885d10ca42e6986932d2171485e9d19376a0831b9c3778fcc9d27410474951f39ee6) (ReplayFast.packedGroup 6 0x327c6538e3f19493ade75b95f717ea11d423991c29d6f01e4744cc9f194e49ac6524673866a19ca71fc5cf0b1a1b32339ce3f06521f2c39387230e3a1f14744867300163b9475b87b5a39242843da828705a2441a772cee51e2608741438eeb05a23bba75bc11b09a64122744c7cb0f8a1c8c3938e3f1d1219cebc08e110ce53a261158ec504563e0c08d84d308ea2b249758ac69c7f0cd419487270e461c443e287cb077e3adc92488c9249e5c9c24e8edd03ea3a2471f81211e193b7654b8ad115a610ac563875d0f02162c2e793949d6f0ca43888edd0f961f14388871d0e461c9c0058eb70236408a75bca9715a22b4c6f9944f0eba0b44481889f1d6e475c854910d850e443275bc66f010a2b1cbba842a9d13046c0898eb69c472a649cd8a9a9c4338847114a078066281a36cc6df004607a436c4e23a352388c23991a2802f005ca714dc19b8238147448121225950966e98f971ffa484c8005339802600940ba51219a5e44846894c099542572428197dd18114b8691b8e54a48b035c97681c09e7b3cf47be5207a48a1b12824d42d15913abe14f8eae9de303ac77844418882412470249f593ea374a71ece3d267122c634788b09e2f188478b869128a146ce03b8dd2a0935094896462f8c5e3f0a4face5502263b423dcc05f240d1a764fa92e12a59195e34e86570f721b8221cc6190876412421c51a582760104b3b50cda1de45cc143907ca16f4304709821d20f9388685b91a508ea388285bc46f08e23892848d0912365389e6f58e27050e3802847d08f235540fe81f90cca123424414390fea11f43f4143908ea07f40fc14390b6935f11cc11b46d985d61b6205ac0b5022626ba99cd3391d11509608d8ef09b833704a12543ba8460752a1bd42303b53706092811f1d5511062208e23023a3702317c62f1da150be333856d2b3149c60608f03821e3c0c93849ff996a54445a247bb8aea17143dd4183830627faa13ca9b14e201ec56a54259b6e4a360918dd69c7b38f46db81151b8138f608c811f1c79478e3478bfc9e07019408748b7824a3ffa135d25b04d519ce9d58b108c5f04646e9437b80c2010409e837a89e33df41499002887310e42784441824a0464781420583d2128a01bc285006d00fe317803f043a016423898232b9d00de01b928c8003192c33988b7117220ac436820500021102738c46f046d01fe13c807e9047577ca1246278d2253a4c20431f8dee0c7a249c2290c4e192c73888b7117220ac41182050002478a1bdd2e101561214249837aa84b010409e95e2913b192c339889d308138ce31e82b71c65032e09080caa83b09e4b5349af8c4226baa08c58f282114b6051852d0d025592a0ac02f25724e64be34cbfae0632fc1eb8c70a8170104b59434184f20d029f9d83723714fa60bc948aa7cb29b459e807916214d369a68b0100f22bea9a6c07526994f7e5688ca5100232ba950ca85151e19a45464e639bf612fc95a4bf38c0a4a82366c75d0f022fca1e4cfbb1fa209fc73143198d9a0c6413d83c8a7b72d043a28b46a7a7006480153d185223df29e4ce9920fa0a148774629a00618a47be53bf9d3241f414f9172a77b2144880538b8f02325a97bc2991ca514c61488530a5af4b5c9c5446b8b421a7c2358640929f1dbc4a74e518cc643920b8ce491cc6440c1ab83a71ca105a60b881689d634bdcbf842fd84e23ac417e52e98b424ba42a853b187ae5f6a9d5d3ab152e01ec56353ab80ee01d45fa53a59cb21594b8853a3a58e516a4b0c425200d1456646890281f7145407d447d8cd2165c282875d12c221fc22b86fd10ee046423e53958e8a19bc79d538d8836107488e538783125a52395c72b032d4ce670281131de122c632682052c921b0a42bc27904f609fc7be94731ca90f6e3c2878307b61d7c3ba879510ae1884458400f801e4ce29bcc50508ed1f8e35f87e2a6e33e5410e8f7a8ab3217442f886111fe4b9c44f976909ba15642b0938c8dfb19a437e522d8b1a1d1486e4313a7a248b4189535589ee5c529a4d3e527e94ce62569498a6571d143348505269210f426386a52d99489e3b08e5da44e1dda37ec6bf0dfa233c47f930d1cb91116b0c8444a6473d640f046a38f1e1a8a8a7c41f229d00ae019802a940f189450345539192154a78bc2253061145e3818f1682e316840b844af8a2e12ba016c02d3045269e28289a68e0b1c1c38248718b9e21c27b0c57d1ec126963c589a48d13166c34442378c4e08da3dac0710f6912ce0f484b286c7058c1b150d781122992271d4f309c6046486b5317880a5ca2974c7392f954b3e27c8dd697fb134c5fe46fb8d3e3d920b4c51f02d21bea95ed58b15f105a625693b5088e147c0b4983c8f1310e421d84f08db31e2436c4481890202aa0dbc4a3036e1872958c0751ba149ee0bc92c0a4435fd40cb417182e253027a2c3d31e8947a6282937088f7128c23d51258f024bd420585650ab64ec288dc1e703d20bda880d26d0d7543de1f89082a1d70c2c59640f5804603d2874c6d70ccd438e1e983d517410e161d183a7070918a614f8e54894f13e4a1784db094e18a23fcc64f05f503c63fc80f08ccf143c33350df87ee540a86ed5250a8943663e292cea18f0c3418b8ab49153143c45450bf8eda1e2c1fa87bca17b1db420094249cdf100c013954b0046)) (q (ReplayFast.packedGroup 6 0x4e442798bb72b12332a05cc40515ee2dbc5eb882f24fa3384185817909e602e2744c4a90a1e5bbcbb3882f0f5e364a6eac6bd0ab2594a58ac3d51ba9270e2d597d8937f10146f444ed89da0c2c4e18b2b137e3752276cb15081a1af442e9247261a4c7c2b281d301ce13b271fd247261a4c7c82285650b5e074c0758a27144a50545ac4e0f8b5e5f626f9c40500ae37a63ce87ce864f03fc1934dd5a82a16bc93d4dbd89fe50a251cc3f92521234e202842c825f2c8409747858e922d9237fc8d30dfd1e0e33480770a0a383a3afc78b07f6179c44381d90bd204b41cc84b5096e0bb4171892c8d9b05342a1c2e32ff1132e02b87ce81b312b406c84ca88ff1e0c23f405780ae1f2c2a186cd0eb62d1a366c0570f961f142a18cc50a461b3495a8cb68d9b1e041df8c968a87015c3e287cb0a861b343ad8b488d9b148c3af8baf256a1b3465c475f8a464d6c95a8cb88abf0f3c285406b857610aa02bc75b0f8a1d7c03580571c22338c3c2855f15f11e165b88785079a31a2035c75b00d524466e68fc708e63f2a035c0571472244451c875f00ae36f4291806a945328a466a406b8eae4ad470887810ebe015c1df8dd525e601ac6f4937d185d37a63c2937d190137563c0875f077e37522eac5d50eca519cacf4dd5a5e64df45614dbd94f2148c95a87571c222d8c0c9806b0e9a43ac7e84a398ebe015ca4287810abe28e251ed7d5248e2174be34a3998fe321c51c8a29179528e61df878107aa28a493d97c7147a28e42d7885f005e4fb2643c3bf16162d8c2e7980b07aa23ec43393a7079a2cb263fc78114f228a4215475f8ebe148c1fb888698ef14bc639cc870be12c466e8937d0731244629793d480d7039435c84cf037e014492f806b2cc51e16185936c8ebf1d6c2a180570f8a02243af855f15211d7e70885430f8a02245dd8b0d00ee4b44a428bcc8eb7148c7b3454380ae150c2afc52f24a9150e1df80570a464ad40c987471fa2377c812812524d610aa15dc58d0e8a173c86e416181d61562093c32102c2173c3a2859b082213bc72e885f10c21d7c3ad921d25ce227c2a1866f0eea1894239878508fd015e3e287cb0e4e049c02b8f67256a32dc6628781077e325c5a3405780ae1c9c2af82ba8d9b173c1b18bdd18ed142e3ae93771206227c4c942bb8e4e049c3e287cb077e142c19e92330be24ad4049858716ee2ebc5d382bb0d99142e09380570e3a1f2c16a832f0652002c2858e11275604ca40bcc731b69142e19787271ece049c3e287cb077e2d24588875d0f024ad470882bb16824f6ca3a85cf1e75049e02b87270e3a1f143e5850b024e157e16f8886824f3d9c0738303077e0b5419783350652157c6348af918422dc409380c7102d157e3c083bf0abe104442e8861248e4d4448883d517062a3c5ca839f00ea049c639ced31bfd2446bea92f5170631fc547455f96160f54206885d248e4c342af81d28ce70f3c5b2874526920fcc59d408d811a0652285c7cb0f8a0c0c391872700ae0b6c197832905be221c38e83350ce6039c7b38911077e02245c28b0d172e01d409380c7099e493c28549119ece1e041df921707aa0e7c208885f10c24b9c3378c7312222bf2639c89f15571d744c9491195f62c1437d8910910f589c0eb4673877e19ca40bc4cf249e0e7c6b44673a56a19ca02bc32f00ad19be2e796fe89df166c0bc915c80af1c9c391871d0e221f1402b866f09dd1ed60bc83d5081a21849a88c732ca119be7b386e31c2259042f8857103aa1ed433783291bae14ac6ee8ddb1b7a1a3c00c8bfd05a237223dac3291bae37746ed8dbd09a6314c67a8bc300320f541698dd48cdf375c6ee8dd91b7a134c3378ccf1696205c5d84673885602249358a908a83376c6e3829f1b6113be3e587c50e4e13bc60087811ece2c441df92b5192e2fe2277c7270f961f14388872300ae0cd41df8e11256a3b746eb84ef1bb1142e1cf8de91c320a7c6da44efa9b20aec65284f9195d0aee3378e88826700646ed40f1a4d62eca02bc7270e461c7438883030f8a1f2c37183290ce603c4924924f093a0cd402b852b110e142a02bd24f093a23247b38057073e04ca02bc3bf1ece01ecb9382bb0bc217c42b6857109de075402b87b51e1e3b0c2a08f0a80f701ec03a807916a501ee56d807b14f11ed6337926b2245015e23a80571daa3b042a08ede80af015c08d9123162a2a12099d185231e3be48c6802b22fd03c633983290e4e1c8c38e871106061f140788335026614ac285ce110be22aac2b881d50a16046c76c41339ece38442f8856d09de04cc3da8ee50236509c2698df323ae42a4168910c982f0f3c2da40f18ce60ca4393871106061f1407883351c22221e29583bf110e2aae7b385f10ada15c427781d50a164d3476b80eb182a146c60b488788ea2a646068c0b1ece605c28d8bef26fa4d32285caa3154a146c53e40f18ce60ca439387230e220c0c3e2822b066a03c423a850b1be63b9c16c811b1c222aac56d8add0a3658a454240f18f9608ac39380f12101142e3e58329066a08ac339872706061f1437185e108ea384402b8ee301e33d9c1cf405780ae046c2698aab15b62b74285851b01e2221a339c3290e4e1c8c3e287cb077e19cc92488c9249e5c9c24e83351dba3adc71f8bff18022fe45fa85970d9b173c3664e3f80f2) (q (ReplayFast.packedGroup 6 0x13bcb1290e889df04dc3e284cb09de1e945b28bcd085633a44008cd68f4b04dc3e284cb00ae01c43d280890ab34b445b844ef832604dc1e687c509960f2c02b80710bb20efc2d1855916ca2f342158c5d09de34022acc071077e1e9452192d116e22d74b2d832f0f4a0f441e7874d16e22cbc53d8b3b0b1a0c2c0759653041639746c38ef30ab21d6493893d894871d340388ec9073e4b448448b2f03de2c723d2cbd91aa22c3209bc3cd0f8a132c1e580571c222f7400683990a5e16dc6218757079e04dc0988a43037e31a462e8c311b7e056c2e796e289df0c2c27744cb98fe0efc5448c770f4a14bc7b383cb256a32a41ea878100ae0f3426583351bd20e6406f8a43879a06fc0218a430746447c74d8299052245ec160907e9bd31e942978f67256a17c491980570ae215bc06f8de8995332a45854de9829206fc02e80432a0243dc0564c778f3a1e941e58c770f9d321e1e587ce98ff0f2c6f44c2d853e418a3d2c79d07961f3c3ad87a48f6b1474bb747a58f3a0f2c3da87ce89db0f543c093a710ba4c343d28565039e13b471f412f8616594c430886326a2201409781948f6b30b4544805700e252143c083cd077e31fc265830b190e1ed4654d38b179530b602b800d1c2226fa544ca890b4a1e741e5970695130f2c616809315121e7402b83bf0f9e14bc2f892b50b0e033ca2488df25ce55cc3ca86bd0d4a0cd406f976a985b1e741e587cf290a015c1e5879d0f9e3844616805d15121d741df819328ea148c04480cf24d6409472e8edf023a10aa5bbc05f00c648aa544c79d07962a243ad87ce95131e741e587cf0f3a31dc1e58057001a38443e74a439512290a006c00d003a30b2006cc2d002e003400d805d287529be3bf83bc91ef166c3ae83630e924a8a46ad3af2c3523462c69226919f40345d6489389fe4b2217ed11b05fa00a23cdd40f08a116de0ec8139110d132e2658b2c8a87150c5d78cb1197203ac27f97f1192e16dc47745438a8613fc70745438f021aa4731879b119e234447f930d25ce1e8c3cc85610b56173c26a8ca88997325c62d42598856056c99442578f0211f20a2cbff01262dda02bc057028a132a0c5cb4701262bfa05cc5cf06c5015e02b83cb0315015e2658067079602e402b825719822d145678bab1aa232d42ce854319462004b778cac84af02e41e583cd00160efc354825715a24fc43a39773158d095e05c83cb0996019c3c583cd0bb2095c0de82590b3a520212cc00b061e1aa41df91ad03263b543ca88f91126002c35485d927e209648f481f1193d09662618da72a71095e05c83cb079a002c02b84cb00ce1aa43c585d904ae167437d8c352ad23fcc1cc91fb04b1095e0df80b907960f3400584cb00ce1aa41df91ad003e151c3ca88f711aa3b0c08786df04ae29ba761cec31db60e64b9986bd0f36046c08b8db09dbb46b49d28d51193d3b6e8d681931dbd3b565a393db27e21e5459e88f70a0a19a4b094e638d7e398a115cdcd1f9608ac7bb4541a7162e9a12cc54104b2397a769c13f2a553b0e6e88e5302263b3a360cdd10d82394a731cb3f1c1f4e2c6544df3950610ac9ad8a6c99cf46d45684c358a6e4ef2265c3cb0995150e2cd8543276a239c0ad969e94df46b4b644543a66a5c4c2a149c38a0a19a403b87e727011d7e17681d888bb3fbc37a86f71fe611747f845e981ce3d2a2a1c51d2ee912b62e7932a839f1aa4186965f039e16bc9a5425982263b6a12bd733073102e605c84050317015c3e7842d0bce0e641e6878b025a4e0c1fd85db0fea17a49f8875f0316061c44381d9095a12dc17982e3005206fc02782570d16096205cc40500ae10b4202805701721f3c0a2d2b30a4a037c0a2814d0ade150a28bc517165911e65e593b52c2e2ee421e80770a0a11e2366c747064f5c849cc978a82670c9c9da8c5b0266339a193c6cd189102e602b80b9064e212e46993f1080a0f34744884b0ac5234e86b8a78909729bc4258b0b24621d1c3ba93c72f41212e044851796b604ccb90432780ae02e49f884050f9e0efc1e68e89064e145c53f8a8f25422a14543830d0d521d1c3ba93c726a9145e0448179156a4b9428b842b17e64a547314327a7e2176418b841110be218490e92e7113e21dc0f8884b11a62f2c19392b491a71d1c4d3978b10050c9e279878b17962e5451184b5064d212e4309351011205e49c888030d9b04cc666456390962cb228bd721064e217c279921d256a07c42154327880a1aa4b908ff310c60e6446a97612e6504ce07584ff10ba217c09992470b6e4b9c2b18e0f186904ce075885d10be23fc2db92e713865ad205cc05711a637cc02b80b90266145c80683268a2f04cc05c840500ae1f3c28b83cd1655145e2f38197079a2acc4018c6500ee1d1ca1e43278f56008c2028a59105e319c96583268267015c05c83cd09cd02e605c840500ae4acc06f85250ade0514366882e817310146f98057077e02e40cb813327e21d7c57b8b6f19c20c2c0bd91fd272104ce02b80b9080a0e649f880cd1d6e374403b8bb70112337a05cc4051be6015c5ee8e8900ae09e41df93f101725ccc066965310be4b9c75b81330d4a145c3ca8e63209d3ade5848ccb81122db2099d65310c24d4442f92e710ba5ccc35e83bf1996236c1d38133003201dc3ca874719bd332e2b881770be2) (ReplayFast.packedGroup 6 0x4152200c2d72ff10db6200932086c725bc190d3152ca507fe19787ec83771b54096418b803240d20b0cea9224e0a648cc413787f25602099c1ff0eb20db2093c3d3032d02b6ac6842a80af064c8dd9038803f007cae0801f283e0f2c02b408d80ee4b4202bc08d00ae2b4400f8dfd158e29b41df81bb19ce064c21585cf02c648b4569936315720e640bd87611b2a11a2046c057015a29e40468a65272e049c53d40ad815a049e02b801f26c606ec0c991bb2e3502b602b808d077e06ec215816303e24e2c44a8af915221facbde408d80ae007c2f9859d17ba46ec1cc880680af023409380ad026604dc57f8057167e007c6fe8b3d0a0a007c6fe8b3d08ae2d1c2cb93630e8e16c45984137831604ce0568127011a2d1c5a4801f1bfa2cf43c0847d02662cfa056c127011a007c5a28523015a2cfca298b411bfa04dc59e4127824e02340b0818b00ae0c8458583cd0a2d0c860b0801f26c606ec0c9839923d9062e00f85f30ae24e0a0b0c127062e023400f8dfd077e05840c5836308ba04cc5ad832116b911765858b030a1e12a4a2984ad16090d8e5aa8b0116a60c861ea921683170c5c27f801f1bfa062c1b1880f079a06ec1908327165d0d8e58686fd16150c86067880f0f0a2dc20c5cb55101e2c020b0c127011a007c1df85f50be6143c2b885870b3a075c1e7816116b62d742da8b5682c30efc1e78317081a0f3c18b885d117a19cc5b84127803e049c0dd81610a4617da093c08d024e0efc00f83cd29ee2dbc2768b2a826f064c27c801f0e9a4752093c3bf003e049c5858b0d1612148ca29926b1609049e2fa85f30a4615c42ce81d716de2d8460b8b6c811b049c00f8133011a06ec0c991ad26c656448ce4133803e4592046c133024e02341df83cd001606ec2a1408d803e17cc2ce87a5024e023403b8193235a38da046c01f0be615c40eb859d0bea143c09381331bfa329464e8c9f011a100c6534127824e062c09b81328377007cac64137877e010c03b813702f201dc2cc93dd2e5904de00f958d08b9010e03b85990085049e00f812726c647d2093c18b079a007c6fe83bf2b1a04dc093418b8266007c2f9857103ae06ec0ea4057803e015a0b0d3630326413cb8d412798962eec66b8ce314360c2c09341378f0228a49358d4f07aa2eca099c01f0bea148c2f9859d209e54ca097c179019b01dca3d40ad803e5422046c6bf11ed015e36f942e80871414b968e590cd23a54430401f8086007c1e580572b6e1494639818a80af010c1e5801f019a019c5a3874700ae02340568b4514da01c41e6813300162cfc18785592f15033664380ad8086007c1e587c50a463d9c5a38b49290a02b45a0408d8f4a2bfa021c08d2466007c1e5805700e24accbb1858727f6056c021809302f2329465b91ad28421c02021c08d2ec60f2c00f80cd235a015c9fd8043032254040ad92b30ae201c49c188db119e05845cc40cd811a007c1e583bf2ec60334049812f1989033604685252ec60f2c00f83bf18e615045d7408d811a064400f83cb00ae01c42ec87cf026e03342ce922923964fc405494710036018c5bb92250eb21eb43b587672af24f7c0ad935714461cfc9d140cd803e0f2c02b807106422b44066842a864304dc0bc801f0796015c038832128f632da190c05700e20f2c00f808d06424fc476e4321a5a232d209bc05703221e94046801f07962eac5d68a830e8e4fc49d28ba2819b166c2e78362811b015c0c884cb0f8a007c1e58071077e5214046812f019a1502097d38b196d03360bc859b0eba5a42056c3bf24d5023665c935b175d007e1e58137085a0334046812f0f9e015c27b92332566037c29289e92ec64fec2b785710326007c0218547015a48fc28984ef073216dc5b18b5316b61d3419045b7a466024c3a38b0106422c0a27bc42d0f9e3adc1fd85b689df0ffc841432189ee46220b0c17b0b36066c95593f4819b0f2c09b87cf025e03340c8808d2466015c95985252ec615c42c393fb0326056c02195010a2605841e6832088bb4b445e5432183220efc46d9515073211749e74161a466024c3a38321204a3ae45d9412f811a390c27740cd811a04dc02b8071019a4b44bb18cfc819b0efc02b8137011a0f2c3e780cd00e2024c96897631791033691985b70f5603342f383cf0046295466f8197281a1664a0c9012819b01c42db83cf081621849a88195255e056c0bb81bf02620752046c4ef00ce224c04681610199023636683bf00ae01c4066812f079a431c55a92d108220c9c21588610e7e4d4404647b58bb21ed2366c893019a04bc1e680890d9a29fa23cc59d2452290a097c12f019a224c277806702c304dc425413387963a22097c0cd112604dc1e5805700e20efcb968861113e4d440ca815b02c604bc23c817927220f347448132825f1d1c50f40cd826e224c06684ef00ce04dc44983cb025e2db4584965b079e0f441e6878b1d12065c273924d16b2594c35e8160825f04dc449805700e24b441e684e72ca604bc43084f3113e4d442f892b50b0e413c55e8cfc94872ddc054489389de019c02b87a5a7e200322acd4bb112513be64381378eb604da265ce11001904de3e284cb0796015c038813709de14bc95a85f10b0e15645e680931a0115662e7855917b22c341b1c16303e24ff41b1455981261562277c523290a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501cb2780f901e60f3c0a18303082a002c3a393488df709849fd8ab08df3075c1e7868d1652142c9c18c628d1b098455889bb137a21f45c8826115623184315d7930125145e06f81c688ef145c001426184c22ca423b862b185641ec00185ab18c118ae1308b2908ee0f2c9f083dd071e10a4199862b05a25b143e6462b8c561f322d5d6e12a5d145639f931088ef318428a8c6308ee2f94615447788ee2e4483c800a8a2b11dc5c89397001511de130934116510986088819108ee002c12b826118c111de1e5851518c60f8c23b837b172111de63084770a2a318c63083e30f1617741e589bb137a14dc36680c5189e200462293ad276a1be461545158322044463085150016095c130c26117211456630875d18c21d1c4c988df243a07c40019537088a056cb5c8b9084c32f745588c2b1866000c2cd876102f6064422283992cde1d1c00588e9287a267c1e1886700e201d403b815b244e5cb42958c4524960c0c62f868104c111de6a8800284af095c20281c908ee30aa12bd755080a072412b8c6288ef2e44005907918c1095e5c8800b07aa2ca42858c60833f0b5cb624079832636fc81c4043800601e42ce92b3256a5634021801f0bb214dc48e891f260e07040e18a692a721f1c1e787b10a162ada03cc00300861674401958d256a13cc292946b2dde2acc53f8aad0112002c23b87c910fe2ada021cc231006067cc14819f00f2010c6148afc8087002c2ce82570cd214140218317274a4de43c886fe84af16740058077033e119c03c811104ae43645c94257803e16aa0cfc46700f2044400f819f04ae01dc28a8c67172e1f2c00585ab801a0f0c6e9451580f2067c12b85970b3a1e043468b9312f625dc3e5800b280a14542958b87065e0fc43a38aab2c564f2c46e85ab0d7a23fc9ff846101ce279c5c6468d833e095c2ce868d1382271443d8c908a2b1454acf468d8f9601dc2338111001a2c4212bd4851655067e03c859d0dc6067c57e8c9103c3254c4a881e0833f1674b7780230dc656343e7807908fa056c0cf900913a207845cb419f98aa1d744e140798b3a02240059829100601e461196ef033e19a412b80771002511c6134257965e095c592419f8112002c61180790f9660a42ce8b2b18ce20640cb40798112002c40184670df64ad43e5859d0be604442ec8537259a5bbc4db852b015e1a3492080791c2e10940cf49b7803e070c044800b0b3a200c23386fb256a1f2c2608abd265d11f695a801f3072585a001cc4318ba11f40018b8f07aa596c62d400398b6000c62b801f038226e44db81c30f8e0f3c4018c432e7e317223ec00b188631740018c5718b61d744018781186e10ac99d8c5908fa31342878f671cb22c9a621c00318ae310c00583ef0f92019c4018b8f0bea2c9c61b842b0a1e20046264c438006315c6148b8f0112316a614c01f11fb0fec1bd400380062e3c5ee8f491851174e295940929bd000e62d88fd0006174c005809307a210ac61497330d7a1b7c2508c4c8ba7174cbc9842a8ba7173447e878b2f4e30a43b6973318761b7c626400391fa000c2e948fd8b2631743ae88fd18ba536c61483d5001617846df896f0326229481c889f0f9a2aac19993e1164d30de2fc8c56986b115c27a859102f247c4ad446ed86061bb45b24c2d9a5a30b4857828b20b530b6141829d2225305e27f84f919452f661f889d6979745448ac91dd0dee474a380c7012282452c373914c8e031c0437886eb22a51c06380914296cb410c37786f523ad1bb637686f7239d2d8e5b1829d0536397a5b1ce4905423e1a531ca6304fa39a25abc3571ef513c621284f116632cc4147829d1f992cc67bb82971f0d2c767278e55051e3922585cfc1045a3742278c4f10a592c167cc911c82d356740b4929526692c0e2ee8c34957b4b7c87248458d3e2112544d2372b2e4b82532cf8d206a0a7c7324a298a4e403a07ac10301e9287e279953a8c83168493794f92d461902506c5ad276127a644f9748935b07c45e449aba59a0f9cb3c80cf3075262e226938683474d4444f81a292c335cc8c848f78e8e1d3467c48e18de244ba459c0912d5512c6ab784b1286d03de07b93768f971f2cac6419f833e22ca115d3531051089e11582271b8e08b47c248db9e36088c79648cfa9b6065a45ec58d131522569558aaa91274d8c5b5484b81ca569cbf9804f0589025e04b808b031200a41a3838a9087088c6e44227845608a41138dd8902b58b40b586fc888b4d7c222857123950d361a68888900f16540bc88152ac51fb633494ab11491eb614c912c8d2b1a5437047a5985e4dfc634478f8ec247fa21cc6070871105e20b91788f0b13f4656452da29e14b23b5c04523991d7eb2e93c08e031b948a246fd8ade1d9cabc42618d3e0982366c537255914b64b08fc286f704b43af8826847b08f41bd433d867a14b2065c4710195124e13d8492882f105c9c6467f803e1f5a11cc239234919ce098940a8bf3007ca0b45f7803e0702017c3c3005d16de3c489aa844b089474045b5803e3fea2acc01f1f850d2e30c834a8a87043401189ac8a831e3c61b45178b3e3232206c3d5081912b61ea84ac8a270a6461644f78cfe210c2fc44ef91de42e447c44ed861648ea265ca0d11dd103620684ad90ba2384923930d0b5e16b4b034469972e0224634445d8b9a) (ReplayFast.packedGroup 6 0x30bc41488a526a205ec0068595260102c66c2800c801f02c4007800301f205bc0c3837d1659061e006859329a503e613080b183c22e54007800301622bf4902873f08d605bc00692e90f022f6c1df8f24816307840588a7f001e000c0068187171603e45ca418783c22e54006875d2b76003c001859f03c202c453f897712f60034279850709fa2e4c5c693ad088e50d4ad79243095e2e1c529898a81f3165403b85032ffe229444f887726a22794a2440b1801a03e42ca80b100160f840f085cd04b903e6058800b03c20f840888afd030e03e45c340b1816254da1f0c0b104c354dc005800d095a5f1a12ed62b172908ae0ad822b033102c612e800f000605bc0588b2d11c60032058c26104ba056c058800c84c30974007800302de07840068afd0b2a09849fb88a1261a1e040f09439172909862e6800c84bb0984007800302de056c0f0800d07c22bf42ca97930016505c1df81bd0b9a20a422a88ad00e2219c12e814287c30f54bc9800a86fb003419fc15b2fad09860f08261079e0cfc0f581e912ee0f54929800a84c3003c001816b02e6098407a433f801e000c0b9816b01e90986007800302de0784006895112ee2b944e441e183c221cc19f815b001a09842ca8829114a4d440bb8198867f4fec0f0426183c24fec007800303c248bca038111039205bc0b5895312a200a498d818d163e03e47eb41e1867e0784005826107ee4c84bfa8b1e867f098400691672b6229a459284fd165a1d74add41e184c2003c001841303c109860078003088a002c130800d0b2a1734b154261801600342ca800f00062ad44e489c7139627342e6878110525fd41e188a1114630bc22e981511fe4b9ca09873f0e861e6407381092b6204146298b43094e31220e8c74711d9061e007800317ba530c53f40f9801e000cacf890125ce061c4a9895115fa29a4a0383f701f1061e00685cd001e000c28a9204825f16242e5962a81ff0fc44a79302801f003c005936f001903460e88b86810b14ac006940906fa01d4207819d079e05dc0ed80e7021a174c27e8c26808716242e593f7114a4d44a08400f8086003c00685890b964fdc452889f15da3122021c08500860e3c0c285a701a206c2021c00d0a9a010a042c0ff025e2284986808526ce25344468b94810b03fc00685890b964dfc0c3812f114a227c07f8765010a2e520e8d7491729061eb0c812f030e2534596418781fe04bc1f088a526a2227c1e5853f27420034b61852b06fa2ad2097d1ef001903fe00691ef129a30ba079c8a5113e228c97388a1261a30f2007c00d0b96003c9b288a3243a5b8486140878eba487446f8084801f003c3ae8a930019003e0078043801a172cc048b2c801f010cbc9800f001a16242e5879d010e22fc28197ef1142228c452930d25ce227c079833301fe4dec3d240ff8f024ddcbc3866e81e70e3c5768c2e810f003c6208aa7156a00342c496a8801f03ccb0c84670a7e29fc4bb897b0a4e037c19f800f010e523a079d619172a586400685cb0b12140c1b980f3170e27a445240f3ac320034281840527c249848688b9481a3003403cc15b2ab1010e632953702b6549a006c0f301fe010c097815b2a4e03cc006800b00f2034499d8c6681a303cc07f8043025e056c228921d11be224491a8745030e0344006800b100601e4282878f134e47fc6188b2f0ac21694b7b8b9e825f17dc07940ff801a002ca9b80f3001a002c0978b2d164631942d281d1172a03fc00185cf00f231a40c380d11006056c6df8545111623fcb778c5301d61afc26d412f81e607445ca80ff00060344097880283a3003400589cd139221ea07fc0f3001a002c4e480ff26462e5207fc26101a203cc006800b0f96319495a807918d2074407f426181e6003400592b518462cb440189cd1392034400f83cf11b22e54a9b815b0a5203fa0c3c0f31006162c2cb85990006308c59640d181e60034005880300f24cec2fc8ab7156a2acc3ae8781008647fc46e889f261a21fca269751155900360798187001a17e455a400d81a203cc0c3800d0eb62cb2006c00d082a09840bc8f1d2f8d105640180f281a303cc401800d030e1014079842d165a319403c8261105e13cc06880ff8a1e314a068c3d50f021afc22b87a7240224142dc888109a900361e180f3003e070420a8187172a03cc00f81c30092200c233807901a2003407f83f72a96150c0ec40ff92a246cc48e40d1803e070c3d580ff01a2008c3ab943b0a5e3b4a20ac0f3100609843c0801f1846000c2c583c30f660702130c18700f231a20c3c0f3008609840c3935b01e6010c03c801f172e2f740e087f11861061e0c380f284c303cc02185cf0b1a58ac202807901e62cbc12bc5a528d610b20c3c0430b9e1634b15407981e601e400581870f8a30a427380670ac6095c5ca81791006166400f81c102b60f0c97293cf00065d8c86342579006010c3a280890cd21dd447288e70bf248d4954878314fd061e07980790016007cac68dbf03260f0c8e0407981e660a43e4807881e71a3463080f31722095c00582612f262ac2079c6f90d1a2ca437d80f300e2056c2cd8177031a066c61587eb11d259ba079c6f904c22ac44dd89bd030e32640e1818d18561bec0ad80f32a5e000a079c3bf031a30ac4dd89bd04c22ac40c38c990d1a2ca437d922f0b36)) (q (ReplayFast.packedGroup 6 0x4ccc09586150c0e039400186bb02523f4c16a818a859b020c7ac891702570b342d48083086e005430a860f0c0e00746fb91cb1eb204ac4b1859f14225834068893501521aec3418de300ee38c2166c08512de228c9738083086e37dc16685a900065bac3a397a7078e5e2c81c8957200a259c9d9842126f50b360418085086e0b3445296eb0aaa0c460ad81a2859b25bc0424101804610dc21d86150c0e0c42042c083086e5bac2aa815b1eb2293c2e691cb0b3e28642b88df712d6008cbeb8455132e01dc08089428107020c01180850106185430389b515520b32041c0830256293c4d485a90c32181c3a780230c2a183c06886bb130e14348ec412b8b52000c35480d1148d020e2d4960d0b52034400187710f9a185430386bb0c321d3c01197e5018e261c279850d01061aa452d893b14ae28dc50a875d09224f8ca6487730d7a228c456878925ce202407397c1052e04aa041c08323c1021628c808486330c64825835921cd0f6e2e683c330290e9614e90708727298c9e9437d803e070a1bdd63d00050c46bf284c90a221aea165c73d0596000a166c023086e10ec1884183a0ba41bc1ac8f368253060c187830d1251036e7ea8fe906a63fda068c0230a22021636b84e880f300648018fad10ae3f0a007c2cd1456000a006c4ab24da131a005c5dd2509000e03c80030796002a001c0db001e00340948085000647bc452889f06f630c49fc80d086f7036c007916708d20034202975881a330bc04480d0810b036c902816f06f604a42028079077e003c00685e1105222b443397cb010a1cd4044840b079e4c84b188b9686f704a4202800d0b260216007800d0bc202146344129801a04a42c3855d0b12164c00180db240a1cfc0b78079077e00342e68261172a0dae2ef9321074a5202130c3d12fed04a60068079077e53bc06d97a7105222b4433840b079e4c845ca40db80f2003c1e5800b01b611a43c5800d0bc201e41e580db00160efc2b18129172a5f7cb2b8c2e8253002c03c83bf001e0034044897912ea025a06dc0db025200342ca8829114648740f88003030f1e2c2ed83fb0fea4daa094c0db00f20f2c00685e1165a5e9c5f28b1e81b7072400680790796002c1df800f139e274c5978c69012f165441488ad10ce102c452889f11464b9c2e689930e8e5964bd383da810b2f946174079812e000c9838079010a505c53440978252021404b807914d200343a688fd15fa55640ad853f165a064cbd38093200a0e6c58f81c706b60e3406d979a825300348f788a3243a061c094800d0a7e025c03c93f914fe2ad40c997a701120e6c553838f0015061e006815b218504a629f874d001a235c0ad81c701b6064c80283c306b6002c7c5839324a1025e03c8085001e2adc59794c300061d3403c800f156e003446b815b0a2d01e6042800f00f2025c9a08b2e812f01e49fc809681f3164cb3f896e812f02145968085001a025cbd38b1e812f4e3c03cc085001a01e407c876d2e661af40c3826112de228c90e836b0942025c094800c86d7003457e89ab259a000a130c07901f21db4bda800c830f01e407c97330d7a1db40068b9509425ddc62940f9830e30bc07c826100160f440428b2d001a4c1c98e800284c30214596800d20f6000c9849558830f0034bd38085001a2c7c983800326124e4a07ccb9501f22e1a094d679259a056c9c98002812f5ddc5924079801e021459789d113aa00340948003012e312c03c80b1838e58bc9224097801e02145978097001a04a400188a5113e140c6348d632e921d24868815b186202c429581c724ca0e441cd4129801e02149838b2e81630034281800f010a2cbc04b88a510ee227cb4592f9267e30c41c8852a812f003c00691ef2ffe000ca5e8c4a810b02c445293510162061c042800f001a2e5c9848982810b0214a0980e7012e061c1308003001e003445288ad10120dac0ad81c7018e4ed462580770a0604a21b5c187001e068c6344261801e0034b9a8c68830f02141fa96c52e66025c1158261030e14dc06282d70f16176c00685cd0eda17740889537084e056c642838d27ae11520c3c18700190986130800c830f4cdc0014097812e505c55a4097810a003c04b81870126499c5cb800d012e0986bac8084830f025c0058085001e2adc9c78aea812f003c04b9793156d025e04283dd13ae00342ca876d299e5cccb6288cb04ea0b9c16b84391052229444f935103c214ac9e68187188e2acc04b94ea83c30f741c68426830f00342ca8829114a227c3a394ac81635f4c0064085830e1e2c058808504c2177400583f923d60d0c0f0856f0eb205ec006859510522284452885326a20dac96983d102b62e54a4094cb000507860c3800d0bc202c4b184085830e209ca34840313ae150401380230162002c130817b03c200342ca81910bc220a445288ad26a2219c404819d00e21f5cb1886d5268a41cc172837d010a4f5c1bd8ab486fb19f4197839904bd0dee006859510522294a65847684c3061c00685951052229444f80b10bc230bcb98899284bb012473741e183c2061c05888fd170e024c617422b83d607a43c583ba82671b54b1883f902660bfa0f0c17b001a165411581c0830f003c6188c6901f35e9c00640b18162003407c818707c60decbd38b86830f03e4007800d2f4e30c207cc00d0b2a) (q (ReplayFast.packedGroup 6 0x9aa00acb3120063df41498fc28017005400540b1802a02c207fc01501fd19ee00a968c89630054258466f802a1ffa314c0151711187600a87b485fb005417e461b802a4912102c0150409186600a943a8c2b00549d1447b802a11ea0dbc015036d183e00a88988c1300544d84607802a40da2edc0150f7d174e00a86b68b97005443d44b3802a12ca2dcc0151ec1162e00a89fa8afb0054c1e4563802a48222b0c01526e9118600a8460813f005404f455d802a32122adc0150f8d152e00a96448a630054b274189802a0622297c01526d514ae00a867a8a3300549764517802a4d12251c0150945145600a92228a23005430e4029802a00a2286c0150026064c2a597e083a31d743c083c703a107561e3926a826b04d40ea44ef8fb24c9ca72933e89d30e8c19c44e78c125e3a26dc4db214e0a0c88544db853a0a2c82944d5a2de45d48b6907d1c2600fc86044af9dc63bf41ae8ef684df09bc00144a7853a0a8473544a188ce1a1a032c0150afa15dc032923900510d867918ff706c23dea0c0c1811e451156be1981915990f263eb920c82070f2454e810308a9124600f88f688ef3a9c1ab8e9688d3035c071846888d734bc6c4827f1a2d11a600a942303ad040e1ac810288ab395c722442188420e52222c445212e39d415090ae888b111475791bc888b0a7414d8ebc88772d8c31444399ffe0a8472d4415a5ee3f02209c3591fed0f367b1915f06b2465a196d09900760a4489c4319a0b242b41468e7285ef06f433642c795ce45840de8e850a623a9c1ab8e6a84570b0444196a68207446488b410181c651dc267402580324082010c8a11051004e009810300422802011d2d72f81008608180130042256401181e503d65bd42e68747082a5a02010c1030026008c3a396f503ca07ac90289f3082a235a009c22b002606f4080861b0c120f34001875105ed006e2e685932c55004e11583bf00460094009802100360c6412e832d079e104cbfa8be9058e10e44be932112a910e64b4916713290b1e3c085cd077e16549fb845d114622b439f92e710ce1e6420886a506060b1c00e441393324c844b6859508261d1c52f441383d207ac537845c865b097401185cd04560efc19684130ab65d3c2c48a4104ba186cbe5896c882717341df95a4865b1654ad2431984560efc011832d0632104c1e7843783d207ac9484413acb64c6451d4319882610dc18c441383d207ac1e783d5148229bc475432d88720f54209832c8873008c11583bf086e104c18c4437895a102a209c78b0bba288ca3c861b0c1255da17bc1e903ca440c518871d05ed0a167de8f8d050a3992115c0230456275c1e781e903ca0f0c209422babea1dfc11589d7079e0f0c475840b14822194983932d2fa625b220dc27b1e851066902842a882f164c1ea8ade882b611c7f2441389de17343cc923b0d4a0c0c09443e38b52000a080c02304ba040452c825d07861734c0a8945065a22344cc432d8112297a080c1030046178412e87d307864a7c1f183c30b9a0094009802100362644c0a891302020fc44be874b14424bbc4a5966b131104064c8825d0c2e07a40f2860903d60ed41e6810100061aec19686a912e607bc85743e38c2e07a430481eb07ee0ed41e680030d76062a1f0c18507150bde0f281eb059b3e347f383572071008e011825d83d207ac51c40238206008c12e82cd05ee007cafa8a0102061dfc30494390a1652fc4818959240a227c57689f28047008c12e82cd05ee0f8408183e30826252c7b395c10e4e1f3a209c50b13290f8e12e82f7059a008c1f18303082e10543938412882b570420a4417803e57d40f2860903d6105a1f1c2f7059a097400f80230606079430481eb07c657d420bc40f0106056ca5f8f38882b007c4eb97f507e225521f1c2cd04ba0f8c209cf672cb625a21f1c25d02060f8c2fc842d12190f8e17b825d07c62594407850f12b90f8e00f861b03ca18240f595071e4a05bc3aa43238646000a1f0c025002617dc9a383e1256a1c9c08187ce87c3009400f84a52a2d0bde166825d003e07a401282f707c20fdc94d43e19332040c5028319acb6297a17bc25d003e2f62166c25d003e07a40f583cf0769097608189f914a20bdc52880230606040c4fc83c30f02102442e930d2872292a011c10304ba27e452883c30f020b3417b831913c2008c9cf431985ee4c2c48488670812008e0df93fb01ca008c49842f787aa0f4c4c68bdd13c10b360f281e9059a06f409486170c1223cc35d81e503d20b340de8129020609744fc83c30d7201e400142cd825600740f481e514610b1e0f481e503d60c6212ec1e903ca007c094812b003e186c304825d0b4a16743a893391e69097626185f0825707a40f296d50aae000a094c2c70ef2000a080c1e903ce0402081c3cb03d207ac1da85a90006186c0f481e503d604a43bc810308364a5444441038b52040c00141298b52000c20e8103878e16a400181e903ca425c8828d1504f6106420b4101ac3e040c17b40ddac72000a068c37d04ba17da042c0dd0005020e430935110ba4c3492393e71eb64f12011c30b000500761e68002802b181c30780832396167c0688683059a10dc01193332b3a005400e80a90ae204ac042810103aa40bc80e8de108e627bc0448984820304a42d481008253034416684370046) (ReplayFast.packedGroup 6 0x29dc5ac8803864255c2234c7f5161216d45b784030fea2c244b2846903851ffe8f7874d2a511fd63fa8ccb16891fd63f5979314ed1fae2da8b6f0fd6067cb3e8b450b6a2dbc3f5819f003e0f0c3fa83cf07a2065c1bd88cb2d8a5ccc1858f4b05ae3bc45ac47f5acb62db23f5c5b516de0f8c1e38b6d2f4e25bc3a3819711422f6c4d990108fcf0f041bd45b58fd62d1491086cf0fd62d143f38b0907aa0f0c9b7819f07e216d23f8c6cf032d1f9e4b287e7033e07562fb81d506f91fae3ce87e7010d1b3e3ce86cf033e021c2168b610b3a3242367c6cf16c21fac8b38bc88fd717843ce87cd19fa022465a838f11c60f3c1e584288d9f1f9c3f592050e7e1e04a5e86cf08b91fae1e383e28fcf0f8c1e38be916d909e613c8f8e8f9709e493f44e784f2139a115c2790455053e13c814e800728a400147c784f22c0a3e2c27910891efeaa380028cdf19bc00147b59096000a07ec27901f90bf617e800281b3036400147b384f257723d5c2792bd91e9e13c8bf2867b09e419e47a59406000a3ccc27922011e3e86f80028f13417c001478384f234423bfc2791ec91de647980028ee709e4bf4477184f24992244c27909111d6e13c8d428eaf09e4998443f84f210fa04cc2790131154e13c85528eab09e490c45d38ba6000a37fc27911911aee13c925c8d7309e456546b384f220d2358c27924c517be13c85ee8c335cf400145b1ab0e000a2d5d70f000516a613c96da8a8b09e4af444e584f257ba139c27300051366ad3800288fb09e4ac7446d84f211b21f5c279249d0f96359800285870b0c00142b7856e000a0f9c1f3000507f613c81fc85670acc00142bf857e000a156c2ad00050ad615a800285730ae400142bd857a000a158c2b100050396072800281c3038400142af855e000a155c2ab00050a9e153800285530aa4001427184e2000a06ac0d5000507de13c81f683f309e40fc438d8d62000a19dc33b00050cde19b800286530ca400142f58d72000a167c2cf00050b261648002858b0b1400141e184f21aea069c0d3000507561fb855a8337021c0cf87cf283e066a09ac5f30bea15c409a837c83371f3c57b8af50eba2bd4ac685f71b2e10aa043c19f0bf2021c57b8af5033629dc61181d50855066e0cf8af503364ad4215875d0171066e0cf8af50eba007c279850f15c254dc0ad81e1038613040cd41e1a9fe10aa0cdd3f115b224dc0cd8a8d15ea166c2d48f651bf61cfc96f96a9110a065c8728aa0833717dc1f5837c810f067c043819b03c22c244b285ca83c31bfcae0419ba7e2066c5db8a130b95066e0f084f30a1e0bd41c68bd717821d740cd8bc92dc253fa0cdc0770b32066c0cb85a90b3a11f4422815b15561d1c07d87e71ca22e020cdc17b0b562f2423e815b112a066a1c6c59900ee0f9c46185f706fa5a140bd815b0982066c3f588e90eee1cfc6fd904e85eb29542e58bd483c301dc2f88571256a4d7c9688bc8810f021c0cf81e10be2168c2b68f670bf20e3466f807705ea54dc678815b0a510e362d1856d256a0e346a88cd2871b05e495a85f900ee200417a8cf32926339217ad2b50b52000c00f84a92ece489417a82ed05c65b0c0578dcd1ba609f46e54087833e07842f88587256a3d9c5b68b6f16c2173c3a2953702b6021c2a241e1833e0e34272861909e6007c28781e116de308c67f874519e6115c2cb80fb0b62307c0cb83e52d850786a9b815b0f02165c2d48003003e1d1c1e384d92d52065c3aa8c2316b203ec58c832b03c11d5667280fb18321cf61ef96c28c33067c28e8b5119c2308c0ea8cd289cb067c1c684e502f21474670875d271254da272c19f071a20040bc85a90006007c2878cf30eba4fbc60981c307be0cac26084c32d863d9400a438d8b52000c684953702b60e345b6851d19be14a42878cf0871b1e046118cfd078e136428e8cde833f067c39e832d8b52000c1e39006833f1cf4681819f16ce13940cb832d0b52000c1e387471aa233dc2d48003200a3fa4b5b85ef071a053c278419f865a0f2c19684e5032e0f741c78429033e1f32272c4e50e7a070a272c32d148a0f7c2348bcf065a0f7c39e85a900060f1c2728d0507ae1f348d044e5865a2f3c0be861915de0d9c2ee878b2c12340cbf187610e8e4a4c9568ceb09ca2d9ca2a8801133e33dca0d8cd889cb0cb439e907b09ca070239ec3cb06591866bc9832c87d70fac2ad44e582b654bc67b432d89ca3414196837a8a87150c30c44e58f3a1f4c65d873d09c91d3eb1d80028e7b0074196c32d0e7a2f745e74743805e1e5a39ecd0319761cf49cb8d048e7b2f94196ccbb07820cb2289c3d32aad0cb61968bcf032e32ec1fb93212a862d9c577830b302e5444682818719ed0cb60cb8cbb07a2596c681403b8076144c19646ff82da58641f4c42d0fad05b60b68bcf00ce308c5eb8bc917aa07562d481d5000505b60b68bab0dfe2f5483d8bc90e7a065c0cfc3e927c20f2c0cf97328e7b5b8461246ff8bc21f320b6c16d00ce10143eb416d937e10145eb8a590ea61f4c2fb816d02ce150a37dcd2f0df609f413d8d608df735d41418d588df3127428f87d68d3f092c1248231233e0f1c13c869f2002374c29f8ffd140e21ac41588ab1f2d1ade503921510d51a3672782971cbd1a1e6dd8eb31cf6484c75d46838b520bdc001426b9056)))) (q (q (ReplayFast.packedGroup 6 0x7d415c80190086107c1d381b9075608042e482d105aa0d0437182d703de08ac1aa8f1b1e623b043478bfd096e3caa115c1ef00320b4416a83410dc63b347f18f930d1e2ff47ee82791ed108066938d1b06aa34da021c15d03ea010a0aec32b02b9074e00f8a8b005e2b320e6c1932f9637dc39b929282bb0ae40ae8018837334a468e83551a71057616982d7003e0e9c0ae832f07921b1a0aec24f04860b5c197801f02ba1e2c92687c1294e0e620aec01f0faa3d72041c2d505a60762021c2b900320e9c0c0403ba1e646341468ea0805f020c01d8405003e02240178be51a0d00be00e8083003e05740448c1b060a00bc0dc83bf07aa1e04021840883731cfc902849082bf0a9415182630031057601d802f07220574202816882bb020c01d802f080a007c3e88be1032612448ce4083807600bc202801f077e0074041830b060a057c1c8929f17ca101400f87d102ba2a920afc02f0076020c181815f0eda007c20286c682bf00740c2838502be2f840c9819904561d6c74981bd0359066651881bd06c1057ebf38386810700ec202801f2e8e00bc01d8083077e10340af801d26c63f4c044832f184207bc7c681f502e31bfc0df415f880a0fa49b180891a11020e00e803b005e10141df86e3061a10341f4936302ba020c1c88ff882bb530c0448193264a3402041c40506823f4a01dc03b003e0efc041801d02ba022464d8c9315860f5427640838106057601794c30076007c0448c93191e503caac40838076007c04180891925020e00f803b003a101400983bf0112020c0cb87d70d521ffc409858b191e40d42b78850826716843db4083803e00ec3c585dd005e10140448ac30da658c464485752ae21724450975d136623ac6474073877e22d2021c85d10be491c98692e725f64112017c03b005e010c0398089191d01ce1df8073253e010c202801f01122f94680404380e600ec021936f010606e459d408380e600748f7936f11464b9c02180892fe211a4ac58b7080e704cc202801f02ba2d7c03983d50105057600e8133003e0efc0ae874d0b9e057c1ea92b925b223bc47d92470f52219c35e81cd162e159400f83bf039e067c51f81d282bf007c099840500e72f94039415d8266007c1df81792822058c2c79351279e2184186840b033e0f54ac58072826700ec00f8b3526b6322a041c01f077e49ec20585af0b76217c04192e702c628bc516874280e7007c5b5935b19f500be01783d502ba04cc039801f2b160224683402f82ba04cc039802f003e01ccb2d8b68805f004c00f83bf02f249ec20585af0b76217c43092e726a2596cb7e8797149a292439f802f1292057c683809f0b0e113cbb8819882bf1a9400e85510f8a06f40b89103053e0e8c7bf415d80e600ec00f8b3502ba596c649415d8076007c2028179197e58c4649875927121bf2099c0730076007c0cf8133003a0c9c3a38c928267007c039801d0266067c186840516d21f5c28d88928267007400f8073033e10141df81790fae4d8c0e7832707aa1d1c6834073877e098494f80892fa622b4433859100e60074b908d0880e716441df8089253e00ec64d859104c202241df97d3115a219c20883030b9a201cbeb815d02be04cc1e7929f0076101400e830b2e02007400f8a5d14c21f4457c8c210416203c19e8cf519c601cc61a80ed0fba20b41008fa48b230984beb815b080a007c37e963084c30efc04481b9253e2dc20dcc405011200ec59c8169803e2f9209bc3bf2e0104ce1df859502f253b201dc01d026604dc1df803b2e960f44bef929f26322dc4a618d00826704dc0be83d1080a007c1df8169066a102c42e924710a65474073813282d30f44202801f07f2204209bc3bf00765d2c1e88405003e05a4b7c881d10ba16bc92388532a3a179413081b93006164467887d7026d1646073817d06ce007c09983f9065e0e5c7f542618b2200ec0b483bf103a16bc0be83d1263210ac902873f04c117962c8803b077e05a440e85bb0b5e05f42f2826111d621122f2c59100760f440b496f910ba491ca8e80e710ca4cb41df881d0b7616bc25681b9300622fc2f2942d242233822f2cccf11d64cf22c8c03b07a205a4b7c885d248e54740738865265a21849a883bf103a16bc25688730fd61644c0188bf0bca2d749078b548fd700ec1e88169077e20742d7885703725f7c3f5487387a20d9c43945e58b2a179408d943290e710141fc966690af00ec1e883bf02fa073c1df97df14ed05a601d830b02d20efcba597df14f116461df97df253e29ea0b4c16906160efc01d974b253e2be20b4c30d06160efc01d974b15ea0c2c1df803b2e9605f42028013003e1734b1894ef04c21d9c2c891bb02d22b6a01dd079003e00ecbfa8d06901b149c406403b803e41e4202878b07a205f41df81cf033e1b4c67680132c620fe436e87670c1e102c01d885d15e2491cb9c47658026158a184c7650611212e2e792b88077037cb7d833520ee00ea0acc15900512116b35842a906b05cca6048198e7e4814067480f8dae59ea380c6370d721ac4165469f8c7a0782217c3e30d3e10ba376c7010dda1bcc5b248098c6e1cb23fad077098d1de6312846f0c925eaa112c62508e608922dac01f0ef111a623485b506f62dba234c4690fea0f2c5a247f58b6a2dbc234801f033e1fd45848e43004e) (ReplayFast.packedGroup 6 0x248cad8892e86771bac3bc433784321d7a18fc223063d0b3e296981a844b5e4c876403380660892001c33b00050b267d883e2858b210416442bb8bde007214fc557058908361f889d709460edc2a083490a2107ae0f587390a21073e1408626832b088c44e40f7878a073a078c2550d390366bfa8a6a817339b41674077aa3e39f2035c3c31629005e2918c51002e01dc99d85f915a22b4c06c801718a24cec03b85f915a62b443ae806b0a462a0c05c842b0a52112205cd33b00ee005c2fc8c5115a62b443ae80b900d501de2fc80170b6a148c03b83c50f0217dc95a946b02b610ac2c3979481b317dc44392b502b60f3c96a842a80ef314400b852315f201dc2fb92b502b610aca7f8bdd2a3501de00b8c5115f20224548406b8b6a148c7b385f918a24cec03b80170a4629ec53c83c50bee4ad40ad806a80ef148c7b380170bf229b200bd46b0ae24d0cbbf801680a31544703401798a2148c00f8f6700a20cbc06c82bb002e01dc708833706160f1489680f709f203c45dd40f7978a49ac5de40778a463d9c028859d00ee004c14f40778a46005c15d8c511ece036403b8b0d1602165c3a3819480ef005c15d8c5101b2166c3a380f700ee2eec0cad44911d24bfc2d840f781b20aec29180170e8e166c2ce883518a23d9c088801f01ee1ddca2487591776290c9678bc481ef239c47492a910ce0654b2986c6802f0aec2918f6726760364028832f02222bfc5d289810696167441a829f174601dc27c8dd7002e570c054820d16ee1d1c6288baf0eba166c4c08523287a2e643b4876f0c1e143417f872d079e198c07b450d8b3631445d786bd2ae50a7e34088b3053d0d2e2918f6701b20aec99d8aff1aa22e9a15dc0d90a463d9c99d834b057601449cb875d065e16c4286852982b64da2286c01f187e11240c991ad078e044489a91af024a047471595c31e0d0aee00f85231ece014406c834b272e4cec1978111167e03ac2d88747078e0aec61f8449032644d478391af024a570c7154449803e07142ec85370b3a153cb93866525250aee2918f6726760f1c0ad82bb256a2d021a5c0d9011231442918f67267603640288cb1140a2d244008ca70b461a04459829f1aa232e214fc447053e4ed206cc5231ece0144197933b01b22eb41a585b081b316c462885231ece036499d8cc500a20cbc1a5c30b078a156206cc5231ece4cec028801f0f020d2c2868caf08920364291801f078e3ffa06cc5231ece4cec5a3801f09b2056c06c85288a1b0cbc3a083d50f0216ac51e80eb19121cec7a2434b8f02148c7b3933b06961124871850d0b572d6ca158b388a1b28f408e80eb119a3222224ccaf285631d21a5c7810a463d9c028832f2676007c3a08caf168e13e465285a30d0222cc06c83c7192e32dc99a850d276903662918f6700a2168c34088b300260cbc00f82f501b2039426c84af0b56162c93b928308920d2c36547418b620f5418583c507e244a2294c52919491cee18585b08d8f056c26c45db80de00a219bc0e505ea12bc19b925f059d15b60d1971e80a3148ca3585a30b3a014492f84af09ab3ec42ed44af81ca0bd42674051a6760e7c291933b003e1b1c028946b0bf2168c057859d0e8612bc16a82e909a912be0c9801f078212bc8bb8e1322de046c8dd44d58b4616743a1801f080d0146291933b003e1b1ca3585a30bf216742b8856f0ada0e7c0098741038a155c00786b50e321c1c07f873b00a20b640aa86610a2901461cf80af253605d416c805109aa0f043a1c193015e46b42dd8e1a8e834cec291801f0d8e0e7c2fa87410e3a167a3a0d33b003e1b1c1cf946b0ae2176409487410d6a1abc25e83f1109a253c2b046c781ca1b1a3a0c01f073a3432363c2f506520b3a362c7350ea117961e085ba8bb70fac23e84ce8b774eac9f2459fa19a167c826829d21e9167e141828b210916462c88d591ace0a5c6b045918b220a3c14e8d828b23367c1498d74840308042c88e3902463b2a2c8c11d3091163e8a48fc91dae04646eb458b81c207cc1674565851e42722a8c28f1bd91526147909a8a37146c58e829527a1146e58e8fc305363dda276cdc91b9a086c6e344919d6a0a5c74641fd83fa5074404444f8d261d02206cd7f1b021722016c02d11551026732903505323f4a202c4151fe50f66b1887d087931dc423681be870f09247dc4385878a5c021abcfff1cb60a6c7c14355ae9a176a13cc27903250cf62a48192854b0a9453e4305803e17743e88d8e85732fb4bd38bfe8307060c15c8f4f06ae3d5215cc3551ab9055e0ab83a103ad0a960178a9685473fdc5ab8fd4853f50d4298427982de0e7a131c0b7107909867458f8c84573e0c7ee83572049082636b876284033f2472d81151dad077e009859f106a111c9da943502d6150a0a8c45502a25e640dcc0e90f0a2b3a0a8c19f2f3203a209bc5172ff1020e00f80e9005e020c28384fb150d03b600f8b7f005e2fea074c0e9195613fc56640e98a0e13ec564408380b613fc0e9405b803e2efc0178caa8087037c15c801902ba010c20f82d105aa0d0437182d305ae07d41df80c70606020c1d583a703720804949822b1ee63dfc78c8f8902be3de47c091f31d8a077c0a8868f0c9a20fc218803d00b6217c104882d106220cc3ee885910b61b1407680e907b204dc53e422b82ba)) (q (ReplayFast.packedGroup 6 0x137449586bd0b620f141c297c912361a940ff4259a68224520bbc91502ee4fe44874177815a5f4c45293511146487445088ff0b2a05d44978915121610c4219843504b2039c26b95b509e624ac159873f2f7610aca9d93b5089a05dc0b58606856702b421893351282487c2154259815a5f4c4508915015a174429a8433282625043448922836b06d448a4175922a05d4a9e892682eb2454013894709a22454056853508662cdc48785950baa0d2a056c941015a251c499890b02ea034448a417582ea022449340ad82ea24cc218879d002e1d743e789a1015905d64998175124609649a7894684b325049f8892b0b2e54d449c83e7122a175c29a84330eba096448781790ace240c43f94632ea224ba12ccc2304b256ca0bac933086214d421989412a6a24e40ba842b0b1a0acc4a383ef253a1f2448a890f1bfa17d42eb8689125613cc43a8bea856724cc4a081750856163429a8433036a30e448a41b59216172a0bac941121614d421998291846251c487859b1872172c48a41718aee15a40b882b3036a05d41e58464899314dc29e96bc856734c41f14175899a0ad469884cd009605c429b853d1d5a05d40b884cd099207041598d90899b1334264c4c909b25b42264c171099219fc6cc44c9aa3e14dc06b925f0b861c7c26444d98b520ada266c5c30a6e035c92f84cc856705740fa4171848605c47d882b482e3070c12181710565132e83b82b281af035c83b83e2839f188432581ce88d715446d44235846a13921f2cd231b4e0d646c640d783ca14f42b483e508d6012c7d886b10c6e5aec06b446b87ca132c28e851f0b8615cc2b484cd283a011424f86b909b20f2c23544d989b21b246974551852e3622295cd2f09b31364689827d1a1d1366144827f1ae911ae36487d708d50f960f285c301ca133400e82af07ca0adc26c804f09b214ec29b853d0ae615a43da81750a5647e2265c5c30ae615a426384c9093612642a282c2810f021c1448626887f231c0aa8888884b35b41478d8888470dc4aed441d8ede160433043afa83a1fd21c1c639297e4a5a1b2c6f70dd6415c899828320d90cde00c83cb00f20f8a198c3af252d01e62a88078859f038c06b41f994e60f8a06bc0d7005106b66a68d27053a34fa043c5571d3101ee8b9828d1d3100661f1832b059e13cc26a83e308461094244801906660cc419582cf00f6021c19b81ad084a108c1f1869b0eae0d9200cc33306620cac167807b010e0cdc0d6841d084a108c1f180191fe60d940fc8a8907064adc03f8300870742dc9b8852886cb0e0c1f143379812067a043c3e30d5201ec167832b010e13fc2838505066e301cbee8c10866f0f8c2128333065606b416784f31fe603f41b292a7066d07e6195842303f20f8a1b2c1ad06561094211843f07c5021e1f1842506620cac0d682cf00f6108c04383651fe610fe37e838383f24d721b2c7411531021e198832b059e01ecbee8087153613ec54f408787c6109419581ad059e13cc7f98087066f4d741f58e330939021e1f1833301fa0cac953407b859e0cac1988333084a0f8c3e48087066e1aa427992b5085601ec2e78aa3154a5c8c2c6878106ca1e4c37584ca866f0ccc04383e30d521d6419980870f920b3c0d6832b083a10941f183830a0a13cc95a868b066e10fc6068c0518165bbc2d292590b1a1e042e787450d3a0d9221fcff326ba277c21f43378a0a13fc27992b5198e33346018ccf0b9e0cda3acc2cf09e610744434383859e13cca3f43378cd616343a2836480f74ad421583e300f619ac3a283830ee901ee2f885a30b4a1a2c03d8337015e385a3a0c5010a0a2a7a39cc59f05ae421a231c463021613aa167c32b08460f8c167873903f318f40fc4739859e10942118211059e0ccc1f187390e771a6c0f04739859e108c1f18a8909861b6a0fcc6c703f11bf6195833307c603f498946db9f663ffc1418f82859f1b6c16740878bc21f2404346db8656108c1f186cb8dfe3ec40e346c7809e012c0e3461b9f06408414e8ffe8bb715dc2b9853d0bb513bec1a85c889133dec7f9829d1fd10b3e212830307c63dec167829d1fe50b268b79187053a4202047c08f0db508e6847823905160a748284239a2120a0c85142139bca0a2c6f841ad884606b416883e322aa0b441f182c90fdd06b6212832b0472277c211933f0472012420e82d10656277c0d68333084a108c2778213076a0ee43c696c5068e083494a87cd258e05d211cc2d10656108c1f18a890d8e071a0d6c2d10656109421183e3035a08e454484890d9508e621281ad011e079c211861a842318e499341ad884a0b4421183e3065608e40d686c71512079c06b8519042213ba11cce3304722a2236dc61b03851b2e1f58e332abd1b1e31e804f03f10b2619582c88d3b1fa43348b1317de4c1460644a7894e4efa313d04d1cfe0a6c877460f803e064cb368605212516ae2ad85f689b7136c848402b9d463a9471d8e9d1b6a00ac74f44a7894e3a8c14d90848b0f0a2c75145579cfe0a0c735443f91525d9c25486db087d15461c98551052a0a3c13e8f752a3e39322a8cfa705120a0c727951f1eed14b67d481f700224a62294cdcb0506371a207c3d3081e2174432930d265a4c3c98545238b2a53ecbe9450da00e40d414e8f8c89f31d9c8f286fc88932b04207434b922a) (q (ReplayFast.packedGroup 6 0x1c747c6405b865e0ccc194807500763ee41f586b900b6061c0178335029e033c07d800700e6219499697ff23de5ecc5d940fb805e2a445e694a300e5033e199832f00ea12941cf407586520cbc0fa847d0d661bfc7dc86b9030e007c199802d05a60b441d38961070235dc03a814f0fa241a48be836922c501d60c3832f06521acc35c8fb908fa07d401682d112c20eac16981f70dfe00bc0dd87bd019e15bca5b405b830e0ca40f7802f003e0cd4199832f00ea074c02d8bd3007603ec5838f7b1f724ac207dc075003e00bc02d8bd30daa03ec9028df70c7e1d441fc878681f7007c017807500b62f4c3c58bd10daa5c5c5ce8761077e0c0c5e387490b1a397202dc333005e007c03a833503a6061c19481ef00260efc181807310be218441f92e726a2008c5e3846100b603ec583815f1642539a07dc01f240a52f439f8bb501f62f4203ac335037601d400f800715e501d6199832f03a206441cf832f0652061c0e581d100ea07bc1fb8bdd03ae0f4c83f8fb91c29075e1fb8013003e4b442978c8a83a312940e5801f077e0c0cc0b8bdd1669072e0dd801f039612945b541cb97ba007c0e581bb1929072e009801f07ee06eca88852f19f5061e00f83bf06660cbc181818701da129458b81cb183a1b543c5971718362fc43a3859b244d072e00f8187065e0ccc07683bf0606605c5ee8bf0830f072c16f81d1264207440e582db066a0ccc19781d7000e2a9401d90bd030e1c4a0ebc32f0396074408683292ca64c54bff91ef302613cc27e8c0303be303a0e8c1cb01ce00bc1df833506520ccc1978303054a074457d85950822218c4328805265a553c2f58b7909fa5f745bd41d1805e07fa0e5c02f066a0ca419781cb03a2001c0ec81d715f607fe19091ef2ffe2df4a5e8b7883af0cbc19a81cb03a2001c0ec802f077e0c0c2ca841110ca4cb42f584fd285a2dea0e8c32f005e075c3a981d10b2a164c58d41d7865e2e1436a878b2e2e2dd4bd38b8283a30c0c1df975b0821072e0e583f7005e0cbc1fc8b8483970f3c1df8303247500ee36a88f0805b35a401d892d005a072c40b8aaf03a239fc1458e9883a30a3415090ee839700b40e5892d1ad207440eb828d216a0b6c05a8eec83af39dc73f822f0d661bfc7538e450c460b6c43582dd1c76496c2278ea483a300b490981cb925a35a40e5828d054243c426590ee839724b46b48e9d1cfe132c145807a805b24b46b490f51d460a248b98aaf0996205c8c084730c4a072c8cb9249045e00b486241cb851245cc26591810c4a1cfc0e586ff1ec60f34311852d10d60d9c415925b040e431416d82dd1df6113c8ca41cb88e6086411790c50c96072c33a87490d6d072e45c886d0e6506d6169920c82ef0b5c6164175a25638148979213217503662d5837c815b03645368a79015a29ec48688d30bce100c535852f03ae1d8421585830b9e1d1492b815b0bee58c206cc0ad14f60364b3e8a7481b30f8c1e380ad14f60fb41f194cd079611a453c86a901b210acb61874514ce5cbc3ca40d98d5202b453d878b0bba288c0e184a9096e12f453884fb235502b61f183c707c602b43548469002e29d45f48a78815b02b406c8a7111de4c3453c944f0d7a5e44bb38a7481b302b447c932d11de4c3406c8a7512de29e206cc781002e11a4a2e8a78815b1e543a38a7880471d34425402180ba00a2004c02100120f0c00d80ef25e22a3a010c02101b21e04003930711d610aa010d1670013006c53c400780422f7400e8009000e0f2c00e802f004500861e58007004200740e88ac28043001c010801d004707445684021800e008c1df874b0041008e01180ad000e006c0ba9167151d05d600383bf01de008c2e692ef015a4d045404023815a0f2c00383bf1506459c99080ef15720f3c01140ad800e0efc07780ad2f8103be39f874d083102b647a889f000e0f2c0178ad10b2659c2010c00714f2006c5364009800e07445474007800e10ac00f83cb159a074c5108bdd157d001e00f800714ea0f2c56681d317ba2afc1e9850b15e1001e1e5816f0b420dac0e940059282002449380050796001c1c783dd26f600642144007815a00842158007128e164c0ba8433124605f41eb85b311ba5d22010c009124e41ec0024009801205d2003c175000e249c004c0891281001e05683e3000a10c483d842b23765334bdd8eb1127100160028923015a243c2ca85d10a6a10cc41488a10d122502002c175000a249c01780ad121e0cfc0e04005800a251c056890f0b2a0f8c41488a325ce533c49c89410e8e5e2a002c0ad121e06d4497802101ce0014a1692111272263c4954005921e06d40038005004203bc3fd88370ffa2124073892f02ea02b46ad89230ba217f42fd80090a6a10d445088a3068a09b41f885cd0f0216f40e587a90d7a266c7ec83b31f5d00860ba80ad0a6a10cc01081ff02f216542e887df112e241c45087a30b5a558a010c175015a16542e88535086605dc01041b582ea05e405685950866174429a81b5112e07fe3ae8940836b02b42ca88a1036a17ac27a892a836b05d40bc80ad0b2a242c40588a123de17ac50f842a82ef05e492388970f425f520bac0ad0a6a10cc21a891502ea24bc0da89270b9a05dc4a38781114e24e412c890f0b2a5f4c2ea88a1114622b449188ff25ce219ca0980e72b6a) (ReplayFast.packedGroup 6 0x15d492c838105aa50b40f48017066606c4047815b07660f04a9c808703de0b2439c81871dc5021e199832f010d02060f181f7030a00b4197833505a207fc888876d0102129416a942d002e0ccc9ae8b8318422ffc5518c1b302230520e8c1f7005a07440ffc1a70381021e5fc80871ac62fea0e8c1e303ee0614888876d002e00b419981d083c707dc0d98df7010200ac0c986448367075c16b81b300e617743c597f90aea4a4a0d9c2d70102075c2608729002e0ccc85f87d081030ca4197833505a60b4416b82d503ee00b439187250366123c0f1808083671b8c6fb84c71f6e48f40d99097237e46c478491bd219e07bc8f141f7805a0ca40fb850d03ae07fc103821305a21c640fb84c504b340748178de124263e92109c1e9005a0cd4199832f0bc61ad402f839f01fd081e38381ff03ae0cbc1038d9d256e0fc4180420783ae131438f8719005a07dc80383290a52127419a832906660cbc2f241ff805a07dc194802b00e61b540da86b50fdd07de19980f1065e0ca4016871d073e167a078c333002e07a407887d0835b1c743f740f18e3a00b419487ef035a0b4c2ee87230e3a1c440eb802d03821e2c1db80f1217e4a4ca72864483bf389c109829d0506380a0ebc02d038507463e8917880e701cc19783291f6201cc1978329005a1bfc0e24177872e072a039c02b0d6a01cc0158605005a05dc0e5c43f069905de016832902ee1c9c6168727005618fc319802d066a0ca419786e305aa0b44021851f280602ba0bbc02b0c66005c016832906661f440bb872882bf0f14568407b89a6481a039c333065e0e5a015c329065e07dc015872700f600cc039402b82be0b5c015813783d209dc09b402b80563d9c19987d1006601ec0168329088a0cbc84a415f80f600cc0168329065e07dc00740f187f2150409b407b805601ec3938f6701e21c4401983f9086e1a8c09b40f180f60ccc3e8407b865200cc19787ab005a30b416b82d105aa0b4c0f4802b066a0ccc37195c104ee01ec39281cb009a50b425d815f237a368c8d891bf212e3c248678da50d1e134c2b08d2b22f203c4716415f985a07a40e8829d216242947748d6f02bd07466d591df1e2a47440afc56109a619dc1e2815e80fb074403e90af1c6a477c78a90d5238a474408d847109a60874711407d853a427c8528ee900fa37d20e8d1bd2362469c784807d1c59072e6fb9561076e48f40d9839722f106ce0d9829d0f2242ca0d9d0af06ba478203dc03306520cbc3d5802d185a0b5c01583330e5213046fb8397032645e4bd696108087010c03d829d1c6a3c5486a91db135e471203dd1b9234e433c9098e2c808742ac84f9047242637d2019c333065e0e5c01683290e3a0f1c8bc402b805a0ccc197839d00661c748bc8329065e0ccc1ce80430f5600ac019807b0e3a43e4141908a80f70ca419787ab0e3e1c7437182d505a213148c1918b1dfe43248c98e712115010e019871f0e0e1c74015802d066a0ca4199832f22f2010c16a942d23163aa48cd8eff022e134c1e28ac88087010c1f587b3093a17946da82891bfd00ce015802d06520cbc371807b05aa0b440d984a707d61ecc01981cb218245c4709921322d900ce75190c51df6463470c9181022600ca0e5c2a11b6a39dc75092131d3906ce1978329005a1eac244402b805a0ca419787230e321c34392807b05aa00ac3d597ae8057129c1f587b300564664150917880f7167c3d5807b036643d41508e7e83670a242c3407b80f643ba0c3c4d302bf03ec564414f805a30b41944087866a0ccc1978bfb152e13f42818bf727d62fd2039c02d088a0ca202dc7d10889010e04393c8805b016c021801f06520ccc1978073005a07bc5fd8bff180215345fc402d805a0ccc02d801f0fa23e3207dcf41019f140cbe24073865e0ccc194804300b600b4039801f077e1f4484581ef17f62ffc5f48c0080e70ccc197839f240a0cbc199839f072e01cc6fb863f02de0fc497494bf077901ce1978333073e05bc16882d3065e0ccc1cf85a12af20e9c39a8072805b0ca4199832f005a033c2a985a1073d033e01680cf06520cbc199804300b6007c0fa847d0d660fac37180fb235a1f448e38ebf0fb6478207dc01f235a1f4488a40cf86520cbc37f8fb906660b4c16883a700e615bc9dd839e800f001c5694073872e0f841cf402d86520cbc0fa847d1f720fac35c802d05a23fc47f68f952426374202dc043066a0ca4199832f0076016c039856f0b0615fc06786b907d63ee437f81f5093e06cc2dd8db4819f0ccc19480cf03de0cbc01d8f7a819f1b54199878b2e2e010c00f832f019d016e36a832906661e2cb8b832f0086007c02d81ef019d016e02d80c706520ccc3c5832f00761b54021833507f25fe4906856f0b0615fc38e872301f65fe43b3856f07f25c5c0a782d51dc5053e1de91e52af2064c8d6831880b71b5419483330f165c5c197803b0086007c19a83f92ff248342b785830afe1c9c38e8723019e07bc02d80fb87d63ee437f814f093e06cc3a140cf85722fea02dc0c71ad2421c840908505a203ea021c32906660cbc0c381ef00b6010c06786d500760fe49068e6b210e1c9c38e90811ad2421416a82d11dc603ee246903c819f016c0c3832903de3e341998075803e1f42039c6d52ff1010e02d8329030e07bc0de80431f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c07ad4c30326040c06f880d01e9040e39f9205029d033e00f87d117ca033a080c1850a6e05bc6fb8be10b42530ca189665072206bc0318480819f040c00f87d10fae04b429f81930e9a004c00f83bf0f1604cc5d48bad17321d84b458c2510e25db446f815b0d4a13cc90e8101037e1e6c36985b900464e1406741338f1600742e7874d0a66007c1df85d7026627dc65e8c710b1a1d84b37817d2a5e21c44d088dd11be1b4c0b286ab0d4e225c9738cab08ae116423f8796826700743a6813302a2037c293880d09aa05141cb96ac82a316243c585cf0e9a0efc01193f708ba22844d986d3195d04ce2c485cf0e9a0efc049802327ee5e9c5ed921f114210f44d9876518d904b62ee801f0f1604b40998cb72f4e04cc637412d826632ca081c01f27f21f4207ac3971fed03ce81683591fbd03c67ea84131e45027e909901a8137093c03e403bafde16bc5064011803a03c404f809b0bfe00440de8ae70796007c3e8803b0fad03c604d85ff037a0f2c008801f26b238bc0a883050fa21f5c1c187092e661e1c27481cd0731027e04d85ff037a0f2c0088ae7013e057412880f3277203d204fc09b0bfe00440de8ae70796004c00f818302061a941498d1f1a421f443eb920b0e12027c09680f08207026c2ff8011037a2b9c1e58013003e0c143e887d724161c2438a809f025a0f94078c397073219e490281b7029e0e8c873409b802203c404a86b907921dcc04d81031ad60a641e687150d9103c61e580f10e2a19fa078c0f1058a05461e5815281e30f2c00f80f102a20f2c00f87d10fae1c2409b803b8cfa00ea0a8c3cb0022007c16389f107b100461e59287003e01d400e8151074e0e84bc187d70e421c2438a9733297215bc3b3962d23ca0044abc81fd0672439c1cc82252375054600e811102a2057404a8075250e19fc3848715074e0e84b99812d21ce52e41cc84f9029d057639182510681054600e8151250e00740a983a70331054e00f978282a318dc97186b90d621b020a7c819005e46b207fc5170f85026e04d8e4481eb00643be40f38e465d12078c02b0fad03061d38a7281373a9c1ac8e96812b092c35d408186e208c4296406580260cf413c809b01020e640c9853702e605ac3048065010e0dec23687c7012a02e2032c20b07fe1db42ee96430daa19ec07a8064813709e412183230056021cb5b85ef087602041cc80958eda064c29b85dd0f1654e495a9630811f18e428b85ef07f20d52043c08107960e7c1cc820b010e4a0c0c9801f02e6023cb3a89eb1d0e1cdcba987d104b1023e1e580810732064c0b981bd073e082c043802b0026023c00e86392af628c4362809504ea06241c5408f8796007c0408399037a0e7c10c80870056064c29f928300260b1433683a704e214c40c787d1011d021eb5b82bb037a021c1f1841f079219b2043c1bd2d6e0aec04092830326007c3eb839f02e6021c53282190fae14fc047d01d01363e32043c39904161f5c4f58e8704b102060c992831bed01f6015834080e706f40ae406f83ca07a409440659e06030417c402d982e32b42828c9c80472ae4011800700ce02b40bd8ad10ec2001c5688067015a166c3a3877711be005c9738acf2f16434c30c4023959a2ae4bd38ad0800f008c2158007260e00b2011c065159a16248f788a5113e228c9738ad32ab2008c7a88ad080cb005c216802d815a2b445698007124a00b40e081c30abe156a016cad115060194567802d0f9e37f45638df30cd2165c569875d00e601bc55c97370ef501ce569875d26c22b32037cad30cd2165c3ae8c23015a05e43bd88dd11ce593495483cf2afe056c307972680cb02b4541817915a6005c5b98acc8087010c0a99382809b5a1c05640438f160fec9c1806503b100b65668acf0fae00b439f8043085617342c9807323dd010e016873f0fae2b3c56685cd008605bc03e804d1571010e016873f0fae2b3c566804300de2ae403ed363000e0702037c5cd009b1d84b6393b5158d010e056873f159a1734021402d809a10ac902802c809b1f5c3a38daf1b5a2b3c56685cd0b2601340ad807300de0dca039c8a501e6227c569936327ea2ae2037cdad159e03a422a81512422186495682ed05c61e2c88a915b000e09f48e0404d959a358c99480e915a612a4a21402d8e8e2b342e680ad0b3600b4021c15b2d0100b65678acd133a155422a8ac7087a1fb42f5402b805600b4194832f0d9500ce1ce8fe880630fe4b62402b865200b402181ad009a00ac38f87070e32010c0eb802d0652131488783c71e4e38b484b91bf234e46c4018833a805701340168333065e00cc01586050c7205da019c04d006600b410881f700260614019802d01fd00ce0eb832f256e0134383804303ee00b40d380331e4a0dbc1b88300806700cc026c14f008707dc0c881d7005a0cd4194832f03d20b5c16a82d1017a020404380430e461c940da8073030a01f4026806f0a325efc014406fac6a01bc329983e8087021c04081d705a20b5416b802d06521b8c07887290982010a043c1f703ae0b5c38e81b500e6061438c808105a20b5401680bd03d21ad4071820d0bb61dbc4b88661076615e494b408185a20b4c16b81f7005a020438c86b5006608340ff841c810302040e881e303ee0614194802d03ae0cd416982d1036637dc0ff91110af6) (ReplayFast.packedGroup 6 0x31e6928171051a02dc7b880cb0c7a3db438f87988177007404380110582062a057c01d015e02ec0de82c1028902ee057809f003a021c0088f4d03da3d5a057c09f003a021c00880af037a3d3420d8f56813f02ec0c9941902b6004404f951f04c102ee0ad801d002202ec2aa907704c102ee29b815b003a021c00894190176153c2b58383031502ee00e87710a6e0f2c31f9269297e0c1494940838022020c7fc409f810e00440c583e28107027caba808307c6107c05d4083813e020c09d9575010a02ee0438011016b3ef405a8f8c8107020c078839e816b09ec7e94021808202ec0104083813e031caba80b50022020c0ab8f5c810703c41cb81a50356027caba8041016a00447c68f5d1aa635541b883750f723e942c280ab08ce121c22d8485205e57348138ee1010608da078c09f2aea021c008824f1f7a3f4c7c6827b0039031e00880b5013e55d4130409f813e004473240af810e004405740b5810e00440d381bd016a0e7c1f1841f070e13da05ac0870022093c12480af89ee007204fc09f018e021c00882850039027e55780c7008a027c00e4055863a015204fd41d0289021e137809f015e00440438ff8815f027c1e483a7015d027e09982ab013e004416081bd0dfe1dcc07880b502c103c683b8011070e08c412c409f82660aac83b83a7037e07d42ff80f1070e08c404f40b5855641dc0088aaf05aa464c8c191991dfe3aa405a8e1c828b0044204413380220e9c166404f809e3a1a00fc01f04ad03ee06e8531038101de31c873a803f0df41f180770d62006407d801f0a1903ee00c84c30be901de00c801f00ee0f8c0e18fb1065610ba03bc13301f618e496380192b82007c03b413381f618e400f950681f70064099958d0326191400b80fa826717d4260837c81f70064ac68dfd003e1cf434540af80223d72054c2490f6500be00881c1003200bc03e824f05a602a438e95d71a76130c00c801101da47ac41787d28153004400c802f00fa093c1228488805f004405781332bf200542a28011015e04cc02080fb27e200bc2a380a881f7006400880fb05d6142425b83f90c5904ce25e83b12a3e04b6a6b85c91a4e34cc1478d3e815f010405e81e90032004405780a900524fc40aa939d0fa102be02e806300c2004417f8277015e12f4261870309d603f437085dd0f1611942e440af815e004400a40af8b520044afc80fb015e00bc2a340fb826634ca057c01100ba018417f80af0492101c0488019025a04e436a942d000e03ec8108fc9052e3ffa09cc0190fad04b6a9c870f0f161f4a057cfb9015e4fc400c8011002a535c25e8703013234cc27740f3852a36e2060c297054236ca040c0810dea2382040d1a90de644b2017d2b509821dfa00cc01100320f7c21380c101e60f8c09685c7076e00bc040878320ee0e1c7c88fcb1f8e484c6e6412d8032030469a83371a6654dc0088fc30b920ecc7df812d069e3dda096c3e308da0d4c7e840c1aa6e03cc00c83e300220304236802f002a0f7c2618665076d0306079812d0032004409c80c12a3e541a09cc3df084e0f8c00a90770dfe17fc1188139052e509209cd0292032376c9098f9e8267353414b8d3e825b03cc00c83e3002204b4017801507be130c1db86652a0d04b600c83e300220e1cb0740f581ea04b414a82891f4d04b689f8fc281eb41d472740f38022070a067c0cf20063f3414a8e5e819f033c150868c819f3f0c14c8e54818300bca8f802f07c616a400881c4805f006400883e3005e55ec00a402f805e03040089517002205540e0402f805e004429b8337019e4cbc2b581c301db0ecc94b40cf87c614dc00c8011098a12e4685944a818300440e1802f00320f8c008833707be0ecc06094d7252d030600c801112be5f8a03bd519038100be00883e309e200640088129075a109a008c3cb018200bc0998011079203c41d38077037d030e022941c8023030415582bf026604b4008801f0fae1f4436a879d1f82394c7f88fab04c63fd204fc09f1e5a3c6c6e192131e51027e07980c306b23e8c04f8dde8187373c7c992131fb500be06082c1005e04b406182311fe6033c15581bd0829033e060812d058200740de8e928187007c3e8812d01820b0406181bd019e007c03a84048187030406784c9058200bc09680f50022007c155867f0fa2177436a82f905f61cb41ff87b10732172412f80c309c204e4ae140c1803a04b407680c10267033c00f80750fa103b600f87d1025a06f451882f70d360e9c00980ed011e0a8a076c0cf003e01d65f28398805f04b4067801300ea1774099802f0a6e03b4341801d037a28c493683a7011e0e7c15140ed8dfe0072017c0cf01ea04cc03a812d002200740de86ff0cda1a9401782272aba10844d283a8805f0efc07687ff16fa00bc5fc4133825a06fc0a2813301c90516067839e826706f47d880c186c20604abd80c0825b00ac33f41038d22065207ac01f0fa206ec33f40e9837203a40cf40cf803e1f449fc801f019e1f440178103025a2f4407a81d3003a0c2c0b48b9d2c6215bc3b3813302b605bca978bc68267007c0178bd1077e55e44688bc681eb007c3e887d701ea5ccc00f8be30fa104b6067812d003e5d1a096c01f0fa21f5c096802f003a04cc5d08363150104ce3c5801d005e040c36980f9151e200c5e1412d803e)) (q (ReplayFast.packedGroup 6 0x283c298977907ba1822216c50b169d025e09a80430832006c50d8a1d012e2d52214c745085235445aa44298b26173496244278036335a212d65304dd10668b39321079e0cac20c8cd108435abc66e4419a6420f3c19584190842238c66b4421aa5e107e0ad81688833238c6414135a7f2010c09a85e70831106e00c87d7030d10663ce8c7d166627744ec80978786025a09ac01906ce0e64024c3c30409010e00c84190836010c20a8bb300922eec3a2825728ea30cc5cd85cf07ea0cb41e181630686213a024c017117a1afc5db4043803210542fb815b00860124a978cd7002e1f3c66981351cc210aa024c04926fa31ea024c5f702b6549c5ee8c82808717dc1be80490bce107c4ed8042883f17dc0ad837d009254bc50580428837006412b9475169a2c043a285f702b6549c2288b55243a179c46f93f51665106600c859d0836095c58080170be610643e7441d802e1f3a20dc0192e3210640b4815b0bf20f8c2b68a848833167429b85d906fa17cc95a80132a721ec42d5441594121064664841b199e10540688bb0883700643ce84191992005c3e78ccd0bee056cac69527198d106620a8bb1111a333420a8bb10832331c3a280f918f2459c96d8b4a883300646668593193a2b5441488ad10ce0cac5a596530e8e164c41488a526a2227ca30815b0c31105600c8c9d01123332209c0f706f5071e38a8717038d101e02080450171101617a80e501710c161b89289042d071e18281c108e2071a0fdc3b903f5040e8198fbb1fa23e8c081902c872b0f0c7a341b580320e520d9c1b5036604ea1f7c0190fa20fb61e1818685b7023c0d641bb90a21cea0d6c3ed035a06ec16d41ad835a5b5a1f6c1bd035a455a1f3c9df015d0f9623582b887c3362c15f82971b5500460088e208103004404040f5802203d2067c011019d03ee00880fa87bf004429543dd80222c3a037c01100dd0d960088364839700440e543d9802216420bac01102e9016e008805a87af004456b4031802200c2019c01100650f36008861a86af00441ab43cb8022146a1e4c0110b15077e00881de877f004424443bd802211021ddc01109b508e600882388773004436343b780221bea1dac0110e010ece00893f2875b00443c740dd802203721d5c011087102c600880b0875300449ce40db8022036a1d3c01123650e960088b0487470044b6243a180221efa1cec0111e790e6e0088540872700446e04391802244821c7c0111c790e2e008862e870700444fa4381802222da1bac01127a50dce008931686d700447db436980221e221b1c011264d0d8600896ce86b300443ec42cb80220b2a1aac0111abd0d360088826869700441cd434580222ba21a0c01130490cfe00895f48173004405c433d802216da19dc011080d0ce600889d6818b004406243378022545a19ac0111ac90cce00894d6865f0044870429f80220a7a196c01123d50cae00893068653004428a4323802239e2190c011235d0c7e0088da0863b00447804319802245b2182c011234d0c0600890fa85f7004489542f980223ff217bc01122650b8e0088e2885bf00448ba42db8022425a169c0112119003e008800e859300447be42c7802237aa162c01122510b060088d9a857f00446d242bb802234fa15cc0111b450ace0088d40838700440e142ab80220eda152c0111c3d0a8600891a885270044712428b802244ba141c011236d09ee008917084f3004489a4271802245da136c0112009098e00890ba84c3004489642598022432a11bc0111b6d08c60088e54844b00447cb421380224302108c0111bf108360088fc2841700446e94207802245ba102c0111fd107fe0088e0483fb004478241f780220eea0fac011076907be00890fc83db00447d641eb802243fa0f1c01121b507660088e0083af004476841d3802244720e8c0111c250736008916a838f00448d841c5802245e20e0c0111c5906f6008913683770a4c09d4019803206e6008832c836f030470641b5802206d43d68eaa836b0a8424841b3a2860a5475a41af8d5204ea0d6c2970749066600883b8831f00447ff418b80221b6a094c011053e130c0944079802201e20c3c011200d060e0088a8882ef00440e3408f80220bd481d8d15097a35f404786b50d5e07a42618182811f004417a903b1a2a35f40bb80ed011d060eac1856082ef00442128da2811f004423e9169011e3d7a0b8c11d063d05a600881c082cb1a3c32686ad115e1b0a07fc67d0a9603fa0b0c011207d057628c94a882af00643e741538f02486a0a8c24300fa0ad2000c6250001053e27282ac828b18cc0f5413b8022400a099c011282d04ae00888fc81e3004405c87152075023e008846d01e2023c00c903a811f004423680f1053e40ec095869b0bde005c04787d0825b004429d86fb03d21a6c28840f1802211b40788d570df649b4096801108da03c437d8d570c7212f42e4873700261442096c60d252903c631c84bd25ba004423682050259032e00887d31a29031e5cd8871176502ee0089000815f00441c9409f802218cc10281eb076d021e0088d70810700442864015802200ac00a40738022005200ec7ef0023021c008801d00e6020c0de82848107004404f8f3280e702bc04f801d0106021c00890770d7202ec7a68dc51ed63dbc31280c71c8e07d4a8f80731ee1) (q (ReplayFast.packedGroup 6 0x2bc457a83ad0322048c01d8ae309f604d446280e71142504cbfe8a8e807708240c8812315f20eb401d809707aa043454740978322082401d812315e2165457a893f075a56c4083810b151e40547fc817924064f14af9836f06f2056c186809702b104360738af115ea4d8c57c810d026b13ec3f18432821b0434571412381f23fe201dcaf515e2048c05684351142214c21b8ac3026a0fdc547803b07f22be209ac0ad02f60eb457885950872009c57c840f0a260c3409a4439875a2a3c1e89014886f0eb41f89373151e40541ea936315f1048e27d850102462b8a21ac98f118a006c27d921115c510ce45088c48247484400d411785ea055a04dce410136045c0918ef481371c1478840198032026a0a8c01902a1032e00c80ca80eb006403a415f8032057a016c0190059016e00c805a800f006400340238032008a019c01900650fa600c83e88863006437c40e9803203a204cc019013110be00c89fe885b00645f3442980321f02213c019105d0d8600c8360884b00645f2442180324a3a034c01900d1107600c9740882b0064b1844138032579a202c0192bad0e5e00c839687bb00644fe43db80322fea1e4c019134501f600c807c875b0064568439f80322ae21ccc019152d0e2600c8ace86830064656433980322fda188c0191955095e00c839e841300643ea41e180322eaa0edc0191981072600c8cb48257006466140f980320e6207bc02b002a1012075d07700e5023e38a808e81c300643e84015a0ee070c26280148143028400d40c7893a006a052c0a50035024e9f8801a80db006420e4067895252c400d40658032005c417404387661c6c008401b8036082403381db0622019c00d820903b60f24033801b0f1601b410483c503920c2c3698415275255c200dc06519be006c10480930085006e032801b19c2024c0138bb681270224104406780ca006c00b8ce10f16024c0338415255a15d4bbb40938032005c032801b19c230a45db809319bd019e104801700ca006c670806708d201b46148bb715b203e407580c7257e5f52063c01700ca0824036801b19c230a45db80eb19be1e2c1e881971baa5c5a036c0e10412031c036837b07b9031e032801b018d0386032801b002e031e1bd8ce080db019400d820900da0f3c1fd8ce1002e07241e180c716aa0cac98c8cd6818f08241ca81c880db019400d8209067203641d6878b19c2076c671406580da01941bd409781c205da032c0f702562ee410480f700da1e2c03280970d520f1436680c6825704ac03640f78032019407b81e11576024c64041e1841201b40b9c3d102fa104a07bc06d04120c5c07b83d12f9e21749238dbd2a3a17a420a40f780ca08240448c8080db0f8c00c86e304120f14354813b06c200641be84c3105d0196032801b041201b45dd808919c501b603681c900ca006c104926707b62b72036c0190412019400d86e304ae2f745aa8bbb02f217e456e831700da03dc1e286a9079e04ec1a085ef03c24b1c9728cd680db006c5dd8179041218640ad83c3279e166c671406584120194044820900ca5b04021406580ca179c5dc4065803210840338b5302f2285c3b685dd0f165ccc1fa82ab06924b9466a85370b3a424c51180c502e614c40c4858500da19641c480650c29108600c86e30fae4d8a20cc17d07a203da00dc01900361e7410487cf07d9006e3ce8209002e006a0d7c0e5098606ba104c019041207242108ca7083227b40e181690ab60f3c4718ca4884300646528019083208240e497a70bce31aa20cc0190412072421084250b9a1e2c20c8ac717461b4c0b484150f16603c61d83cf0eda1d9c8f282aa884b006420c82090392328cbe187d707c6070c3549027098640d2210c3e3003208243e883c7030d106600c8ba301263292104c20908321b7c333857f2eed106600c8017041210643e7942e88331af400c8ca70412143c00b8ca50f9e514c45e8c9e8413006420c8209194e329400b8257167a328c3548d51078e327c09d859d0f8d106600c820906f6329a104c0190bf22b1c1048ba3082a005c0168ca30d7e206cbd28881120a51bc6524209803227b40ea41db8032022402184190fa20f740e4934107ee00ac08686d7041210a419c81db096209bc213857129f20b6a20cc0190112010cb18857f298d0f761ee801b8622006c0e443dd862202245dd43118392338c1888bb907920f542569811082a0f744509801103e4aec07386bd19024e9c3d243dd942e47bc2308cd4879304cc56d43118032338c0e483c306222d4c3e883c9073e07121e4c74b19020fcc9338adb07ba0d1c0c68595142e054cbe986a5115a219c01586072ca60f221eec1f52fa622b4433842486230724195932119aa0f3c98c41c9803232840e48bb50112336a0e4c0190622072466d8ca1004e010a188c0190392336c650831118fa56c402143118032337465083d319ba0c442168cda8623336c1888bb506564c849fc8cd1079e1082188c01919b60224650413586860e82082d14706ba419a080c30d06f503e6185830d15b1025e5dc80438086025c0808bb300321d145da801b177603e45f28b9a8203025c0218bb502022c04be988a5062205a2080c01b1776481439f80f902022e6a04bc043026a106404b8b4f19ba10b41e783d318fa4dcc082810907ba354466843dd831a) (ReplayFast.packedGroup 6 0x20ac423879f04064bcc18d40bf80061c6c39380ce816307fc14c8236805f0844131811f0645000e005802b005e02c400a800305ea3d4c16540b18016005404240ad8c420652017c02b000a00bc00583932a3e04ec3718015055a02b4058828b04c6098478b81e28163049412c82a1039e07ba056c1ff04220a4c0e781d8805f00ac00283bd0726096c017872d05da07e204cc0990415027e76683531dbd02666e783531bbd025e0a48201000902460a184e3000901d60d382568087037c072807d01320832017c0df00860014106802f0416130c1c0402f81be010c1068005005e1c5403a81d7023a5b740c740758e2a01041f496b2805f277c16480df0086083400280bb006601d4233802f03ce07a41e4822503da0c5c2494075898a006c2618026805f037c2628043041a03940208043013201a438d80bd005e02c40b3857c80d30f9c04340658a2e0382026c47305f5010e03e82bc80670b2411480ba804f063c17c846f0175008e130828b08de0bea008c1c70085002e24e801100350026239801a800f113406e800b01f50016013800700d200140328a80800b001c0328005004600140348a8b02d2056c2914005800e00cc056800500d200245488027158a0f440be804c806701d40564005800a00cc003407580d2007c5458027157e05f400383d1009b0f0c07781008093024400d4027800e00140268007004e0012011c017000a354421580ff000e1d1c0348a8d064e0f0c30c80e502b6068c43088f508221e5418186a504de0b2a003c3e3000e008c2128023000a001c00f83f9015a166c196834306921d1c1e38097009210ac2e7884e80d301a41b38023013e01a49fc80ad02f600143b09389013e4fe41fd825d01b201a4056951100ea10aa04fc06907865fd404f8af32f4e001204fc01706fa109c0d78af680d32f741cf83c3017e2afc0348ac5013e0022034cbdd00d20e7a068c3c306c102fe5ee839f0786248400f80d90bee034405683cf02b64494562409f800a2afc4b788ad10ce0e7c2088303114a227c450930d0b262b14070951b02a6513cb2586a50de61af4331872a80eb177c3c5834d14461a8420a856f296e145a034c0330009015e22d801a809b013400b803302ae563402b404d81122f745454033804e0134019808907862a2c5ee8372809b025c03a403386561f9c8dd819304d9009e03480330786009c0b4897f0b9a056c02640698bc20fba019c5e100660cb40b481552c5a1052019c37b079e0f1498c842b06560dca013c0270e7e00cc215920504ae0812019c749004f00cc04f8027003e4fe41b04027804e02fc01980e9020e03a405f81b5015a027c01380332d96166c1fb81cd07a62bdc1bd8069244d027e01380e9017e00cc04f81b5020e5b2c546885507a2066c1fc81cc813f009c05f803301d2027c083d6cb032d027e00f8027006603a4083809f033e2a2c1e88bde813f009c01980e90b265d2c5468a910cd60c4c1e7809e820f1e741e98bdf033621545464027817e03a454a8027154a041c53e885506122a7c00f80ac820f4d0405f8a9501d2009c55283d3036a0fdc0e6402781d200cc55080bf152a24640838a7d01a24fe40138a9f015a2a6c27d91f725862312083ca9510aa0f4454f801f07f206d40e640bf806603a405f801f26fa02b40838aa114fa4fa4552837b083a0c3412b81d2820f02fc00f937d0066095c13896bf032609ec33580ff151902fe01980e9020e04241b0876d085202fc0c693f9085a504a05fc03301d2041cb6580be82130f3c1fe83ff17be066c57b84171519041e083803304ae04e40e2410781d202248b38a7c8067041c1cb82710066064c320816f25d20602019c033020f562c074801707dd03a600380e92b16008a074c023000e1db41cc83890cd61774083831f04e20a0c12b868b030a007c2d39401090603a4190410787320e2433596bf0175027e36e837b006210741cd80690516027c13c4101a582538420540ff812e01940034097a56a17643c581c3096e288a03ac01f000a10ac6a880ac80cb0224002404982b6058c849842a8077168c00d400580762be4024876d000a007c056801715ea176449f83ad17ba0fd4547832d02f20f0c9728349085614dc84980c502b6157400d859902024f3a024c03b15f22b0c1bd800500762be400b8af5075a30a420c8a8e8077001400b8af5127e0eb401d830d00922b0c46681d5151d0126002937d000a005c57a804915c61afc1d6803b061a3c8454740498f3a00142878064807716d4002c3ad15e2001404b800915f100161d68005032203e4024400580762bd495e8075151e0eb449e800500d501d61d683c300ea00ec57a8af1127e03fc56181070b2a562c1f9941315f2054c352802b04de0e8408482cb068e19ba083c3ad015a00241b68af881ff0eb4578810715f2025e1bd8075875a2bc40af80971586041c57c8075015a0cac215858927f253bc5474075875a2bc40af80971586041c57c803b15ea24fc0c8859502f65f7cbe98a8f114a22b41fd834d26a2219c36a819d070a1044839807115460c0c172839b01fe01d412f41078e96002204bc15f00762bd4ac580e1030d00ee371803b012e2b0c073c13926c5025e04b86e306ce04e409140978dc600ec09c93f9151e2bd41d6936302e62b0a01dcaf915e20eb40048af90412)))) (q (q (ReplayFast.packedGroup 6 0x43e088810e829b0444733407d822201f2002c14d0009052e0a580048147028c002408b81160012050c0a100090216042800482c3149c00240df81be001209ec13d000904c6098800481a7034c002413382660012058c0b10101048e09180ba823304640c740598de6016202ac28100a903d611f839680d301a407a415f84ee032a036c06d01c102ae23380aa82b3119c229415388ce1a2a00dc4990035054624d801a8293122c00d4147888e006a0a1c44b00350506340801a8147028c00d409d813a006a097c4870035042624b801a8117022c00d40e788be006a044c2552db9006603580070bba007c23481790f160cfc00c876d07ea0aac0cc834925ca022467e874f04ea14dc2ce957902561ee4298401980d6001c073819707a204441bd83f9078a04ac18581cd00320b12073c0050bf2023609c83ec800f02340cf80e703c202340cf8bd5003e11a40038197025e04ac0849652825f0dec0354127afa61654ac24007800e02340cf4007800e039e2fc8004811b05042f08138800f001c234812702da061a003c06b0eda2644046801b000e039c30e8bc881cf35445ea4007811a006c0f0899100d6067cbe988a3115a487443389ad2ca6001a046c12700d61db40468bc901ce0332093c3c303c1039e2338111032211e41d340cd81ce01ae066806b024e007c23485cf25ca07c43a68179111e2f5c47a931082570f1400140cd824e03340ab8dfc819b049c2f0819b003e11a40f0806b02f2033400d406b824e01ac0e4859d003e11a40f081790256055c0ed94530eba1d1c4cf815b290d01ae093801f08d204bc0a18a35146601ac67f4143824e167400f84690bc2066c0a1806d1bfa566400d8801144a289c0354143824e050cb2d8d088287167400f84690bc2066c1ea81571bfa566400d880119e504be5e4812702ae5632093c3ef033e049c2ca8829114a227c0958aab03b5049e0cf812f028e050c5eb8bd50d9e049c4714147825e067c0f0812b03b61b3c467412f833e47bc451921d025e076c20f8450825f067c0a18bd7025e2f520a1c19f011234241ea936f2fea0e543f8414187da078209fc6e3027104d631580048103020409d40d7a5fa051c002402d8a8a15cc06b8d2f0a7213ac00d8135061609f401682c0826b17146bc8d7b08de103208dcdcd22620484727403f893a006c08d8135007e382209ac46f08ea381a08dc49d026a006a028c49d0036000c028811b027e11c4705828f1bdd04fe2b2913c80a3127400d8003027e014423a8549007d01460288002827f11bc2398dd6826b45047058471227903060608002825b0a3c7c041239f0a0a3c7e5411ba1420a3c8a041199f060a3c7e440f386aa0cbc23780231d064192060c1b7018203ca086c141048a01f2004c49d0011042e6fe801a821301c446a41078b4e006a065c0870c16185c30986030652032c8f28618820307e434b86990c16180c09695f10b91032e14f86130c16180c30b8629025204040728427019504060fc8087071903ee30592a681e3408481186e91f9103ae20a80bf81c206b2026c209035900fe89d8473228100be106820b045a02ea001c04d005e000c0e1803f13c6002c09f815100fa08bc078404d800600fc0e1802f13c6002c09f815103a100fe001803f05ba000c01f82d7009a1c341ba86310f9501360e1802f0016130c0178003007e0b5c09d81df0776058490982d3050e0c0201fc04d00060b4401f404d809a082c01780be809b000c026807d04a20744001804d007e070c03e825105aa03ac26183be81d703ac002403f84160b24017800301f6002c026807d04a208ec01f40fb8386130c164813b050e07b201fc20706320b7c01f821281e3084c13d9213063102fe17c80bb24260892017c0bf046200bc05f8003009a001416a8382805f00bc09d828d1cd102fe001804d0982001405f82d5041603ae0c7811b03ad02fe0178374809b000c015804c816304ec1a282d704721bc41dd404d8bf2106a017c63b005e02c439d804c816317142e08798809b061c2628003080a41dc1c89278805f00ac0014011893e006a001c01101be02c400184c30021000e001801100e603c411a80eb009a006c05f851d0862061a001c073017e00bc0028011098217fc00140f1802201cc05f802f000a13042ff800302e902fe01780b1800a063c1058125041902b62df83ae805f037c008c0cf01ea004401780ad001618ec39d40ad815a00bc292841a805f004405680b1005e051c176872e8163004438d80150015004634d87570022006c056852101e21a0426a401180221a6c00a875680231a6c0088756815b001405680cf072600bc20d80fb0ab102b61c981ff046e02c4148827f02760b1c0ec86c9005f12fc38b871b005d000e05f8307001602b40e080030e3604ec14081d905ca0e2a056c307001604640c380030e3604ec14081010a3e0b94056801a82030c740fe847301ff147c00d40bf830e04e400580bf01df147400d40e9803e11a2017c51f0766006a001c02f0006130428f801b017f082c05d847305f101360ff804d051502b60f584730601016614080ac805f000c38d813b0e1e1c9c37182cb017e149c002802f01d203ec17b855900b203ba07dc11f046103be458879d01c103a6002838f03fe0a4c171868f0c96188437181650d5a0ba446087e5054a) (q (ReplayFast.packedGroup 6 0x49408e80990042027a005c1fb0022070c4ef83b903ca0acc15d80bb0102063c9378fa9004e002c17c808501aa02cc08e802100023b1a010c0210ce601740ae40118022086401e806906d200bc055821900a900d607890411f9e1bd4818402f802200f401781f925c600d2017c07b002208640a980b900f600bc01a8011000e0c54050813d0432550412b8090805f086405c803500820044318807b007a01a469a8d331f8202247e4802f02121a14328952d01161ee40d280a68117028404581090c2254b406581b4805f02e40088631006a01ec0038219007a00bc28284a102621fe205cc011006a00f4971829e812333bc7fa403580f6001c10c803d00d200bc0088dcb0172373418a8dd1009e370c04889df1b6202dc01a80c90fe6496c43440919b9a01ec0038315043200f40348085059501ee10c802f0022024403d80b91e7e034a03dc07b002200f410c80690e2a0da203dc02f00f62092048c219007a004438587170e420b2c4118de0807b00bc0088219007a02e40a78091019a082c6e68db1052a0abc6ed80d305da377437480070e423782069cdb11b9a4a3400240cd807a0864008802f0172053c04880cd1f2208947258295023e0abc0028f9f05da3e8437480070e423e92066c219002200bc01e80b9029e18dc11080cd01a6033c38b873a81a700f410c8011005e02e40a780cd041a0abc7e68fd30e420c943c896751fa1033608d8004817313b4055c0ab043a08847bb40ab805e137c7c8403d819a00bc1ce821901a6036c01e8f7706b6095c0d38f1e807b086400880d9019a034c24a803d04363e0c06e80070e2a1c2405c8407017a021408e8ec500ba02ac097978501cf12cc08740dd8dde1bd47c495411f0d036e9e18f7a81b30334017882481a703340178f951ee60e7410c8257034e0d6c78d40cd802208640a781c2805f004401792e30432004401780cd002200bc31b865503ce086417282ef10f201a40fa834906d214442e980fa819b3cfc048407ba5c60042017c02f00f63f02065c041030a062405380d280f701ec01e826e80f7004432a821903f218c403d842306e221e402287170d0901ee00881f506ee03d2017c011005e01ec06d80450482032c1b8837703e9032e0088655005e086406580cd01b1036e008802f04321954177887903ea032c1b880cd828a0d8a03dc011005e07e410c86550e2e4a9a022c58f029500f600880730d3600ce0478756805f0044172826f00e601fc019802f048100ce0e18073060e130c0a5402f84de0cf43188072802300bc00881f900e609ba008c011005e01143218227007a08640198069053e01ec1148d291a4e02ce020806103ce021433780a7034e52a40d581a506e25ba203dc02f053e0864034822700220114321806103ce00f46a58d491f6a08f480f807b03ea19bc0aa861880f70ddc17895db20560bbc32386930dde3b6403d8268808b088c10d8f84806700cc15881c2806700bc00883c7006500be06680450166004401e821903860ab401740cd84321bfc0b44045807a004405980cd13d6036c02280dd06a63f7a06ec22306a63e4a059c011007a086402980cd13d602cc06dcfa3044640b2029c37101b6014a059c1c3043200f4008804b24e6180405980db019b0334116884281b718143008304819b3e741108dd88167004401e821900ea108c46d835f008b089411180ba802300f410c820d1f9600448358f91043e3ddc4f580451fa249d43c88fcc802300f410c801106e20e5a008c0111e3e08341a88fbe802300f410c8011044e069c0da8219007a00447bb820d06e20dfa008c6ff00220dc41bb83a080235b7c300926f2502576c0da89110352004201ecfc10432557401e805593be070a01ecff31fe2088c3798f95007a02cc17982f105ce3b3c19d80551f5502ce003816101a100f6aae82191fe22c2c02282231f2a018469d8d3d1fe61bcc3108205052e01bc05380ab020e0334300860d0c8e196c32f80d11fea06140bf81a1029208541398f231fda02cc1658fab007a574c41e802110720bf445d886f079e19c4b578442819b3fc41118f95040a3fcc14b955d019a0ab41728e53022a3b3a066c2191fe2557458582231f2a018402280a70156041c10b8185036201bc06682ca805f03640fa83f125020bbc01795db0cba07dc0da81a503564a2a068c6ed01a100be048802f044e012cb518099045a3f7c1a9902c81b307d41f880f506b10346396800680d712a403540cd82ce146433780bd00fa01e2046c017000d01c617a8006803300ac003c007011a034400c4007800e100c00385e7011a067c003932108d200640cb8523024e056c038812b0c3103161e38002811b03a406285f7011a064419b815501b6001c9be80f8818b064c046c013000e16742fb8133003203641e7815b011a03740b588350a85023618583c1000601c42244019800e2f740ed819707ba001c0ea97a7033d001e003819f0032076c04697a7032d023600380cc80d7015c2754019811a001e00c806b07f2007c1d1832d06f6001c0cb806b01f210bc1e3859d0f8a06ec40a84010749001e00c806b0eda001cbbb8340800f006400381db026a007c2348801007601ac00c83f503b6007c23483dd0eda0cb41a38d51039214dc41a80c5031200a4073922a8223044483040ab822202aa053c111014d) (ReplayFast.packedGroup 6 0xc401b400f801e0b2c123807c800704cc001801d076a07e200ec07d048e0072001c1330a0a13fc283801700fe019c039807d04a6024c00183c5062101ce318808300f6128c03984bd098a04cc282801701c60ca40cc81011b2602b419885450ae60542045c631011500ee01d801a81331b8c34a40378dc600da012c6e3004900b6371802c80231b8c008403d8dc600f2021c6e31bcd00be3718042800f00bc003409781ee001a00ac015000d024616d8006811f023c00340778dc601da045c6e30e7502262578006810f1b8c34f40858dc61f2a041c6e309cd01ee37180fc80eb1b8c3d340738dc61d5a036c6e30d9101a6bfd800680c31b8c3aa405f8dc64a9a02ec6af000d0166384800680ab1c0c00340538daa001a028c6d1000d013e37186e0809b1ad4003404b8cfa001a022c719000d00ae38a8006804f1b8c0ab401f8dc6082200bc3e30386038c01584c30266031402680270bb2005c077850f003e053408882330096001c00f85d900a20112025c05d005615d402586572bbe0ec417f4045861e013c0224051800e0c3c2f68fd2809f1aa46c14027804e012c20a8027098600ac027953901c20f82027c4c3005603841f2404b8aea012a013c02b098603140268387004e466489382970389013606280e30056130c25b81292bd60f64a9c944b0a121e2c02680bf0f1600ac0af8133002e143c00f814d0222018402e805f05fe1b849db897101f2083a026c02b01fe03bc026402b80560434062403782ae0a12015c037098600ac0c14037803a00ae01b841305ae00ac0ab878b2ff215d4a9c81c2806f020c13b804f05a20b54099807d005612fc26184b500ee1d5c0288037057e512c166403780ee01f414d80371ade093ca2582a280a31a1c68c8e75049e512c23b404f9ada0ae414e829b1b52130c68b404b8af654e2012c03b004901163dc811080731cbc003400582b2005c00240358e5e00d201bcee91bea044c73a40359796001a017c703013500960038139179500460f284e7001d00261e380b0800b055c0854001a04e0014017801100023e0c0c7835b1e5610847f74005805e086401a80011f0600940c78dd7000a08747cd8655254a0022017c035005e00dc01c803d884e082201bc0371f92402c01e82e1204500f60008f83004a405c017818b03ba20847d9826b05b23e6a01cc3cf074500de000802f06060a7c0c580e4806b00047c18025202e00bc0c58fb30dc600ac00881f903ba208444d8035203e409c38190230d261924361879d00d900d6000802f005607e438a9026804b00bc000818b01ca009441d87f700023e0c0178fb3006e396a012c02f0002062c7d98025098a396c05b8264804b408401780010316099c7d9400986ba4092000c02f1f66063c0008009004a0a247198e5b13c6131400240098002002412282b720420ad40c7817712b600e2004cfef00020ad400480050067013c0bb40098002090c9374005a03e375c004901680033f24005800100660b0c00240339f9200048108033005e3ecc34880351f92002c00081f3008a375c1798f9b23ce20e43f08fef11563a1c80f40359f92002c00081f3006a0b0c0688e871fdd00d67e48001000b0014019c2491fdd00be019803d005e001c0158fc9012e0014000800b05da00d201ec03306ae09ba01cc791204900be371803300720a9c1578fc9000a4084000824d005d00e601983ab0d92408201ac2af049a0342019c03500663f2201ac2d720460aa46a28d47006a1a6c015869f00ee03b41154035a0420f344f1901f0dca0062002d131000900ce005826e805f1bd47e240278f160382010c731000d002e000800b0042021c1e580730d36131405e802705da00bc01980510092028c04e80e6805f015cbd84027804201cc04383cb017a07a408c833300160004022804901460274014811d0a7a03b476281d7069e3b32010c00b0002008403c86c90282005406180c6804307940058001019e02bc02580bd00420bb41758045009202940518029061e001c0b48015098e05acbf6836a804300d40688141000d002e005818f02320a5c14a90212a3e396a005c00b004241dc0178297004e1514001402f807240642a284711bb500860e1951f0017021c1e580730d361314019803c800300440e1800100160f8c043807302320084029873b01be0c2c017405380020f8c08c8073001618c431d803d8246009c237812c8043140c06f400b83860394000813300220084043830f02320c2c0f4800707b6005427e8563067100060e189df00163fcc00580110386000401e808509ca0fac14b8026807b3fbc37a8503000e00bc18580e4805f005c1ed4001801600040fd8ff0804300ec2f840018022070c4ef86630de60344010802f010a01a41f582e7052e0be40008224805f070c4ef866301a2002c017806905ce0a5c176830b031e08940b881d6805f0ab47d540218386277c33180d100160a0402a8f950386035404283b905e60114030876b014e5bcc0b3834a8017070c4ef83b92d46002c02981fb24de3ea493982ad0c3e0084017803d0176089401381ed00ab1a4402c403d8f220082017d02d20364094379846f0205008609d903300720d7c06380751e5d002e1dc96a30386277c005813b20660d4c7f0400b87725a8c0e1800b004240941a98fdc80430a5c06a808503ca))) (q (ReplayFast.packedGroup 4 0x3402b80990f5e4a5a006c003002e00ec09f40058386005c099830f0006131401f8041097a020c04380ad005a0032001c01702660014007801107c6007400a80030365005600a83e300220f1c0174015800a0f8c12a80c48023005c0088089003e025a008c08d001e001400b8133002a133c26387830956004400ec25100f900460d6801101d603843b68396801f00140078071008a0254047400f801e007408b81b8803f03940198004801f0074002813300f6022c013801f005601f4007402b84a2092c05a4027803a18c4013804302150076318801d005604fc1f1807b0086024a015c01d0c620014015808501ca00c401b824b0db20a7a01bd541005500c6327825100bd00ae3dd801d0bba01841f1401d8c6200140388045011e02a4062400f82660c3c1e381bc800b0f8c00e8005011a0054007802b00b201a42ff80e101d65ccc3b389f103950046015806f00960194075400f812218dc008800f01210076002801880231ac42d481be801f17fc204400587c604cc1878005078e074a002c13300fa094c06240038006022c0998505002e133c31a8147008e050c007807d05ae04dc123800500b5003e099830f002e030406b812105da3a3c3738e90800704cc0018011001e18c403a807b003a0f7c1eb847a803b04cc001807d048e) (q (ReplayFast.packedGroup 3 0x4cc176805500a2001c6c584bd0ac1003600b800500060234068802100a60382005c01700150016002801700060f1c0404005838604cc1878003002e01ec26284bd007e003c0318463000a006c006856f004a204c04c4005802e04cc187800303861314002807700da14140828022801f070c00b8133061e000c262803f0082001405e806d010600a429e800f0a0a044419a80ed02b9003e002869b0386131403d8003002e003c00d800d0ade009440982ed00d6013a007c1c30006005c29e80050d3601ec2bc805701da0ea4027803d006900160e1801702660c3c00184c500f6001405a80f32be20edc1aa832f06ca) (ReplayFast.packedGroup 2 0x3e30266001400c80010386000c03a808300fa03140248245049e0b3c0b4816b02aa5a741514003800a005c099807d018a091400c8003001100060028133002e00642828000800b005c0028003011a01e4006804d000e00e409b80e0800f01e400b8005001a017402680130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34968 : (runProg 6 (evenMask 217) (s34968,get4 s34968 0) p34968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R (R Z7365 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z957 u23 23),(R Z4578 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1617,Z5381,Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3684,(R Z7447 u28 28),Z165⟩,⟨Z1099,Z4772,Z1099,Z1099⟩,⟨Z1867,(R Z5677 u124 124),Z1867,Z1867⟩,⟨Z2673,Z6962,Z2673,Z2673⟩⟩,⟨⟨Z335,Z3882,Z7601,Z335⟩,⟨(R u87 Z1200 87),Z4928,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2066,(R Z5861 u124 124),Z2066,Z2066⟩,⟨Z2867,Z7138,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z545 107),Z4214,(R Z7750 u28 28),(R u107 Z545 107)⟩,⟨Z1407,Z5204,Z1407,Z1407⟩,⟨(R u107 Z2239 107),Z6476,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7300 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R (R Z7384 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z995,Z4652,Z995,Z995⟩,⟨Z1664,(R Z5416 u124 124),Z1664,Z1664⟩,⟨(R u49 Z2523 49),Z6849,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3758,Z7474,Z185⟩,⟨Z1115,Z4795,Z1115,Z1115⟩,⟨Z1888,Z5756,Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z6996 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z4002,(R Z7647 u28 28),Z366⟩,⟨Z1227,Z4956,Z1227,Z1227⟩,⟨(R u102 Z2088 102),Z6176,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2883,(R (R Z7177 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z593,Z4268,(R Z7775 u64 64),Z593⟩,⟨(R u93 Z1493 93),(R Z5255 u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2272 107),Z6594,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3229,(R (R Z7317 u16 16) u80 80),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z7405,(R u65 Z62 65)⟩,⟨Z1025,Z4690,Z1025,Z1025⟩,⟨(R Z1754 u38 38),Z5474,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2557 113),(R Z6900 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R Z7522 u28 28),(R u65 Z232 65)⟩,⟨Z1139,Z4845,Z1139,Z1139⟩,⟨(R u102 Z1982 102),(R Z5783 u124 124),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2804,(R (R Z7037 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z398,(R Z4039 u124 124),Z7673,Z398⟩,⟨Z1253,Z5015,Z1253,Z1253⟩,⟨Z2175,(R (R Z6260 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u26 Z2950 26),Z7200,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4354,(R Z7796 u64 64),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u26 Z1530 26),Z5294,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2320 109),Z6739,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3262,(R (R (R Z7333 u16 16) u28 28) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7425,(R u65 Z117 65)⟩,⟨Z1041,(R Z4727 u124 124),Z1041,Z1041⟩,⟨(R u107 Z1827 107),(R Z5500 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R (R Z6929 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z290 78),Z3860,Z7573,(R u78 Z290 78)⟩,⟨(R u87 Z1183 87),Z4885,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2026,Z5813,Z2026,Z2026⟩,⟨Z2834,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z474,Z4100,(R Z7695 u28 28),Z474⟩,⟨(R u26 Z1327 26),Z5043,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2222 43),Z6314,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),(R Z7248 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4494,(R Z7851 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1601 93),Z5320,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2435,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2435,Z2435⟩,⟨Z3322,(R (R Z7349 u16 16) u80 80),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3399,(R (R Z7370 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z962 u23 23),Z4594,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5386,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z6823,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3691,(R Z7451 u28 28),Z173⟩,⟨Z1103,Z4778,Z1103,Z1103⟩,⟨Z1875,(R Z5690 u124 124),Z1875,Z1875⟩,⟨(R Z2678 u124 124),Z6973,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3886,Z7619,(R u87 Z343 87)⟩,⟨Z1214,Z4933,Z1214,Z1214⟩,⟨(R Z2072 u38 38),(R Z5870 u124 124),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2871,(R Z7144 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z554 107),Z4230,(R Z7757 u28 28),(R u107 Z554 107)⟩,⟨Z1411,Z5212,Z1411,Z1411⟩,⟨(R u43 Z2243 43),(R Z6490 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R (R Z7304 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R Z7388 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1002,(R Z4664 u124 124),Z1002,Z1002⟩,⟨(R Z1674 u80 80),Z5448,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2527 49),Z6853,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z3762,Z7480,Z189⟩,⟨Z1124,Z4803,Z1124,Z1124⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5768,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u62 Z2749 62),(R (R Z7000 u28 28) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4012,Z7652,(R Z375 u16 16)⟩,⟨(R u87 Z1231 87),Z4961,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2092,(R (R Z6236 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2887,(R (R Z7181 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z607,Z4300,Z7782,Z607⟩,⟨(R u93 Z1499 93),Z5272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),(R Z6698 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3236 u64 64),(R (R Z7321 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,Z7411,(R u65 Z66 65)⟩,⟨Z1029,(R Z4697 u124 124),Z1029,Z1029⟩,⟨(R u102 Z1769 102),(R Z5478 u124 124),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2576 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3820,(R (R Z7530 u28 28) u64 64),(R Z268 u14 14)⟩,⟨Z1144,Z4861,Z1144,Z1144⟩,⟨(R (R u102 Z1991 102) u110 110),Z5797,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2816,(R (R Z7055 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z7677 u64 64),(R Z403 u80 80)⟩,⟨(R u93 Z1293 93),Z5020,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z6274 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u26 Z2962 26),(R Z7217 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z724,(R Z4358 u124 124),Z7833,Z724⟩,⟨(R u93 Z1547 93),Z5299,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6765 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3300,(R (R Z7337 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7429,(R u65 Z127 65)⟩,⟨(R Z1065 u23 23),Z4736,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1840,(R Z5507 u124 124),Z1840,Z1840⟩,⟨Z2645,Z6934,Z2645,Z2645⟩⟩,⟨⟨Z304,Z3864,(R Z7577 u64 64),Z304⟩,⟨(R u87 Z1188 87),Z4890,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,Z5842,Z2043,Z2043⟩,⟨Z2844,(R Z7081 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z489,(R Z4110 u124 124),(R Z7732 u64 64),Z489⟩,⟨Z1371,(R Z5048 u124 124),Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z6342,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R Z7264 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4504 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,(R Z5324 u124 124),Z1605,Z1605⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6783 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R (R (R Z7353 u16 16) u28 28) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R (R Z7374 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u87 Z979 87),Z4604,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5398,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6828 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3712,Z7456,Z177⟩,⟨Z1107,Z4783,Z1107,Z1107⟩,⟨Z1880,Z5698,Z1880,Z1880⟩,⟨(R u49 Z2688 49),Z6979,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z3976,Z7628,Z353⟩,⟨Z1218,Z4942,Z1218,Z1218⟩,⟨(R u102 Z2078 102),Z6056,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2875,(R Z7162 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z565,Z4238,(R Z7761 u28 28),Z565⟩,⟨Z1447,Z5217,Z1447,Z1447⟩,⟨(R u43 Z2247 43),(R Z6554 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 Z3176 62),(R (R Z7308 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R (R Z7392 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1017,Z4676,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5453,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z6874,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z3769,(R Z7487 u64 64),Z193⟩,⟨Z1131,Z4808,Z1131,Z1131⟩,⟨(R u109 Z1931 109),Z5773,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,Z7012,Z2764,Z2764⟩⟩,⟨⟨Z380,Z4030,Z7656,Z380⟩,⟨(R u87 Z1235 87),Z4992,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2100,(R (R Z6244 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2892,(R (R Z7185 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z614 u80 80),Z4331,(R Z7786 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1507 93),Z5278,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2306 45),(R (R Z6715 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3241,(R (R Z7325 u16 16) u80 80),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,Z7417,(R u65 Z70 65)⟩,⟨Z1033,Z4706,Z1033,Z1033⟩,⟨(R u102 Z1775 102),Z5490,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2603 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3827,Z7552,(R u78 Z275 78)⟩,⟨(R u87 Z1175 87),(R Z4865 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,Z5802,Z1996,Z1996⟩,⟨(R u87 Z2820 87),(R (R Z7059 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4062,(R Z7681 u64 64),(R u1 Z414 1)⟩,⟨(R u26 Z1313 26),Z5025,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2204 u110 110),(R (R Z6286 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7228 u28 28),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4366,(R Z7839 u64 64),(R Z748 u16 16)⟩,⟨Z1578,(R Z5304 u124 124),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7341 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7433 u64 64),Z141⟩,⟨(R u87 Z1071 87),Z4744,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,⟨Z2649,Z6942,Z2649,Z2649⟩⟩,⟨⟨(R Z325 u23 23),Z3874,(R Z7590 u28 28),(R Z325 u23 23)⟩,⟨(R u87 Z1192 87),(R Z4895 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,(R Z5847 u124 124),Z2048,Z2048⟩,⟨Z2852,Z7109,Z2852,Z2852⟩⟩,⟨⟨Z500,Z4120,(R Z7736 u28 28),Z500⟩,⟨Z1388,(R Z5055 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3047 u124 124),(R Z7289 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z906,Z4564,Z906,Z906⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5358,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6789,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3359,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R Z7379 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z989,(R Z4612 u124 124),Z989,Z989⟩,⟨Z1656,Z5404,Z1656,Z1656⟩,⟨(R u113 Z2518 113),(R Z6844 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3719,Z7464,Z181⟩,⟨Z1111,Z4790,Z1111,Z1111⟩,⟨Z1884,Z5704,Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z6992 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z3986,Z7639,Z359⟩,⟨(R Z1222 u23 23),Z4948,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨Z2879,(R (R Z7173 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4250,(R (R Z7765 u28 28) u64 64),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5248,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z6566 u28 28) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7312 u16 16) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z1021,(R Z4681 u124 124),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5468,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R Z7502 u28 28),(R u1 Z206 1)⟩,⟨Z1135,Z4839,Z1135,Z1135⟩,⟨(R u102 Z1975 102),Z5778,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2776 102),(R Z7026 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z386,Z4035,Z7663,Z386⟩,⟨Z1242,(R Z4999 u124 124),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6252 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),Z7191,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4348,(R Z7790 u64 64),(R u45 Z631 45)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5282 u124 124),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2310 45),Z6727,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3248,(R (R Z7329 u16 16) u80 80),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3610,Z7421,(R u1 Z91 1)⟩,⟨Z1037,Z4718,Z1037,Z1037⟩,⟨(R u43 Z1801 43),Z5495,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2613 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3831,(R Z7568 u28 28),(R u102 Z283 102)⟩,⟨(R u87 Z1179 87),Z4872,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z5807,Z2020,Z2020⟩,⟨(R u87 Z2828 87),(R (R Z7063 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z455 u77 77),Z4082,(R Z7686 u64 64),(R Z455 u77 77)⟩,⟨(R u26 Z1317 26),Z5038,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),Z6302,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R Z7238 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4477,Z7844,(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1593 u23 23) u29 29),(R Z5311 u124 124),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3317,(R (R Z7345 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3656,Z7442,Z160⟩,⟨Z1095,(R Z4748 u124 124),Z1095,Z1095⟩,⟨Z1859,Z5673,Z1859,Z1859⟩,⟨Z2661,Z6950,Z2661,Z2661⟩⟩,⟨⟨Z331,Z3878,(R (R Z7596 u28 28) u64 64),Z331⟩,⟨(R u87 Z1196 87),(R Z4902 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2056,(R Z5854 u124 124),Z2056,Z2056⟩,⟨(R Z2861 u64 64),(R Z7132 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4195,(R (R Z7740 u28 28) u64 64),(R u43 Z519 43)⟩,⟨Z1392,Z5199,Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z6466,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3076 u28 28),(R (R Z7296 u16 16) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z932,Z4570,Z932,Z932⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5376,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2495 49),Z6797,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3394,(R (R Z7366 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z958 u23 23),(R Z4580 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1618 87),Z5383,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),Z6814,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3686,(R Z7448 u28 28),Z166⟩,⟨Z1100,Z4774,Z1100,Z1100⟩,⟨Z1869,Z5679,Z1869,Z1869⟩,⟨(R Z2675 u124 124),Z6967,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3883,Z7602,(R u87 Z336 87)⟩,⟨Z1201,Z4930,Z1201,Z1201⟩,⟨Z2067,(R Z5863 u124 124),Z2067,Z2067⟩,⟨Z2868,Z7139,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z547 107),Z4216,(R (R Z7753 u28 28) u64 64),(R u107 Z547 107)⟩,⟨Z1408,(R Z5205 u124 124),Z1408,Z1408⟩,⟨(R u107 Z2240 107),Z6478,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7301 u16 16) u80 80),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R (R Z7385 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z996,Z4656,Z996,Z996⟩,⟨Z1666,Z5444,Z1666,Z1666⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z186,Z3759,Z7475,Z186⟩,⟨Z1116,(R Z4796 u124 124),Z1116,Z1116⟩,⟨Z1889,Z5757,Z1889,Z1889⟩,⟨Z2731,(R Z6997 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z369,Z4003,(R Z7648 u28 28),Z369⟩,⟨(R u87 Z1228 87),Z4957,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u102 Z2089 102),Z6218,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2884,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z594,Z4274,Z7776,Z594⟩,⟨(R u93 Z1494 93),Z5268,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2273 107),(R Z6598 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3232 u64 64),(R (R Z7318 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7406,(R u65 Z63 65)⟩,⟨Z1026,Z4692,Z1026,Z1026⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R Z6901 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R Z7526 u28 28),(R u65 Z233 65)⟩,⟨Z1140,(R Z4846 u124 124),Z1140,Z1140⟩,⟨(R u102 Z1985 102),Z5785,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2809 u23 23),Z7047,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4040 u124 124),Z7674,(R Z400 u80 80)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z2176,(R (R Z6262 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7201 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4355,Z7821,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5295 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2322 109),(R (R Z6748 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R (R Z7334 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,Z7426,(R u65 Z118 65)⟩,⟨Z1042,(R Z4728 u124 124),Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z5502,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R (R Z6930 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3861,Z7574,(R u102 (R u78 Z291 78) 102)⟩,⟨(R u87 Z1184 87),(R Z4886 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2029,(R Z5815 u124 124),Z2029,Z2029⟩,⟨Z2840,(R Z7072 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u26 Z475 26),Z4104,(R (R Z7696 u28 28) u64 64),(R u26 Z475 26)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5044 u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2223 43),Z6316,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),(R Z7253 u28 28),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4496,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1602 93),Z5321,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2456 u64 64),Z6779,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,(R (R Z7350 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7371 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u87 Z967 87),Z4598,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5387 u124 124),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z6824,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3707,(R (R Z7452 u28 28) u64 64),Z174⟩,⟨Z1104,Z4779,Z1104,Z1104⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨(R Z2679 u124 124),Z6974,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3895,Z7623,(R u87 Z345 87)⟩,⟨Z1215,(R Z4934 u124 124),Z1215,Z1215⟩,⟨Z2074,Z6044,Z2074,Z2074⟩,⟨Z2872,Z7152,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),Z4232,(R (R Z7758 u28 28) u64 64),(R u107 Z556 107)⟩,⟨Z1412,Z5213,Z1412,Z1412⟩,⟨(R u43 Z2244 43),(R Z6492 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7389 u16 16) u80 80),Z35⟩,⟨Z1005,Z4672,Z1005,Z1005⟩,⟨(R Z1675 u80 80),Z5449,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2528 49),Z6854,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3763,(R Z7482 u64 64),Z190⟩,⟨Z1126,Z4804,Z1126,Z1126⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5769,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u62 Z2752 62),Z7003,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z376,Z4015,Z7653,Z376⟩,⟨(R u87 Z1232 87),Z4962,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2093,(R (R Z6238 u16 16) u80 80),Z2093,Z2093⟩,⟨Z2888,(R (R Z7182 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z611,(R Z4304 u124 124),Z7783,Z611⟩,⟨(R u93 Z1501 93),Z5273,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2299 45),(R Z6700 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R (R (R Z7322 u16 16) u28 28) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7412,(R u65 Z67 65)⟩,⟨Z1030,(R Z4698 u124 124),Z1030,Z1030⟩,⟨(R u102 Z1770 102),Z5480,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2579 49),(R (R Z6918 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3823,Z7533,(R (R Z269 u14 14) u38 38)⟩,⟨Z1145,Z4862,Z1145,Z1145⟩,⟨(R (R u102 Z1993 102) u110 110),Z5798,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u87 Z2817 87),(R (R Z7056 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z404 u80 80),Z4054,Z7678,(R Z404 u80 80)⟩,⟨Z1296,Z5022,Z1296,Z1296⟩,⟨Z2201,(R (R Z6276 u16 16) u80 80),Z2201,Z2201⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7223,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z738,(R Z4359 u124 124),Z7834,Z738⟩,⟨(R u93 (R u78 Z1548 78) 93),(R Z5300 u124 124),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u45 Z2330 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R Z7338 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z7430,(R u65 Z128 65)⟩,⟨(R Z1067 u29 29),Z4739,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1841,Z5663,Z1841,Z1841⟩,⟨Z2646,(R Z6936 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z309,Z3866,(R Z7578 u28 28),Z309⟩,⟨(R u87 Z1189 87),(R Z4891 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,Z5843,Z2044,Z2044⟩,⟨Z2846,Z7090,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z492 78),(R Z4112 u124 124),(R Z7733 u28 28),(R u78 Z492 78)⟩,⟨(R Z1383 u28 28),Z5050,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2227 107),Z6344,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R Z7277 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4512,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1606 87),Z5326,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6784,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,(R (R (R Z7354 u16 16) u28 28) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R (R Z7375 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u87 Z980 87),Z4606,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1652,Z5399,Z1652,Z1652⟩,⟨(R u113 Z2515 113),(R Z6839 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3713,Z7457,Z178⟩,⟨Z1108,Z4784,Z1108,Z1108⟩,⟨Z1881,(R Z5699 u124 124),Z1881,Z1881⟩,⟨(R u49 Z2694 49),Z6980,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,Z3982,(R Z7629 u64 64),Z354⟩,⟨Z1219,Z4943,Z1219,Z1219⟩,⟨(R u102 Z2079 102),Z6066,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2876,Z7163,Z2876,Z2876⟩⟩,⟨⟨Z567,Z4240,(R (R Z7762 u28 28) u64 64),Z567⟩,⟨Z1456,Z5218,Z1456,Z1456⟩,⟨(R u43 Z2248 43),(R Z6561 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7309 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R (R Z7393 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1018,Z4677,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5464,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z6875,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3773,(R Z7488 u64 64),Z194⟩,⟨Z1132,Z4809,Z1132,Z1132⟩,⟨(R u102 Z1970 102),Z5774,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2770 102),(R Z7021 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z382,Z4031,Z7657,Z382⟩,⟨(R u87 Z1236 87),Z4993,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6246 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z615,Z4332,Z7787,Z615⟩,⟨(R u93 Z1510 93),Z5279,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2307 45),Z6719,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3242,(R (R Z7326 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7418,(R u65 Z71 65)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨Z1781,(R Z5491 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z3828,Z7558,Z276⟩,⟨(R u87 Z1176 87),Z4867,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,Z5803,Z2006,Z2006⟩,⟨Z2821,(R (R Z7060 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z4064,Z7682,(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R Z5026 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2205,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2205,Z2205⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7234,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4367,(R Z7841 u64 64),(R Z749 u16 16)⟩,⟨Z1579,Z5306,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6770 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3314 u126 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z150,Z3641,(R Z7434 u28 28),Z150⟩,⟨(R u87 Z1072 87),Z4745,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1853,Z5668,Z1853,Z1853⟩,⟨Z2651,Z6944,Z2651,Z2651⟩⟩,⟨⟨Z328,Z3875,(R Z7592 u28 28),Z328⟩,⟨(R u87 Z1193 87),Z4897,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,Z5849,Z2049,Z2049⟩,⟨Z2853,Z7116,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z503 78),Z4190,(R Z7737 u28 28),(R u78 Z503 78)⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6416,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3073 u64 64),(R (R Z7293 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z921,Z4566,Z921,Z921⟩,⟨(R u93 Z1610 93),Z5359,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6790,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3372,(R (R (R Z7358 u16 16) u28 28) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R (R Z7381 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z990,Z4617,Z990,Z990⟩,⟨Z1658,(R Z5409 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2519 113),(R Z6846 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3722,Z7468,Z182⟩,⟨Z1112,Z4792,Z1112,Z1112⟩,⟨Z1885,(R Z5706 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z6993 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z3987,Z7641,Z360⟩,⟨(R Z1223 u23 23),(R Z4949 u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2084,(R (R Z6170 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2880,(R (R Z7174 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z589 u28 28),Z4252,(R (R Z7767 u28 28) u64 64),(R Z589 u28 28)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5249,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),Z6578,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7314 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z7399,(R u1 Z43 1)⟩,⟨Z1022,(R Z4682 u124 124),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5469,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6891 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,Z7503,(R u65 Z221 65)⟩,⟨Z1136,Z4840,Z1136,Z1136⟩,⟨(R u102 Z1976 102),Z5779,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2782 u126 126),(R Z7030 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z391,Z4036,Z7667,Z391⟩,⟨Z1243,Z5001,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7192 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4350,Z7791,(R u45 Z633 45)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5284,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2311 45),(R Z6730 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3258,(R (R Z7330 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R Z7422 u64 64),(R u1 Z100 1)⟩,⟨Z1038,Z4720,Z1038,Z1038⟩,⟨(R u107 Z1815 107),(R Z5496 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3854,Z7569,(R u78 Z284 78)⟩,⟨(R u87 Z1180 87),(R Z4873 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,(R Z5808 u124 124),Z2021,Z2021⟩,⟨(R u87 Z2829 87),(R (R Z7064 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,Z4084,(R Z7687 u64 64),Z459⟩,⟨(R u26 Z1324 26),(R Z5039 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2213 43),Z6304,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3002 43),Z7239,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z776 u77 77),Z4478,(R Z7845 u64 64),(R Z776 u77 77)⟩,⟨(R (R Z1598 u23 23) u29 29),Z5315,(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6775 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,(R (R Z7346 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3680,(R Z7443 u64 64),Z161⟩,⟨Z1096,Z4750,Z1096,Z1096⟩,⟨Z1861,Z5674,Z1861,Z1861⟩,⟨Z2664,(R Z6958 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z332 87),Z3879,Z7598,(R u87 Z332 87)⟩,⟨(R u87 Z1197 87),Z4921,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2057,Z5856,Z2057,Z2057⟩,⟨(R Z2864 u64 64),(R Z7133 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4196,(R Z7744 u28 28),(R u43 Z522 43)⟩,⟨Z1393,Z5201,Z1393,Z1393⟩,⟨(R u107 Z2236 107),Z6470,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4572,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1614 93),Z5377,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2500 49),Z6801,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3384,(R (R Z7362 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3395,(R (R Z7368 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z959 u23 23),Z4586,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1625,Z5384,Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6820,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3688,(R Z7449 u28 28),Z167⟩,⟨Z1101,Z4775,Z1101,Z1101⟩,⟨Z1870,Z5688,Z1870,Z1870⟩,⟨(R Z2676 u124 124),(R Z6970 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3884,(R Z7604 u64 64),(R u87 Z340 87)⟩,⟨Z1212,Z4931,Z1212,Z1212⟩,⟨Z2068,Z5865,Z2068,Z2068⟩,⟨Z2869,Z7140,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z548 107),Z4220,(R Z7754 u28 28),(R u107 Z548 107)⟩,⟨Z1409,Z5207,Z1409,Z1409⟩,⟨(R u107 Z2241 107),Z6482,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7302 u16 16) u80 80),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R (R Z7386 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z999,Z4657,Z999,Z999⟩,⟨Z1669,Z5445,Z1669,Z1669⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3760,(R Z7478 u64 64),Z187⟩,⟨Z1121,Z4798,Z1121,Z1121⟩,⟨Z1890,(R Z5758 u124 124),Z1890,Z1890⟩,⟨Z2734,(R Z6998 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z372,Z4010,(R Z7650 u28 28),Z372⟩,⟨(R u87 Z1229 87),Z4959,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u102 Z2090 102),(R Z6232 u64 64),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2885,(R (R Z7179 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z599,Z4280,Z7777,Z599⟩,⟨(R u93 Z1496 93),Z5270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2275 107),(R Z6600 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3234 u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7408,(R u65 Z64 65)⟩,⟨Z1027,Z4694,Z1027,Z1027⟩,⟨(R Z1756 u38 38),Z5476,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2574,(R Z6907 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R Z7527 u28 28),(R u65 Z239 65)⟩,⟨Z1142,Z4848,Z1142,Z1142⟩,⟨(R u102 Z1988 102),(R Z5787 u124 124),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2810 u23 23),(R (R Z7053 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z401 u80 80),Z4046,Z7675,(R Z401 u80 80)⟩,⟨(R Z1280 u29 29),Z5017,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2178,(R (R Z6270 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u62 Z2958 62),(R Z7205 u28 28),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4356,(R Z7829 u64 64),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u62 Z1534 62),Z5297,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2323 109),(R Z6763 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3298,(R (R Z7335 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,Z7427,(R u65 Z125 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4734,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1833,(R Z5503 u124 124),Z1833,Z1833⟩,⟨Z2636,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3862,Z7575,(R u102 (R u78 Z293 78) 102)⟩,⟨(R u87 Z1186 87),Z4888,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,Z5839,Z2032,Z2032⟩,⟨Z2841,Z7077,Z2841,Z2841⟩⟩,⟨⟨(R u26 Z479 26),Z4106,Z7703,(R u26 Z479 26)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5046,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2224 43),Z6328,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R Z7255 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1603 87),Z5322,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2457 u16 16),Z6780,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,(R (R Z7351 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7372 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u87 Z968 87),Z4600,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5389,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6825,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3708,Z7454,Z175⟩,⟨Z1105,Z4780,Z1105,Z1105⟩,⟨Z1877,Z5694,Z1877,Z1877⟩,⟨(R Z2680 u124 124),Z6976,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3974,Z7624,(R u87 Z346 87)⟩,⟨Z1216,Z4936,Z1216,Z1216⟩,⟨(R u102 Z2076 102),Z6052,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2873,Z7160,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z557 107),Z4234,(R Z7759 u28 28),(R u107 Z557 107)⟩,⟨Z1444,Z5215,Z1444,Z1444⟩,⟨(R u43 Z2245 43),Z6518,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7390 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1008,Z4673,Z1008,Z1008⟩,⟨(R Z1676 u80 80),Z5450,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6855 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3764,Z7484,Z191⟩,⟨Z1127,Z4806,Z1127,Z1127⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5770,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2757 u38 38),Z7005,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z378 u16 16),Z4016,Z7654,(R Z378 u16 16)⟩,⟨(R u87 Z1233 87),(R Z4963 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2094,(R (R Z6240 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2889,(R (R Z7183 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z612 u80 80),Z4329,Z7784,(R Z612 u80 80)⟩,⟨(R u93 Z1503 93),(R Z5274 u124 124),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2300 45),(R Z6710 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3238,(R (R Z7323 u16 16) u80 80),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R Z7413 u28 28),(R u65 Z68 65)⟩,⟨Z1031,(R Z4699 u124 124),Z1031,Z1031⟩,⟨Z1772,Z5488,Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R (R Z6919 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3825,Z7535,(R (R Z272 u14 14) u38 38)⟩,⟨Z1146,Z4863,Z1146,Z1146⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5799 u124 124),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2818,(R (R Z7057 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R Z405 u80 80),Z4056,Z7679,(R Z405 u80 80)⟩,⟨(R Z1304 u90 90),Z5023,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2202 u110 110),(R (R Z6278 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7226 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4360 u124 124),(R Z7836 u64 64),(R Z746 u16 16)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5302,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6767 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7339 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7431,(R u65 Z130 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4741,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1847,Z5665,Z1847,Z1847⟩,⟨Z2647,Z6937,Z2647,Z2647⟩⟩,⟨⟨Z315,Z3868,Z7584,Z315⟩,⟨(R u87 Z1190 87),Z4893,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R Z5844 u124 124),Z2046,Z2046⟩,⟨Z2847,(R Z7097 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z496 78),Z4118,(R Z7734 u28 28),(R u78 Z496 78)⟩,⟨(R Z1385 u28 28),(R Z5051 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2228 107),(R Z6346 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3044 107),(R Z7282 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z883,Z4554,Z883,Z883⟩,⟨(R u87 Z1607 87),Z5353,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2478,Z6786,Z2478,Z2478⟩,⟨Z3351,(R (R (R Z7355 u16 16) u28 28) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R u87 Z981 87),Z4608,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1653,(R Z5400 u124 124),Z1653,Z1653⟩,⟨(R u113 Z2516 113),(R Z6840 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3715,Z7459,Z179⟩,⟨Z1109,Z4787,Z1109,Z1109⟩,⟨Z1882,Z5701,Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R Z6981 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z3983,(R Z7632 u64 64),Z356⟩,⟨Z1220,Z4946,Z1220,Z1220⟩,⟨Z2080,Z6068,Z2080,Z2080⟩,⟨Z2877,(R Z7169 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4242 u124 124),(R Z7763 u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1460 u90 90),(R Z5219 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2249 43),(R Z6563 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R (R Z7310 u16 16) u28 28) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z1019,Z4679,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5466,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6880 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R Z7491 u28 28),(R u1 Z195 1)⟩,⟨Z1133,(R Z4810 u124 124),Z1133,Z1133⟩,⟨(R u102 Z1972 102),Z5775,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u102 Z2772 102),Z7023,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z383,Z4032,Z7658,Z383⟩,⟨(R u87 Z1237 87),Z4997,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6248 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2921 113),Z7189,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4344,Z7788,(R Z616 u80 80)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5280,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2308 45),(R Z6721 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3244,(R (R Z7327 u16 16) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7419,Z88⟩,⟨Z1035,(R Z4710 u124 124),Z1035,Z1035⟩,⟨Z1784,Z5493,Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R (R Z6923 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3829,(R Z7563 u64 64),(R u78 Z281 78)⟩,⟨(R u87 Z1177 87),Z4869,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,(R Z5804 u124 124),Z2017,Z2017⟩,⟨(R u87 Z2822 87),(R (R Z7061 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4074,Z7683,(R u65 Z440 65)⟩,⟨(R u26 Z1315 26),Z5028,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2206 u110 110),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7236,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4368,(R Z7842 u64 64),(R (R Z772 u77 77) u80 80)⟩,⟨Z1582,(R Z5307 u124 124),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6771 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3315 u124 124),(R (R (R Z7343 u16 16) u28 28) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z158,Z3652,Z7435,Z158⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4746,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1856,(R Z5669 u124 124),Z1856,Z1856⟩,⟨Z2652,(R Z6945 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u87 Z329 87),Z3876,(R Z7593 u28 28),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),(R Z4898 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2054,(R Z5851 u124 124),Z2054,Z2054⟩,⟨Z2856,(R Z7117 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z509 u90 90),Z4193,(R Z7738 u28 28),(R Z509 u90 90)⟩,⟨Z1390,Z5196,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6458,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z4568,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1611 93),Z5373,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6792 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3375,(R (R (R Z7359 u16 16) u28 28) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z992,Z4619,Z992,Z992⟩,⟨Z1660,Z5411,Z1660,Z1660⟩,⟨(R u113 Z2521 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3735,Z7469,Z183⟩,⟨Z1113,Z4793,Z1113,Z1113⟩,⟨Z1886,Z5754,Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z6994 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,Z3990,(R Z7643 u28 28),Z363⟩,⟨(R Z1225 u23 23),Z4951,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u102 Z2086 102),(R (R Z6172 u16 16) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2881,(R (R Z7175 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4254,(R (R Z7768 u28 28) u64 64),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1464 u124 124),Z5253,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2269 107),Z6580,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,(R (R Z7315 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z7401 u28 28),(R u1 Z44 1)⟩,⟨Z1023,(R Z4683 u124 124),Z1023,Z1023⟩,⟨Z1731,(R Z5470 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6892,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,Z7507,(R u65 Z226 65)⟩,⟨Z1137,Z4843,Z1137,Z1137⟩,⟨(R u102 Z1979 102),(R Z5780 u124 124),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2787,(R Z7033 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z392,(R Z4037 u124 124),Z7668,Z392⟩,⟨Z1246,Z5012,Z1246,Z1246⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z7193,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z714 78),Z4352,(R Z7793 u64 64),(R u78 Z714 78)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5292,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2312 45),(R (R Z6732 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3260,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7423,(R u65 Z115 65)⟩,⟨Z1039,(R Z4725 u124 124),Z1039,Z1039⟩,⟨(R u107 Z1818 107),Z5498,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3858,Z7571,(R u78 Z287 78)⟩,⟨(R u87 Z1181 87),Z4875,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2022,Z5810,Z2022,Z2022⟩,⟨(R u87 Z2831 87),(R (R Z7065 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u26 Z462 26),Z4094,(R Z7688 u28 28),(R u26 Z462 26)⟩,⟨(R u26 Z1325 26),Z5041,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2214 43),Z6306,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),Z7246,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4479,(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1599 93),Z5317,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6776 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3319,(R (R Z7347 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z163,Z3682,(R Z7444 u28 28),Z163⟩,⟨Z1097,Z4768,Z1097,Z1097⟩,⟨Z1862,Z5675,Z1862,Z1862⟩,⟨Z2667,Z6959,Z2667,Z2667⟩⟩,⟨⟨Z333,Z3880,Z7599,Z333⟩,⟨(R u87 Z1198 87),Z4922,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2058,(R Z5857 u124 124),Z2058,Z2058⟩,⟨(R Z2865 u64 64),(R Z7135 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4206,(R (R Z7747 u28 28) u64 64),(R u43 Z531 43)⟩,⟨Z1394,Z5202,Z1394,Z1394⟩,⟨(R u107 Z2237 107),Z6472,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4574,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1615 87),Z5378,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2502 49),Z6803,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3385,(R (R Z7363 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3397,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u1 Z14 1)⟩,⟨Z960,Z4588,Z960,Z960⟩,⟨Z1627,Z5385,Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z6822,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3689,(R Z7450 u28 28),Z172⟩,⟨Z1102,Z4777,Z1102,Z1102⟩,⟨Z1873,Z5689,Z1873,Z1873⟩,⟨Z2677,(R Z6972 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z342 87),Z3885,Z7618,(R u87 Z342 87)⟩,⟨Z1213,Z4932,Z1213,Z1213⟩,⟨Z2069,(R Z5867 u124 124),Z2069,Z2069⟩,⟨Z2870,Z7143,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z551 107),Z4228,(R Z7755 u28 28),(R u107 Z551 107)⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨(R u109 Z3143 109),(R (R Z7303 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z1001,Z4659,Z1001,Z1001⟩,⟨(R Z1672 u80 80),Z5447,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2526 49),Z6852,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z3761,Z7479,Z188⟩,⟨Z1122,Z4801,Z1122,Z1122⟩,⟨(R u45 Z1904 45),Z5760,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u62 Z2743 62),(R Z6999 u28 28),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4011,(R (R Z7651 u28 28) u64 64),(R Z374 u16 16)⟩,⟨(R u87 Z1230 87),Z4960,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u102 Z2091 102),(R (R Z6234 u16 16) u80 80),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2886,(R (R Z7180 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z605,Z4292,(R Z7781 u64 64),Z605⟩,⟨(R u93 Z1497 93),Z5271,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2277 107),Z6694,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3235 u64 64),(R (R Z7320 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R Z7410 u64 64),(R u65 Z65 65)⟩,⟨Z1028,Z4696,Z1028,Z1028⟩,⟨(R u102 Z1768 102),Z5477,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2575,(R Z6916 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z247,Z3818,(R Z7529 u28 28),Z247⟩,⟨Z1143,Z4859,Z1143,Z1143⟩,⟨(R (R u102 Z1990 102) u110 110),Z5796,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2815,(R (R Z7054 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z402,Z4047,Z7676,Z402⟩,⟨(R u93 Z1292 93),(R Z5018 u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,(R (R Z6272 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7215,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R Z4357 u124 124),(R Z7832 u64 64),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5298,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2325 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3299,(R (R Z7336 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7428,(R u65 Z126 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4735,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1837,Z5505,Z1837,Z1837⟩,⟨Z2642,Z6933,Z2642,Z2642⟩⟩,⟨⟨Z300,Z3863,Z7576,Z300⟩,⟨(R u87 Z1187 87),Z4889,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,(R Z5840 u124 124),Z2041,Z2041⟩,⟨Z2843,Z7079,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),Z4108,(R Z7704 u64 64),(R u78 Z486 78)⟩,⟨Z1360,Z5047,Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6334,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),Z7263,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4500,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,Z5323,Z1604,Z1604⟩,⟨(R (R Z2458 u16 16) u64 64),Z6781,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R Z7373 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u87 Z969 87),Z4602,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5397,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6827,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3710,Z7455,Z176⟩,⟨Z1106,(R Z4781 u124 124),Z1106,Z1106⟩,⟨Z1879,(R Z5695 u124 124),Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z6978,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z3975,(R Z7626 u64 64),Z348⟩,⟨Z1217,Z4937,Z1217,Z1217⟩,⟨(R u102 Z2077 102),Z6054,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2874,Z7161,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z558 107),Z4236,(R Z7760 u28 28),(R u107 Z558 107)⟩,⟨Z1445,Z5216,Z1445,Z1445⟩,⟨(R u43 Z2246 43),(R Z6532 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7307 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z1016,Z4675,Z1016,Z1016⟩,⟨(R Z1677 u80 80),(R Z5451 u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z3765,(R Z7485 u64 64),Z192⟩,⟨Z1128,Z4807,Z1128,Z1128⟩,⟨(R u109 Z1930 109),(R Z5771 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u102 Z2763 102),(R Z7008 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z379 u16 16),Z4023,Z7655,(R Z379 u16 16)⟩,⟨(R u87 Z1234 87),Z4965,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2095,(R (R Z6242 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2891,(R (R Z7184 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z613 u80 80),Z4330,Z7785,(R Z613 u80 80)⟩,⟨(R u93 Z1505 93),Z5276,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2301 45),(R Z6712 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3239,(R (R Z7324 u16 16) u80 80),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,Z7414,(R u65 Z69 65)⟩,⟨Z1032,(R Z4700 u124 124),Z1032,Z1032⟩,⟨(R u102 Z1774 102),Z5489,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2602 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3826,(R Z7538 u64 64),(R (R Z273 u14 14) u38 38)⟩,⟨Z1147,Z4864,Z1147,Z1147⟩,⟨(R (R u102 Z1995 102) u110 110),Z5801,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2819,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z406,Z4060,Z7680,Z406⟩,⟨(R u26 Z1312 26),Z5024,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2203 u110 110),(R (R Z6280 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7227,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4365,Z7837,(R Z747 u16 16)⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6768 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7340 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z7432,Z139⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4742,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1849,Z5666,Z1849,Z1849⟩,⟨Z2648,Z6938,Z2648,Z2648⟩⟩,⟨⟨(R Z323 u23 23),Z3873,(R Z7588 u28 28),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),Z4894,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,Z5846,Z2047,Z2047⟩,⟨Z2850,Z7102,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z498 78),Z4119,(R Z7735 u28 28),(R u78 Z498 78)⟩,⟨Z1387,Z5053,Z1387,Z1387⟩,⟨(R u107 Z2229 107),(R Z6348 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R Z7286 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u26 Z894 26),Z4556,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1608,Z5354,Z1608,Z1608⟩,⟨(R Z2482 u110 110),Z6788,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3357,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7377 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z986,(R Z4610 u124 124),Z986,Z986⟩,⟨Z1655,Z5402,Z1655,Z1655⟩,⟨(R u113 Z2517 113),(R Z6843 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3716,(R Z7460 u64 64),Z180⟩,⟨Z1110,Z4789,Z1110,Z1110⟩,⟨Z1883,(R Z5702 u124 124),Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R Z6982 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,Z3984,(R Z7633 u28 28),Z357⟩,⟨Z1221,Z4947,Z1221,Z1221⟩,⟨Z2081,(R Z6098 u64 64),Z2081,Z2081⟩,⟨Z2878,(R Z7172 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z587 u16 16),(R Z4244 u124 124),(R Z7764 u28 28),(R Z587 u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5221,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R (R Z6565 u28 28) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7311 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R (R Z7395 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1020,Z4680,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5467,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6883 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,Z7492,(R u1 Z200 1)⟩,⟨Z1134,Z4812,Z1134,Z1134⟩,⟨(R u102 Z1973 102),(R Z5776 u124 124),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2773,Z7024,Z2773,Z2773⟩⟩,⟨⟨Z385,Z4034,(R Z7659 u64 64),Z385⟩,⟨Z1240,Z4998,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6250 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),Z7190,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4346,Z7789,(R Z617 u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5281,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2309 45),Z6722,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3246,(R (R Z7328 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3609,Z7420,(R u1 Z89 1)⟩,⟨Z1036,(R Z4712 u124 124),Z1036,Z1036⟩,⟨(R u43 Z1789 43),Z5494,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3830,Z7567,(R u102 (R u78 Z282 78) 102)⟩,⟨(R u87 Z1178 87),Z4870,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,Z5806,Z2018,Z2018⟩,⟨(R u87 Z2823 87),(R (R Z7062 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R Z7684 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1316 26),Z5036,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2211 43),Z6300,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7237 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4474,Z7843,(R (R Z773 u77 77) u80 80)⟩,⟨Z1591,Z5309,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6773 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7344 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z7440,Z159⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4747,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨Z2660,(R Z6949 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z330,Z3877,(R Z7595 u28 28),Z330⟩,⟨(R u87 Z1195 87),Z4900,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨Z2859,(R Z7128 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z512,Z4194,(R Z7739 u28 28),Z512⟩,⟨Z1391,Z5198,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z6460,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7295 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4569,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5375,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2486 u80 80),Z6794,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3378,(R (R (R Z7360 u16 16) u28 28) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R (R Z7383 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z993,Z4620,Z993,Z993⟩,⟨Z1662,Z5414,Z1662,Z1662⟩,⟨Z2522,Z6848,Z2522,Z2522⟩⟩,⟨⟨Z184,Z3756,(R Z7473 u64 64),Z184⟩,⟨Z1114,Z4794,Z1114,Z1114⟩,⟨Z1887,Z5755,Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z6995 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z3992,(R Z7644 u28 28),Z365⟩,⟨(R Z1226 u23 23),Z4954,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u102 Z2087 102),Z6174,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2882,(R (R Z7176 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4256,Z7774,(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5254,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),Z6586,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3226,(R (R Z7316 u16 16) u80 80),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,Z7402,(R u1 Z45 1)⟩,⟨Z1024,(R Z4684 u124 124),Z1024,Z1024⟩,⟨Z1745,Z5472,Z1745,Z1745⟩,⟨(R u113 Z2556 113),Z6898,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R Z7512 u28 28),(R u65 Z227 65)⟩,⟨Z1138,Z4844,Z1138,Z1138⟩,⟨(R u102 Z1981 102),Z5782,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2795,(R Z7036 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z395,(R Z4038 u124 124),Z7671,Z395⟩,⟨Z1247,Z5014,Z1247,Z1247⟩,⟨Z2155,(R (R Z6258 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2946,Z7198,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4353,(R Z7795 u64 64),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1519,Z5293,Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z6736,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R Z7332 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R Z7424 u28 28),(R u65 Z116 65)⟩,⟨Z1040,(R Z4726 u124 124),Z1040,Z1040⟩,⟨(R u107 Z1819 107),Z5499,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3859,Z7572,(R u102 (R u78 Z288 78) 102)⟩,⟨(R u87 Z1182 87),Z4883,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2025,(R Z5811 u124 124),Z2025,Z2025⟩,⟨(R u87 Z2833 87),(R (R Z7066 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u26 Z473 26),Z4096,(R Z7693 u28 28),(R u26 Z473 26)⟩,⟨(R u26 Z1326 26),Z5042,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2221 43),Z6308,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3007 43),(R Z7247 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4492,(R Z7850 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5318,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6777 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3321,(R (R Z7348 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3683,(R Z7445 u28 28),Z164⟩,⟨Z1098,Z4769,Z1098,Z1098⟩,⟨Z1866,Z5676,Z1866,Z1866⟩,⟨Z2670,(R Z6961 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z334 87),Z3881,Z7600,(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),Z4927,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2059,Z5859,Z2059,Z2059⟩,⟨(R Z2866 u64 64),(R (R Z7136 u28 28) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4208,(R Z7749 u28 28),(R u107 Z542 107)⟩,⟨Z1395,Z5203,Z1395,Z1395⟩,⟨(R u107 Z2238 107),Z6474,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R (R Z7299 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z936,Z4576,Z936,Z936⟩,⟨(R u87 Z1616 87),(R Z5379 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2505 49),(R Z6808 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3388,(R (R Z7364 u16 16) u80 80),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34968 ok34968)
