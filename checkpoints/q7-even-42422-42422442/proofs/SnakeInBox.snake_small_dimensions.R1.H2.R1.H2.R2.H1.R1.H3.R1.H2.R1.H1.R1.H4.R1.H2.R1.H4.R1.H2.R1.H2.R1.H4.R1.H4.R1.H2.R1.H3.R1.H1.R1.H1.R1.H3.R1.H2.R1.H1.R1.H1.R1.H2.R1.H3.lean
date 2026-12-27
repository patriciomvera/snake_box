import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 9372081009808703979598) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 1044938478649671716) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 878307490117713936) (lf 5033271307) (lf 5033271307)) (node (lf 7583637521) (lf 131955220676686) (lf 7583637521) (lf 7583637521)) (node (lf 132505178595529) (lf 6272631650169745866760) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735119) (lf 1098981675520393272) (lf 8523735119) (lf 8523735119))) (node (node (lf 114908697059465) (lf 878301994438541356) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184553) (lf 918844280247222300) (lf 136902151184553) (lf 136902151184553)) (node (lf 1630359) (lf 6789068429939049660430) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 105014031999119) (lf 139647641436176) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 7600923341861002149928) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 1044938477575929876) (lf 2089183) (lf 2089183)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 139649252048936) (lf 128654337392778) (lf 128654337392778)) (node (lf 13758931085) (lf 103364025901076) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899593) (lf 8781451911086266007590) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143932933) (lf 12886237248) (lf 42333143932933) (lf 42333143932933)) (node (lf 7852154901) (lf 138555109113976) (lf 7852154901) (lf 7852154901)) (node (lf 8855378520966094717072) (lf 101164197019656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211049) (lf 1044942878306795588) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 16912982188) (lf 1080977167783411740) (lf 16912982188) (lf 16912982188)) (node (lf 1117015867454554312) (lf 846774596010393614) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1121531563521933496)) (node (node (lf 303139) (lf 9150296708473952649232) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 8855355984270085161004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 103365100175396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 516139) (lf 116560447045686) (lf 516139) (lf 516139)) (node (lf 131405532684431) (lf 122608164356138) (lf 131405532684431) (lf 131405532684431)) (node (lf 1925291) (lf 846777896424374314) (lf 1925291) (lf 1925291))) (node (node (lf 918828891447050372) (lf 16643981379) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 819747494782369820) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 846758103201513484) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306159701) (lf 114362363281476) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175943) (lf 1080976073842098252) (lf 3691175943) (lf 3691175943)) (node (lf 516127) (lf 7600815249972386922526) (lf 516127) (lf 516127)) (node (lf 1826971) (lf 765699907515662356) (lf 1826971) (lf 1826971)) (lf 1144052860663513322)) (node (node (lf 6912663591) (lf 8855301925681393827856) (lf 6912663591) (lf 6912663591)) (node (lf 99135164195684672269221896) (lf 9150666024534118629430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 127555966599272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 368657) (lf 113263120072776) (lf 368657) (lf 368657)) (node (lf 62127843434513) (lf 14161526846) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517037) (lf 127554758180906) (lf 16980517037) (lf 16980517037))) (node (node (lf 927828394321764490) (lf 116561319460892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653869361651826838) (lf 900819985864507420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 9002812825677532119052) (lf 974919) (lf 974919)) (lf 9298276040563618513108)) (node (node (lf 1279072873654468628) (lf 1135043458626453624) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 139650796011678) (lf 7822284265248361283614) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389369933) (lf 7010528441314304147476) (lf 8389369933) (lf 8389369933)) (lf 2089087)) (node (node (lf 57727112241161) (lf 13690830876) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 9371954901322555981888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 846770199440212004) (lf 15369543845) (lf 15369543845)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 139648580960286) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493458444) (lf 9372026969911710318676) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 9002866882067200196644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 1144021517400522768) (lf 13624254603) (lf 13624254603)) (node (lf 450611) (lf 123159530176596) (lf 450611) (lf 450611)) (node (lf 132505178595473) (lf 90169080578056) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 104465953177656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114909770817677) (lf 900827140072210486) (lf 114909770817677) (lf 114909770817677)) (node (lf 136351858475176) (lf 1117002666804314140) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510288981) (lf 747685508603494414) (lf 6510288981) (lf 6510288981)) (lf 66528306077753)) (node (node (lf 8191210140627843072142) (lf 819734300642738192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734143692805) (lf 9150593959243499175976) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 104463537258516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 112161729380396) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806735) (lf 14161510560) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789159081) (lf 855787294433984550) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81000834017446539126980612) (lf 13691805772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852040213) (lf 774706000279355420) (lf 7852040213) (lf 7852040213)) (node (lf 696403) (lf 1044938476770623496) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 1071971073140834384) (lf 16175194345) (lf 16175194345))) (node (node (lf 5704491029) (lf 1135014321366990912) (lf 5704491029) (lf 5704491029)) (node (lf 532543) (lf 1008922871206674460) (lf 532543) (lf 532543)) (node (lf 1007699) (lf 7674701296663068655630) (lf 1007699) (lf 1007699)) (lf 1121530463204868280)) (node (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 8265096202707324796972) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 103365234393126) (lf 1876163) (lf 1876163)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 319503) (lf 138550679928886) (lf 319503) (lf 319503)) (node (lf 8781650092566125265038) (lf 828760193541537842) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 882808892466692138) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 17046986878) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015777091735) (lf 1116985074618007580) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 765699906978791436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389599349) (lf 130855843250256) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282224791) (lf 1008919579315667022) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 8264916051025648255006) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 882793497827508244) (lf 2056395) (lf 2056395)) (lf 1711436586065756252)) (node (node (lf 819747502366670982) (lf 8855355968876922372112) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 8855355995265201438784) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1044942876427747396) (lf 7852564549) (lf 7852564549)) (lf 3408183))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 925737) (lf 136352864600136) (lf 925737) (lf 925737)) (node (lf 62128917192781) (lf 720652915320127496) (lf 62128917192781) (lf 62128917192781)) (node (lf 15369609389) (lf 8560118010396182773810) (lf 15369609389) (lf 15369609389))) (node (node (lf 9346855575561) (lf 136352529055772) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 1116992771199516700) (lf 3825655849) (lf 3825655849)) (node (lf 1777875) (lf 101164465455116) (lf 1777875) (lf 1777875)) (lf 1135041812513980628)) (node (node (lf 1302559) (lf 92368640737296) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 9371864810638310735902) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305037) (lf 846774596413046804) (lf 15101305037) (lf 15101305037)) (lf 14093884494345342271550)) (node (node (lf 31338833158153) (lf 16107044892) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 9372081002112122585152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 846774597486788644) (lf 7449927719) (lf 7449927719)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 109962437656616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027432139) (lf 1004392885984198664) (lf 14027432139) (lf 14027432139)) (node (lf 132506789404873) (lf 130852890460196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 139652204838996) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 846770197561163784) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 130854232637496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 936836693155233932) (lf 1008913531129298998) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1414197357364789290) (lf 954875276826345500) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 8120967257) (lf 6272631653468280750094) (lf 8120967257) (lf 8120967257)) (lf 113643491687329514818043960)) (node (node (lf 123708011454623) (lf 927820693310242832) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 8855256905078282829868) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 9002947938064399990804) (lf 123709890896033) (lf 123709890896033)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 12684992683) (lf 131952938975276) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929432590) (lf 130852622024787) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855486620552901755048) (lf 8781587019075087368230) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112709673787531) (lf 15033172003) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 918821190502694940) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 104462731952136) (lf 1728659) (lf 1728659)) (node (lf 132507124957392) (lf 16376103028) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 116558232961156) (lf 927851487487967304) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211743) (lf 1135030259721961500) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 8781587005880947834894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040507)) (node (node (lf 95119098552453) (lf 9150359758868735950864) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 9372026947921477763116) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 103365502828586) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 909327) (lf 113262583201856) (lf 909327) (lf 909327)) (node (lf 53331750412365) (lf 116012436914256) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175161517) (lf 12617859114) (lf 16175161517) (lf 16175161517))) (node (node (lf 87420906365067) (lf 94568939094044) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015642841239) (lf 900814488306286620) (lf 105015642841239) (lf 105015642841239)) (node (lf 729171) (lf 90169349013516) (lf 729171) (lf 729171)) (lf 7852564565)) (node (node (lf 2080612379) (lf 1135023667417153620) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117047) (lf 7084369466302363254814) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 6789140490831622602772) (lf 1810525) (lf 1810525)) (lf 16980599029)) (node (node (lf 1035927981061849222) (lf 9298239956233342550032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 8855365002464456196160) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 15570567272) (lf 16443580645) (lf 16443580645)) (lf 3391803))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362444841) (lf 116561923440716) (lf 4362444841) (lf 4362444841)) (node (lf 53331750363153) (lf 846754804398145544) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080992568731861164) (lf 1071960077353467954) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1140957193) (lf 878307491057238046) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 918839882200645660) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 1044938477039058956) (lf 1777815) (lf 1777815)) (lf 8121147447)) (node (node (lf 10551960982613777367054) (lf 109960827043856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194305118368) (lf 9298113863140357341214) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980353229) (lf 846777894947979284) (lf 16980353229) (lf 16980353229)) (lf 140204578824383)) (node (node (lf 7046897705) (lf 92369580261406) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 8265069198701746569292) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 846777896021721124) (lf 15638257831) (lf 15638257831)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 129204227498123) (lf 123156577386536) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912724033677) (lf 116011094343692) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 846770199574429734) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42333143932939) (lf 13087637548) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825623061) (lf 139653010145376) (lf 3825623061) (lf 3825623061)) (node (lf 123709085524113) (lf 8560054936911655288840) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788341966) (lf 1044939579771912254) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10134659219) (lf 900827140743299136) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472877) (lf 1135019264605519900) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711885013) (lf 6789167509130851991566) (lf 16711885013) (lf 16711885013)) (lf 136905641238713)) (node (node (lf 123158188531870) (lf 1134986279256293392) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670172896167502018) (lf 8265042159511796252716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764448) (lf 134150351650836) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 105565330604086) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967695) (lf 1004403882979688484) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960523) (lf 7010564482205951082538) (lf 7449960523) (lf 7449960523))) (node (node (lf 774698310208405636) (lf 16107462768) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 1080950779503951900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 720654015100207116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 127556100358206) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 1117002671837872200) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956063) (lf 1144046255204073500) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 130851414065166) (lf 2056413) (lf 2056413)) (lf 16980599027)) (node (node (lf 8412490009117514285188) (lf 8855256889685120040976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 855781796473192498) (lf 1925283) (lf 1925283)) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449436175) (lf 136352327729216) (lf 7449436175) (lf 7449436175)) (node (lf 62127843434569) (lf 1728700) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980517093) (lf 8560172049193664806954) (lf 16980517093) (lf 16980517093))) (node (node (lf 113810124972175) (lf 109964249595932) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010591510958326464662) (lf 1080958476085461020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 93467883945996) (lf 680007) (lf 680007)) (lf 139104933028069)) (node (node (lf 10671579275) (lf 1135030264486920288) (lf 10671579275) (lf 10671579275)) (node (lf 139650863194294) (lf 8264961087021922041886) (lf 139650863194294) (lf 139650863194294)) (node (lf 6510321693) (lf 846767999343181844) (lf 6510321693) (lf 6510321693)) (lf 16980549821)) (node (node (lf 57727112241189) (lf 11543085084) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 8855392024062220468288) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 846768000416923684) (lf 1876165) (lf 1876165)) (lf 3350935))) (node (node (node (lf 900812294115631236) (lf 107212047613968) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583834157) (lf 138552156323916) (lf 7583834157) (lf 7583834157)) (node (lf 123709085573325) (lf 103364831543304) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 104465550524466) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 878307491728326696) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 1080969471201902620) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 9002947933666353479692) (lf 1827015) (lf 1827015)) (lf 16712130791)) (node (node (lf 88521357582479) (lf 123154966773776) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115624272032) (lf 9150666011339979096094) (lf 106115624272032) (lf 106115624272032)) (node (lf 1040479) (lf 101165002326036) (lf 1040479) (lf 1040479)) (lf 1148555359906676926)) (node (node (lf 92919941079177) (lf 109961766567966) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197963) (lf 8265096221399022469198) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 101166076067876) (lf 16577781927) (lf 16577781927)) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 131951999451166) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 8855446078252865290324) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 1071960076413943844) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 918841536031588368) (lf 9597722763) (lf 9597722763)) (node (lf 7583834129) (lf 136353267253326) (lf 7583834129) (lf 7583834129)) (node (lf 114912858284177) (lf 6789140484234552836104) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 12617973816) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114909770817679) (lf 1008900885470511148) (lf 114909770817679) (lf 114909770817679)) (node (lf 105565532897448) (lf 927851479636181020) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023575) (lf 846758103335731214) (lf 2023575) (lf 2023575)) (lf 17114783927)) (node (node (lf 8191075032088930599054) (lf 711647907975233552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 1098981673104474132) (lf 1826975) (lf 1826975)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 950367283447365652) (lf 14832738445) (lf 14832738445)) (node (lf 136904835899561) (lf 8560118003799113007142) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 12885450816) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825508373) (lf 139654620758136) (lf 3825508373) (lf 3825508373)) (node (lf 8855446076609906966672) (lf 855787292420718600) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211025) (lf 1071964476071067716) (lf 7584211025) (lf 7584211025))) (node (node (lf 1220629) (lf 1008913531800387648) (lf 1220629) (lf 1220629)) (node (lf 138551351550124) (lf 1117005965339246620) (lf 138551351550124) (lf 138551351550124)) (node (lf 761931) (lf 936852086116188174) (lf 761931) (lf 761931)) (lf 1121531563521802424)) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1044925284241702948) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 352271) (lf 123157516910646) (lf 352271) (lf 352271)) (node (lf 8781650092566125297862) (lf 1004407181917274154) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 7010591503803715354666) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107957911) (lf 900812289282998300) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 7010429357724455305228) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131123) (lf 127556503011396) (lf 8121131123) (lf 8121131123))) (node (node (lf 10671546515) (lf 1117004870861127756) (lf 10671546515) (lf 10671546515)) (node (lf 1040447) (lf 9150341752166807830558) (lf 1040447) (lf 1040447)) (node (lf 1728715) (lf 801728704534691860) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 88859811120682653817520134) (lf 9150449830861283524624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 8265042170506912530496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1540256) (lf 7852597349) (lf 7852597349)) (lf 3506485))) (node (node (node (lf 9740205152083120300038) (lf 3506557) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 925741) (lf 116561655005256) (lf 925741) (lf 925741)) (node (lf 53331750395977) (lf 14966833214) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174915757) (lf 134151828045866) (lf 16174915757) (lf 16174915757))) (node (node (lf 927828394321764486) (lf 123156241842204) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9076653868811560468630) (lf 918834384642424860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 97865930522636) (lf 581655) (lf 581655)) (lf 1135043461982863588)) (node (node (lf 1279072873654468620) (lf 1144052856904466556) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581121) (lf 8855301933377975222302) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 9002776801278559600660) (lf 6241755165) (lf 6241755165)) (lf 14093884496544902529118)) (node (node (lf 3825541157) (lf 13825064988) (lf 3825541157) (lf 3825541157)) (node (lf 7969930299079227113608) (lf 9150666030031676768320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 7010528450110397169700) (lf 1892455) (lf 1892455)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 94569274638376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249052438445024641036) (lf 9372062998708729348180) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 108807751488355205487820840) (lf 104464611000356) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403045515) (lf 1335324) (lf 10403045515) (lf 10403045515)) (node (lf 133602945163411) (lf 131955623329876) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556937) (lf 6789149491433807593480) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 114361557975096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114909770817673) (lf 918834390481076278) (lf 114909770817673) (lf 114909770817673)) (node (lf 136352328261800) (lf 1135017065582231580) (lf 136352328261800) (lf 136352328261800)) (node (lf 5973385289) (lf 765699907113009166) (lf 5973385289) (lf 5973385289)) (lf 13872496543863466164312)) (node (node (lf 8191210140077751713934) (lf 864770297587531792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 9298167911833444024360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 7674728321559367811092) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 113261241024556) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 14966816928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835670185) (lf 882808892198256678) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81000834017453136196747268) (lf 13826023502) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1387139474911428628) (lf 819741997224149020) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1745107) (lf 12617580552) (lf 1745107) (lf 1745107)) (node (lf 16175194321) (lf 13960183888) (lf 16175194321) (lf 16175194321))) (node (node (lf 10000416900) (lf 1144019869408149568) (lf 10000416900) (lf 10000416900)) (node (lf 4362592287) (lf 1080980466318344220) (lf 4362592287) (lf 4362592287)) (node (lf 1007691) (lf 8781505941087655018510) (lf 1007691) (lf 1007691)) (lf 2056315)) (node (node (lf 1466531) (lf 6715389541134645952528) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 9150539918246993887276) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 1044926383753330726) (lf 1876131) (lf 1876131)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 909351) (lf 139650191573046) (lf 909351) (lf 909351)) (node (lf 8781650092016033906830) (lf 116011094655026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 936852087995236394) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 17047249022) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 1134999473395925020) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 10738565132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131109) (lf 134154378182736) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282159239) (lf 1008922875703066708) (lf 12282159239) (lf 12282159239)) (node (lf 69823216672799) (lf 8855211861385427648542) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 1098966279941685268) (lf 1663131) (lf 1663131)) (lf 208915598884956)) (node (node (lf 1035927981128999074) (lf 8265069165716397735952) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 9150503900445091135552) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 13154648132) (lf 7852564517) (lf 7852564517)) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 532497) (lf 138551887888456) (lf 532497) (lf 532497)) (node (lf 53331750395921) (lf 846753704886501384) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980222125) (lf 9002839868166017318962) (lf 16980222125) (lf 16980222125))) (node (node (lf 1140973581) (lf 138551552344092) (lf 1140973581) (lf 1140973581)) (node (lf 8120639543) (lf 1135007169977434140) (lf 8120639543) (lf 8120639543)) (node (lf 1827033) (lf 855787292689154060) (lf 1827033) (lf 1827033)) (lf 1135043461982748884)) (node (node (lf 10551960965571011592206) (lf 94567664025616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421857) (lf 9150512888952648220702) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980386013) (lf 7010564470111323176980) (lf 16980386013) (lf 16980386013)) (lf 115457101795695841518534718)) (node (node (lf 57728185999397) (lf 16643981340) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 9371864833728054919240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 7010564478907416199204) (lf 16040927463) (lf 16040927463)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 112161460944936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980293) (lf 1004403881100640264) (lf 13758980293) (lf 13758980293)) (node (lf 132506789404841) (lf 134151425392676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 11275624488) (lf 13624500363) (lf 13624500363)) (node (lf 133052920774802) (lf 131956428636256) (lf 133052920774802) (lf 133052920774802)) (node (lf 123709085556881) (lf 7010528434717234380808) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374758) (lf 134152767569976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 936836693155233928) (lf 1116992774085738550) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1414197357364789274) (lf 1008918473160097820) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 8120901705) (lf 846766899428884494) (lf 8120901705) (lf 8120901705)) (lf 13872496543862660726840)) (node (node (lf 123708011454609) (lf 1008885487810871312) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 9371765739143089799212) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 114359142055956) (lf 123709622460577) (lf 123709622460577)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 136350985551916) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644899552838074382) (lf 1310803) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 15033720928) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638441930791) (lf 927828389891653660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 114358336749576) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 107764890763326) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 954873085252239432) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 1144037459110920220) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 9002947934765865107470) (lf 1827037) (lf 1827037)) (lf 1007731)) (node (node (lf 125905692598437) (lf 9371720687753653223440) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9372062976718496792620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 1071950180540858410) (lf 1892515) (lf 1892515)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 2886000655) (lf 116561118134336) (lf 2886000655) (lf 2886000655)) (node (lf 62127843434573) (lf 127557510332520) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980467917) (lf 9002866885365735079978) (lf 16980467917) (lf 16980467917))) (node (node (lf 113809185431691) (lf 100066497314844) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802505322675) (lf 918828887084204060) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 6567806579146423091212) (lf 729159) (lf 729159)) (lf 139104933028083)) (node (node (lf 237595) (lf 1144030866671910996) (lf 237595) (lf 237595)) (node (lf 140200686117023) (lf 7379517371482252951582) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 846766899831537684) (lf 6510321749) (lf 6510321749)) (lf 139105067245757)) (node (node (lf 1384489) (lf 9372026932528314974224) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 9150512907644345892928) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 15973220462) (lf 15638241477) (lf 15638241477)) (lf 3440955))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020234769) (lf 123158993305676) (lf 3020234769) (lf 3020234769)) (node (lf 62127843385361) (lf 8781289765007005958152) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135039063197843628) (lf 1098981675117740082) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543145) (lf 927847081589604380) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 12617613324) (lf 1728711) (lf 1728711)) (lf 8523800631)) (node (node (lf 86441664369572064459407374) (lf 112159850332176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 9371900839435329765406) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135030266232471756) (lf 7010591491709087449108) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 140204310388927)) (node (node (lf 7046766601) (lf 94568603549726) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 8855365009061525962828) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 7010591500505180471332) (lf 16577847527) (lf 16577847527)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 128654404575394) (lf 131952670539816) (lf 128654404575394) (lf 128654404575394)) (node (lf 14832771277) (lf 122608164110348) (lf 14832771277) (lf 14832771277)) (node (lf 136905372803301) (lf 93469628776486) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957921293) (lf 12215148598) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852204083) (lf 136355548954736) (lf 7852204083) (lf 7852204083)) (node (lf 132505178546321) (lf 8781415865796572561416) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144045712696983758) (lf 1071961177536184382) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 918839888039215168) (lf 10403094675) (lf 10403094675)) (node (lf 12886450348) (lf 1144026463994478620) (lf 12886450348) (lf 12886450348)) (node (lf 15101272265) (lf 846770197963816974) (lf 15101272265) (lf 15101272265)) (lf 136905641107641)) (node (node (lf 1008911880453079184) (lf 1143993478645252112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 9371846803936382615596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714698912) (lf 747687708834709540) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 109963377180726) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717255) (lf 122608164306980) (lf 131405532717255) (lf 131405532717255)) (node (lf 1958123) (lf 8781451913285289263146) (lf 1958123) (lf 1958123))) (node (node (lf 918813498284261508) (lf 16107724912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 1116979577059786780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 846754804666581004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 130854635290686) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 1135017070347386952) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 1135043453861691420) (lf 516151) (lf 516151)) (node (lf 1810587) (lf 134149948997646) (lf 1810587) (lf 1810587)) (lf 16980599019)) (node (node (lf 1026913085091496068) (lf 7379562399781945344016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 9150449851752004452406) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 11946688562) (lf 1990851) (lf 1990851)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 138551351017536) (lf 7449403407) (lf 7449403407)) (node (lf 44535523123217) (lf 1540191) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175112397) (lf 8560226092389193351210) (lf 16175112397) (lf 16175112397))) (node (node (lf 711647915559436422) (lf 112161125400604) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925158) (lf 1116987273641295900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974931) (lf 6789203536828359393292) (lf 974931) (lf 974931)) (lf 139104933028053)) (node (node (lf 86871821664394) (lf 1144037463741677664) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019871287656606) (lf 9297978755151535980574) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 91269397528596) (lf 6241820749) (lf 6241820749)) (lf 139104664395965)) (node (node (lf 3825541159) (lf 12214255644) (lf 3825541159) (lf 3825541159)) (node (lf 128107668971721) (lf 9298113881832055013440) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876133) (lf 8560036937906308562980) (lf 1876133) (lf 1876133)) (lf 3375425))) (node (node (node (lf 1138699) (lf 878288798419763216) (lf 1138699) (lf 1138699)) (node (lf 7583670289) (lf 139651667968076) (lf 7583670289) (lf 7583670289)) (node (lf 132505178595533) (lf 1044923083607834632) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 127555295051826) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417992845) (lf 1008898686447255592) (lf 88520417992845) (lf 88520417992845)) (node (lf 106115288719529) (lf 1116998268757737500) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023647) (lf 114358605185036) (lf 2023647) (lf 2023647)) (lf 16712130743)) (node (node (lf 105014166282391) (lf 131951059927056) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115490054304) (lf 9298275992726942973982) (lf 106115490054304) (lf 106115490054304)) (node (lf 778271) (lf 855787293226024980) (lf 778271) (lf 778271)) (lf 1148553160883421374)) (node (node (lf 128104447402149) (lf 112160789856286) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 8855392031758801862734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 855787294299766820) (lf 15503777959) (lf 15503777959)) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 136350046027806) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493458500) (lf 9371954912317672259668) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642281) (lf 1098981674178215972) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 1080971122617221136) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835160998084624) (lf 138552290541646) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 132506252353743) (lf 846766899026231304) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 7231979461982978293816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417976457) (lf 1080971124496269356) (lf 88520417976457) (lf 88520417976457)) (node (lf 1116998273120780456) (lf 1008916274136809500) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076798002143725928598) (lf 9002677718788222386190) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577781943)) (node (node (lf 8191210140627843104918) (lf 756683904920027152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 8855301938875533361192) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 12617678868) (lf 1843297) (lf 1843297)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 105564659515436) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 14161182740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 9002839861568947552294) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80999653353768227677749252) (lf 13087801408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7852204069) (lf 139654889193596) (lf 7852204069) (lf 7852204069)) (node (lf 8855446076609906933904) (lf 882808890184990728) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584161873) (lf 13154877508) (lf 7584161873) (lf 7584161873))) (node (node (lf 1946329093) (lf 1080971125838446656) (lf 1946329093) (lf 1946329093)) (node (lf 1564735) (lf 1135020364117164060) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 1071960074937548814) (lf 1007709) (lf 1007709)) (lf 9187586568371679461560)) (node (node (lf 1351843) (lf 7379454313390888255504) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 8265069181109560524844) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 11007164452) (lf 1925349) (lf 1925349)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 909355) (lf 131953610063926) (lf 909355) (lf 909355)) (node (lf 8191291231262545068174) (lf 1071979318270083114) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 9002839863767970807850) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 918826688060915740) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 81373255860236) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679253) (lf 8781695128555888640080) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159251) (lf 1135019269370642508) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 6715389548831227346974) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 828750302298963988) (lf 2056403) (lf 2056403)) (lf 1711436586065756252)) (node (node (lf 100616656707719) (lf 7600977371862391160848) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 8855337980866691924032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 12751994942) (lf 7047258181) (lf 7047258181)) (lf 3522869))) (node (node (node (lf 9740205152083120300036) (lf 3539325) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 532521) (lf 123158724870216) (lf 532521) (lf 532521)) (node (lf 62127843418185) (lf 13959323728) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980418765) (lf 846777896961245234) (lf 16980418765) (lf 16980418765))) (node (node (lf 927828394254614662) (lf 123158389325852) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515577) (lf 954863182198259740) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 846777894411108364) (lf 974871) (lf 974871)) (lf 1135043461982863572)) (node (node (lf 10478164980977407000588) (lf 9663905808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592313) (lf 9371810767442782191646) (lf 4362592313) (lf 4362592313)) (node (lf 8389369885) (lf 93468420816916) (lf 8389369885) (lf 8389369885)) (lf 14093884496544902398014)) (node (node (lf 2751766537) (lf 14227767324) (lf 2751766537) (lf 2751766537)) (node (lf 8560226109437932765320) (lf 9298239982621621616704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 93469494558756) (lf 7449944167) (lf 7449944167)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 100066832859176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249052440094493409292) (lf 9372081013107238862932) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 108807456308923179341512744) (lf 114360215797796) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 100067571941522) (lf 136353669906516) (lf 100067571941522) (lf 100067571941522)) (node (lf 132505178579145) (lf 8560036922513145774088) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 9003056044246666379320) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 720655664502898824) (lf 918841538581725238) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228276267) (lf 1144024264971190300) (lf 4228276267) (lf 4228276267)) (node (lf 8120901717) (lf 1071944681774759950) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164280)) (node (node (lf 106113677910161) (lf 900799095143366672) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747322053) (lf 7527091331768779194412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 9002893894868871446548) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 116012436684880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063176) (lf 12617826342) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000834017453136398098436) (lf 14228414548) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1387172460663029780) (lf 864777994168942620) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1728707) (lf 8781505937789120135176) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 15570796648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 116558232961156) (lf 1144021520621748288) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523358271) (lf 1144030862041055260) (lf 8523358271) (lf 8523358271)) (node (lf 614427) (lf 104463134605326) (lf 614427) (lf 614427)) (lf 8523849851)) (node (node (lf 3020234789) (lf 7600833256674315042832) (lf 3020234789) (lf 3020234789)) (node (lf 13490512007) (lf 9150593961442522431532) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 1071947981517602854) (lf 1925351) (lf 1925351)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 516111) (lf 109964048269376) (lf 516111) (lf 516111)) (node (lf 1712209) (lf 1044957721445335096) (lf 1712209) (lf 1712209)) (node (lf 16980517099) (lf 1044938479052324906) (lf 16980517099) (lf 16980517099))) (node (node (lf 2080497675) (lf 107212987154460) (lf 2080497675) (lf 2080497675)) (node (lf 135802102669479) (lf 1144006672784883740) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 6567779557548658819084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131093) (lf 130857453863016) (lf 8121131093) (lf 8121131093))) (node (node (lf 819742003734659206) (lf 1008922877850550356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 9150359766565317345310) (lf 8523341855) (lf 8523341855)) (node (lf 2056347) (lf 10738630676) (lf 2056347) (lf 2056347)) (lf 1711436586065756252)) (node (node (lf 1035920284480454790) (lf 8855364976076177129488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 9298077853035035983936) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1044949473497514064) (lf 6778560549) (lf 6778560549)) (lf 3506487))) (node (node (node (lf 110510650499205) (lf 3441023) (lf 110510650499205) (lf 110510650499205)) (node (lf 925761) (lf 139651399532616) (lf 925761) (lf 925761)) (node (lf 62127843418129) (lf 76974940848136) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135039063198040268) (lf 101167015591986) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1140973577) (lf 139651063988252) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558569) (lf 1144014369366392860) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 882808890453426188) (lf 1777863) (lf 1777863)) (lf 2023543)) (node (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691389089) (lf 9298086841542593069086) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 9002812830075578630164) (lf 14832804045) (lf 14832804045)) (lf 140204578889967)) (node (node (lf 57727112224777) (lf 16912449564) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9002812838871671652388) (lf 16577798375) (lf 16577798375)) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 368683) (lf 113260972589096) (lf 368683) (lf 368683)) (node (lf 13758980237) (lf 116011094310920) (lf 13758980237) (lf 13758980237)) (node (lf 136904835915977) (lf 6567806593440074252326) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 13087604776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 136354475212896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579089) (lf 7231889363602151653384) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796814) (lf 882809993186279486) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936836693155217544) (lf 1116999922186387510) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1414197357364723738) (lf 1080976068271767580) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 15101272277) (lf 7674593210272011567118) (lf 15101272277) (lf 15101272277)) (lf 13872496542763149099064)) (node (node (lf 105563922088080) (lf 1080943082922541072) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377247941) (lf 7527172396562072010796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 127553281785876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 138550008840236) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 1728672) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112709673787525) (lf 15033172035) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638307680295) (lf 954849988058529820) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995510293) (lf 127552476479496) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846332147) (lf 8781587032269226901566) (lf 16846332147) (lf 16846332147))) (node (node (lf 14228299908) (lf 1008916280780783688) (lf 14228299908) (lf 14228299908)) (node (lf 4362592287) (lf 1117024657037197340) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 114358739402766) (lf 1810643) (lf 1810643)) (lf 1007723)) (node (node (lf 774711505958748292) (lf 7084369458605781860368) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 11409817642) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 7449436199) (lf 123158187999296) (lf 7449436199) (lf 7449436199)) (node (lf 44535523155985) (lf 134154580099188) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980467885) (lf 104465013653546) (lf 16980467885) (lf 16980467885))) (node (node (lf 87420906365063) (lf 107214597963804) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642742935) (lf 927836086473162780) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 846770197829599244) (lf 974937) (lf 974937)) (lf 136905641320661)) (node (node (lf 253979) (lf 1080987068958376032) (lf 253979) (lf 253979)) (node (lf 140200551833759) (lf 7527091324072197799966) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 9002749779680795328532) (lf 6510321741) (lf 6510321741)) (lf 16980598973)) (node (node (lf 2751782949) (lf 10603446300) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906181) (lf 9371873836529263165504) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 16375873652) (lf 15638241445) (lf 15638241445)) (lf 3506491))) (node (node (node (lf 900812293645844612) (lf 13087408144) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583670313) (lf 131955086458956) (lf 7583670313) (lf 7583670313)) (node (lf 62128917192721) (lf 78074452492296) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135035764260307116) (lf 12617924658) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 5435957261) (lf 918841536971112478) (lf 5435957261) (lf 5435957261)) (node (lf 8120705081) (lf 954868679756480540) (lf 8120705081) (lf 8120705081)) (node (lf 2023635) (lf 9002866868873060663308) (lf 2023635) (lf 2023635)) (lf 16712130803)) (node (node (lf 88521357615247) (lf 113259361976336) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305118368) (lf 8855446048566051340318) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 794719) (lf 8560117993903508357140) (lf 794719) (lf 794719)) (lf 1148555360443678942)) (node (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 8855446073854818779212) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 8560118002699601379364) (lf 16040911047) (lf 16040911047)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 136350717116456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432077) (lf 1071979316391034894) (lf 14027432077) (lf 14027432077)) (node (lf 132506789388489) (lf 6789203551122010554406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143965709) (lf 13087719478) (lf 42333143965709) (lf 42333143965709)) (node (lf 3422855189) (lf 138554572243056) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353681) (lf 8560117987306438590472) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 12752224318) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 16913006781) (lf 954876376337989660) (lf 16913006781) (lf 16913006781)) (node (lf 16711950553) (lf 7674611224670521081870) (lf 16711950553) (lf 16711950553)) (lf 136904835801273)) (node (node (lf 1008911880453079184) (lf 6198817656675055681552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 7600977387255553949740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976446263456) (lf 765702107344224292) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 112162400469046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813078204559) (lf 1044957720103157796) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056427) (lf 9002812842170206535722) (lf 2056427) (lf 2056427))) (node (node (lf 7527046280383705464964) (lf 16643981347) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407757334) (lf 1134993975837704220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 7674485122781442850828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 134153170223166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563207) (lf 1144024269602144328) (lf 2080563207) (lf 2080563207)) (node (lf 4228309023) (lf 1144050653250650140) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 738678309751390228) (lf 1827019) (lf 1827019)) (lf 17114816755)) (node (node (lf 1026915284114751620) (lf 7527136352371890192400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 9150485880549023481910) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1044936279357980728) (lf 1990819) (lf 1990819)) (lf 3309873))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 368681) (lf 139650862661696) (lf 368681) (lf 368681)) (node (lf 62128917192783) (lf 1827004) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175112365) (lf 8781587021274110623786) (lf 16175112365) (lf 16175112365))) (node (node (lf 7600770206283894702214) (lf 112163272884252) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651925142) (lf 1144008871808172060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679959) (lf 846774595876175884) (lf 679959) (lf 679959)) (lf 136905641205973)) (node (node (lf 1279038238836817932) (lf 1117024662070427760) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139650863194270) (lf 9371765731446508404766) (lf 139650863194270) (lf 139650863194270)) (node (lf 8389369941) (lf 6567806583544469602324) (lf 8389369941) (lf 8389369941)) (lf 16980353213)) (node (node (lf 2751782921) (lf 12885426204) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035209) (lf 8855446067257749012544) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 1006739467) (lf 819744752043212816) (lf 1006739467) (lf 1006739467)) (node (lf 4362412049) (lf 116562057658446) (lf 4362412049) (lf 4362412049)) (node (lf 114912858316945) (lf 10738532360) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523751535) (lf 130853829984306) (lf 8523751535) (lf 8523751535))) (node (node (lf 114908697059469) (lf 1008913530189774888) (lf 114908697059469) (lf 114908697059469)) (node (lf 136902151184567) (lf 1135012667535654940) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826967) (lf 130851279847436) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 105014166282383) (lf 136349106503696) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 9372062969021915398174) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 882808890990297108) (lf 1843423) (lf 1843423)) (lf 9408965512754617893054)) (node (node (lf 101716168335497) (lf 113260301500446) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 9371900865823608832078) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 882808892064038948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))))) (node (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 138549069316126) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 9298239993616737894484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 12617809956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 139651802185806) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 8560027915313891016712) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735783) (lf 9002866893062316474424) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114908697043081) (lf 1144008874291871788) (lf 114908697043081) (lf 114908697043081)) (node (lf 136352328261814) (lf 1080973869248479260) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 81373390077966) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 8191210140627843104910) (lf 774698303697944592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9150449844055423057960) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 9002866873271107174420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 3020251149) (lf 109962706092076) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 14966489108) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 101166210285606) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000833945388945089052676) (lf 13423370312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852204053) (lf 756691601501437980) (lf 7852204053) (lf 7852204053)) (node (lf 8855446076609772716176) (lf 936852085713534984) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792662138960) (lf 1044949475376562256) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46731190509573) (lf 1116999922857476160) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362592311) (lf 1144027563506122780) (lf 4362592311) (lf 4362592311)) (node (lf 761883) (lf 12617629710) (lf 761883) (lf 761883)) (lf 1121531562716496056)) (node (node (lf 1368227) (lf 7600815242275805528080) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 8855364991469339918380) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 765703206855852070) (lf 1990885) (lf 1990885)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 516135) (lf 136351656640566) (lf 516135) (lf 516135)) (node (lf 8781650092566125297806) (lf 14161362986) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 101166478721066) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080514063) (lf 16913031292) (lf 2080514063) (lf 2080514063)) (node (lf 105015777091751) (lf 1008898681950502940) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 738678309214519308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867093) (lf 127557308317776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 1144026468625399884) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 7379472335485979164702) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 103364831641620) (lf 1728667) (lf 1728667)) (lf 208915598884980)) (node (node (lf 127005875314855) (lf 8265060158517142978576) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 8265060184905422045248) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 936856485370658884) (lf 7047258149) (lf 7047258149)) (lf 3359031))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 335889) (lf 131954818023496) (lf 335889) (lf 335889)) (node (lf 44535388905489) (lf 5239505895649074839560) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980418733) (lf 7010591508201761865778) (lf 16980418733) (lf 16980418733))) (node (node (lf 1187857) (lf 131954482479132) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 1008906378532012060) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038938879508502) (lf 7010591487311040937996) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1117027414004498644)) (node (node (lf 1279072873654419468) (lf 86871082516496) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028280) (lf 9150485867354883948574) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 6789203541226405904404) (lf 15101305045) (lf 15101305045)) (lf 14093884496544365527102)) (node (node (lf 7046766629) (lf 15033171996) (lf 7046766629) (lf 7046766629)) (node (lf 8560262138234951729288) (lf 9372026958916594040896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 6789203550022498926628) (lf 7047274535) (lf 7047274535)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 105564391079976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 1826899) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 127554355527716) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 133053122240674) (lf 138552693194836) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912724066449) (lf 91268592222216) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773452495) (lf 127555697705016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 936828446616682632) (lf 1008906383028650038) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1414164371210584090) (lf 927853678659469340) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 6510288969) (lf 10738581518) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 123705863954577) (lf 918813493921284112) (lf 123705863954577) (lf 123705863954577)) (node (lf 112713432342661) (lf 8264961094718503436332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 107762072190996) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 11611234469) (lf 123156845821996) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465358) (lf 122609506451536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 104464745218086) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 95117487743115) (lf 14228676692) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 900806791724777500) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 9002866866674037407752) (lf 1990867) (lf 1990867)) (node (lf 16175145169) (lf 15973449838) (lf 16175145169) (lf 16175145169))) (node (node (lf 14228299922) (lf 918844288233209928) (lf 14228299922) (lf 14228299922)) (node (lf 4362592311) (lf 1117015860944044060) (lf 4362592311) (lf 4362592311)) (node (lf 1007643) (lf 8781532962685419290638) (lf 1007643) (lf 1007643)) (lf 1024123)) (node (node (lf 88255274378863047984037892) (lf 8855211853688846254096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 9150666019036560490540) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 11141382182) (lf 1990887) (lf 1990887)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 909375) (lf 112163071557696) (lf 909375) (lf 909375)) (node (lf 44535523156041) (lf 116011631607876) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175161549) (lf 1071960076816597034) (lf 16175161549) (lf 16175161549))) (node (node (lf 5301854223) (lf 92369915805724) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841255) (lf 819749693805658140) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 846766899294666764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 134155988795496) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 9371720695450234617886) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 6567779561946705330196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 208915598835804)) (node (node (lf 8486322021408760414342) (lf 8855446040869469945872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013061) (lf 8265069192104676802624) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908965) (lf 13959954512) (lf 1908965) (lf 1908965)) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 3473791) (lf 110512261177481) (lf 110512261177481)) (node (lf 925713) (lf 113263388508236) (lf 925713) (lf 925713)) (node (lf 62128917192777) (lf 720654014831771656) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135039063198040236) (lf 855787295239290930) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 5435957263) (lf 774708756708950046) (lf 5435957263) (lf 5435957263)) (node (lf 66524816023607) (lf 900825483422728220) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 936852085981970444) (lf 2023641) (lf 2023641)) (lf 8523817079)) (node (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557171361) (lf 9150539910550412492830) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353237) (lf 97866467393556) (lf 16980353237) (lf 16980353237)) (lf 140204578889919)) (node (node (lf 3825541129) (lf 17046683676) (lf 3825541129) (lf 3825541129)) (node (lf 5302231115) (lf 9372081006510169096264) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 352267) (lf 116559507521576) (lf 352267) (lf 352267)) (node (lf 14027432133) (lf 1044957718224109576) (lf 14027432133) (lf 14027432133)) (node (lf 136904835915945) (lf 6789167522324991524902) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 3825623077) (lf 138553498501216) (lf 3825623077) (lf 3825623077)) (node (lf 132506252353737) (lf 7674611221371986198536) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 936853188714823742) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1204243) (lf 900825489529700416) (lf 1204243) (lf 1204243)) (node (lf 1414197356559417370) (lf 1117004865827602460) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 14564368585) (lf 8781397854696597929998) (lf 14564368585) (lf 14564368585)) (lf 136905775554793)) (node (node (lf 123156108132496) (lf 1116971880478375952) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289221) (lf 7600959372857044434988) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 130851816718356) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 12684992677) (lf 139649520484396) (lf 12684992677) (lf 12684992677)) (node (lf 114912858267791) (lf 1826976) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052578913616040) (lf 6789203553321033809962) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112711552868493) (lf 15033983072) (lf 112711552868493) (lf 112711552868493)) (node (lf 93694038668630720082395158) (lf 1008893184392282140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 130851011411976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 114361960628286) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 1135039055815114780) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 8781695092272004923406) (lf 1810635) (lf 1810635)) (lf 17114833147)) (node (node (lf 1026915284316102818) (lf 8264961079325340647440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874309) (lf 7600923349557583544374) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 103366039699506) (lf 1925315) (lf 1925315)) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 7449600043) (lf 131954281152576) (lf 7449600043) (lf 7449600043)) (node (lf 53331750412361) (lf 1540179) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772262573) (lf 7674728333653995716650) (lf 15772262573) (lf 15772262573))) (node (node (lf 113809185431687) (lf 107215269134364) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505322663) (lf 954857684640038940) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 9002776796880513089548) (lf 729111) (lf 729111)) (lf 139104664576213)) (node (node (lf 10671579283) (lf 1117015865977405536) (lf 10671579283) (lf 10671579283)) (node (lf 105565935550622) (lf 7600878300367170224158) (lf 105565935550622) (lf 105565935550622)) (node (lf 8389402717) (lf 90169885884436) (lf 8389402717) (lf 8389402717)) (lf 16980549853)) (node (node (lf 22542605918217) (lf 11274616860) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 8265096213702441074752) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 6789149506826970382372) (lf 2007269) (lf 2007269)) (lf 3522875))) (node (node (node (lf 900812294115631238) (lf 89619861569552) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4362444817) (lf 136353133035596) (lf 4362444817) (lf 4362444817)) (node (lf 114912858317001) (lf 828750301493657608) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135039062795190444) (lf 9002866889763781591090) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 5435957257) (lf 864783498371137576) (lf 5435957257) (lf 5435957257)) (node (lf 8120639529) (lf 1008911876090232860) (lf 8120639529) (lf 8120639529)) (node (lf 1728663) (lf 104463000387596) (lf 1728663) (lf 1728663)) (lf 17114800375)) (node (node (lf 105014166282395) (lf 116557896908816) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115624304800) (lf 9371954882630858309662) (lf 106115624304800) (lf 106115624304800)) (node (lf 778319) (lf 9002839851673342902292) (lf 778319) (lf 778319)) (lf 1148555360443547838)) (node (node (lf 101716168335525) (lf 105563719991326) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772278987) (lf 9298167931624653324364) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 9002839860469435924516) (lf 16040911015) (lf 16040911015)) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 138549740404776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832738501) (lf 116011094409236) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388457) (lf 7010564480006927826982) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217707533) (lf 12885426211) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852154917) (lf 139654083887216) (lf 7852154917) (lf 7852154917)) (node (lf 8855446076609906966728) (lf 9002839845076273135624) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913489) (lf 936856487249707076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 954870336271843392) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550124) (lf 1008919572671741980) (lf 138551351550124) (lf 138551351550124)) (node (lf 16711885001) (lf 8781415869095107444750) (lf 16711885001) (lf 16711885001)) (lf 1121531563521933528)) (node (node (lf 123158188531856) (lf 7084261372214724771856) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412670170696942895236) (lf 8265060173910305767468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 828752502127525924) (lf 843877) (lf 843877)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 352295) (lf 113261912113206) (lf 352295) (lf 352295)) (node (lf 131405532717199) (lf 1004407181648838694) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925323) (lf 97867943788586) (lf 1925323) (lf 1925323))) (node (node (lf 918828891648401546) (lf 16644333688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091763) (lf 1144001175226662940) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726246480931749908) (lf 78074720927756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 9002947964452679057476) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 927853686511222860) (lf 3691241495) (lf 3691241495)) (node (lf 8523341879) (lf 1144052852273938460) (lf 8523341879) (lf 8523341879)) (node (lf 2056415) (lf 747685509006147604) (lf 2056415) (lf 2056415)) (lf 17114816747)) (node (node (lf 3691323431) (lf 7600923328666862616592) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877828) (lf 9371954895824997842998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 12349341752) (lf 1597603) (lf 1597603)) (lf 3375413))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 532525) (lf 112163608428616) (lf 532525) (lf 532525)) (node (lf 53331750412305) (lf 1071979319612260414) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517069) (lf 114360618450986) (lf 16980517069) (lf 16980517069))) (node (node (lf 927820697673220230) (lf 116559171977244) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076626847213796245654) (lf 864791188308672540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778263) (lf 7010564465713276665868) (lf 778263) (lf 778263)) (lf 139104664461525)) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287656606) (lf 7600923336363444011038) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820701) (lf 6789167512429386874900) (lf 6241820701) (lf 6241820701)) (lf 1139548161054572732)) (node (node (lf 7046766631) (lf 13422362652) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906121) (lf 9150593972437638709312) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 6567806592340562624548) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 2885787659) (lf 878301992559493136) (lf 2885787659) (lf 2885787659)) (node (lf 7583834153) (lf 123159127523406) (lf 7583834153) (lf 7583834153)) (node (lf 123709085573321) (lf 6125057697579801018376) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 134152364916786) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417992841) (lf 819749701120606252) (lf 88520417992841) (lf 88520417992841)) (node (lf 136901614297257) (lf 1144019866924613660) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023623) (lf 134149814779916) (lf 2023623) (lf 2023623)) (lf 16577880247)) (node (node (lf 105014032031895) (lf 138548129792016) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 7527136365566029725736) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 936852086518841364) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 128105521160359) (lf 116558836432926) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921869) (lf 8855446074954330406990) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 936852087592583204) (lf 1908841) (lf 1908841)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p37481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416642887caa0af1be437a85c0a0ab3bdc8014fb99f7205b2803c85d10b61d2a7fdc3331ff6401a829c68b088541462c08353030a15343bb501da03a1e82827c4390d29413639f873d0b81412e01c812b00320302824c4af0e7a1af2823c0d908894116255856d0995410e25584caa0830e34263503f88fa0fc4212503d8b9e19ba81dc097021940e625584c6a06f20cc4184f9b8c761aa47cd5035823a0a3203cc15302c101de03b800700f140ce2b5875e9f9f186c7e74f758bd6173c7ba50318af6031c0b8502f813a33ca816c4d70b1540ae1448e74a0431bdc2c086d30db21cdc81050298af60d040b64fd589523f52813c82b10ba216c812c72f0e91408e1448e6ea0431dd480fc6830d0e170280bc579202d407643488289fb315e47ec501b8b060d3c80cc1490309405e2c5882910d23f663d088671fb13fde2bc8ff69fb715947ed4fff8afa3ffa80ac15901a2060a809cee120230d9c807c83110661f82806c51f0c4a1c9a406cfdd1019402e414900990d2219a803c5790de60ccc3b2500590523b82801c5790de60d2c3b24fdb86723f6a800c6250d613ffe28c85670b313ff63b28ffb90ce21a43ed83669ff319f43b34ff78aae3ed47f0885b09aa2174415858a9feb0554397857b027e0a2419e83130fa221743d1816c9fe70cec73c4ff18de60ccc7f04fef8de63f827ebc57d1fad3fb61d483e89fd7217442d4fe98af60cac0aa816c9fcf217c40784bc8fdf203442e87ee9fcb3c1c770480f90a2203a7f1c4a90a1212f478a8ee09fc315e43968fb50eca3f7e42d8fdd90ba21aa7edc5790e5a3ed442d885d0f4621ac7ecc16d09ca1d927ebc51d1f813f5625e880f10a21e640b04fd38bd61dd27e8c7490b163c1e783885a9f9f1bdc2c0860f0b821cfc34187749f9b12ac36e86430b813f2e35f87489f931b4c36c85c08f5320cc3d44fc78df61c8a7e2cf0902c13f0e42e87969f8315ac2cc4fbf8a061c8a7dec70f1f7720c4419885286630cc47718fb986ce1e8443487da9f6f160437b87769f6b1cb43a44fb382a23b8c7d8c1611f5f1e847d6c8690f2919de2be86769f5714643914fa982b206120d7c02f035d3e9e2b6838d09913e960438d809f4717ec2fc85049f43191c3494f878e061dda7b9c1a70bf63dca78dc1a71e360b3428285fb1f0d3c6e0d381cb060a1be478d4f9f8b6a16e40908292898b177426286ea9f3b173c3174f9b8b9e19c210fc641010e08cc10f47b98f721eb27ccc7590bae19d27c0cf8104793e5e2fb8692818702442a740bf817e00240614f958a3e14127a4c5f70c8e3d240e84f938c82086a7a0c1ab1e813e462ee86e29e5f13b42778f2e9f1f17ac3494f8d82fa0d5a7c5c56709953e2637d851f0c561c927c3c05703993e16046821c9f07001c06d4f81882a108c2a74f7f8bda170214ac1ab0b5a16d40e8801305293df60d58011003207442d782949ef701f407580a49ef3145c2824f77808213140994f758d5218c27b9c057039d3c6e2fd85048e53010478d47218e4213bc394483b909220ea7b8c63b0cdd1e3e42b878e9edf16d4349477f8efe00127b6c5db0cdd3dae324854e87430dfc21083a09dab069476a4f69883e104c2a74f6786fe0e827b2c0570a093d8e2f586309ec317ac3174f5f834a00ec11a81b49ebb01440e647b990ae1ee279ec1a51e791ed642a87b49eb7069402185e103753d661c08053088217d41d94f578cda3d5631e863f0a9d3d4e31d86929ea306942ef86b7037a002c1484f4f8c820872656c1a519593d361bf80430bc20e727a5c6410ce13d26008821c8f27209c3c94f478f221fa642487e89e8b069402185e103711ebe42487ae9e87192c049821e9e83047479fc6b705253cf62ef86b70526002c0de4d818c8e0872656c28d051e002c2d381bc8cef159c28a85968ce719cc2d2867681c721a43d040e181c200440714c9b9c020aa46c04c93992609141208cac9927326c1278c929e77084410585d50c593ce6049854e9e6f1adc2e886e09e6b170434486709e67023432082209e6317dc31d869a9e5f15f42c987750a92110a3f9c8450fe53cb62be851b0932165a31bc9f91406180c50246358c6e168c31a4f2b8afa12ac28a8504990f077c0ea8c869e5315f428e85989e4f15f423c83f108893c0e2bf8f029e4b0f541e485049e47191c34a4f218ee61a5a78fcef103163c760ac802287d70eac1d681d087cb0fac27683e49e370dfc26285dd07413c660638f168c871914321854e9e2f032c4fe4f1590563c4e42e880c9e23056404a4f0f82be3c3640788510f313c2e2ac815f0b123c263cb8f0790ba20aa403c3ef080d1dbe2c085050ede153a3c1c783100d3c0628d857d08fe3c0429b859489bf139426f87649e0b15fc1d483f108ee1112781c3a908913c061d4857d08fe111277fc57d091615a42ca4efd8d760a4a34cc64704411a5e34c85ad0d2d3bee2bd81550e6205bc77cc7651def1ea441988709deb054c1894ef38122087a778c14302ae062a777c5d10c593bb617a83668ca7194c332c6650b813b8e2bd81511dc53bae32a86670b813ba617383271dcf0a2415d4ee585120ab2771c3311db93b862ba85090aa6162a76fca5905ce291a76ec13f02d93b6e2aa846b080d3b6604280890a9d3b5e2dc85a51dab00fc0de4ed3823a0a42768c1a1035d) (ReplayFast.packedGroup 6 0xa42820c5170ada41023b4c5790ed143562b790d49fa716047e9505f8afa417a7d4c5831f51458e0c990a4a06b06ac81a4fc18b023f027c2c1a91f093e2617f8f889ebb069c7ae4fa583523e92799c1a91e653cfe0d58f3e87d7069c1f551618bee3c8a77ec1ab1df91a660d48698837b06940de41bb834a06ea1ccc37f07310e7e1bf839e8d7b12bc35e4ef383523bca0dbc1a5036d06e60d281b8836b06940da41cf834e073a0e8c1a703a1166e2be859a8b3315f42cc45978afa165a2cac57d0b2907360d381cc8397069c0e541c9834e0722267c4ab099d132625584c8899b12ac26643fb87060fea1cdc37f07350e761bf839c888b15fc222459d8afa16721d9c381076508860d48220843706a410d421d83520872223c57f088d110e2bf8442889315fc224444b8afe112a3bec5810ef91dd62c087748ef316043bc429383560a4a148c1ab05210a360d5828c851f06ac1474ed383563b4a0c4c5830311060e2c18182830b160c0c241878b06061a3bbc5810eed1dee2c0877aa28b146c8a2515f8e6e3eda8aec3512161412637e9048843f06a410f4f4383523d0a77fc51b1dfd3bc62c18ef08317160c0c5515b875614128acc3a909060fa28abc51f22ab189438f5153a1261c3a8a8c10b00ed435625586df21a93f4e3808fd2a29f1b7c36b901ea29b1cdc7c3514b8c9a42428a4c57f075214128a3c2a7055237c285dd0970f4540562c190149fcf1b3c7f347a18f4221a485d51458afa15a42458596a28715f428f84970b39216e42e885b0f2f1594812458b8aca15d42c5882b10ba1e5c8a0c56500f144ce3679132a27f054482a513d90c61ff641987fc9fcf12a42b28fe6a277204c431506b8afa41aa89cc5d50c613f9e3a481291fcd44de06880d5004544d643487a1210d44ce2b290eea26315d42c5512f82a2421a896c6c71fa31cbc7e8512b90ba216c3a45129909a1c2a7ecc1a51fb1449e0919042a0c3142483051258e761ce42e047f190a21fc2891c6a90e4141a632c9068a24320d403c879f8fca1e7a88ed11d1449447e2b5907ea23b0994505511b8ad6423a5cfc44f173d42b62bc873121594466389884b10cf21a42bc88670ec9445e2be8fc0a0c3054c2ac85750e6241842c551159f761c4a889c86910ce4172888c82910d2219c7fcc731068615e47fc505d8e624172887c6f3220e3f7685f87d19fba1f42886c5590e62442e0a98345202f405c884c4d709aa3be2883c731067e41ea862c5790e621bbc38990c5109541fe2be818f20fd44162c0868b0eea1de43818356a20714443988345202d411e2c183a90906411a880c82b10ba1e5c0b14f878b060d547c350ff8b061a2c06c877509fe41ba87ec7ff0fd942fe3988579217d43ee05a8022897712a425d50c7813a058a263c5110ab21bbc3988579218d0e462639041072219c287cc57d0b32165487bc49d03291f2e3d288510f960af287ac63b212143ce09184cb8a32132a7eac55f1fa943c639385ef0a0943be0948fd4a1db1bdc39150eb825205823c0c2a102c1001600288270f0136060d48d80974702745d14b8d935602745c64edd8af60d2c76e50878af6421a829c3a920a5204e41988128fff21a43ff50e984fe09f44d750e780ba289a7a7c1a91e9d43961a482bca1c71c7c8248fcea1c314bc2928160a1bf19e480044cb8956132a86ec4a90a1a04a4366855f0979410625590409f4f12ac7d3500f8aea42148078eec908721144214fbf89e23efa86dc54f0c9a197c1fd50d98df2183c38f50d78a0a1c7c31283b2a1ab0e4426344cb8db6132a869c7c710510af60df82bca1a312047814fb98af63ee2867c70f05b70b6c42d50cd86aa3a72865c3451df315e477c50c9a1461c3a7fec5791ff9431e2c58829218b21a443390bea1871cb4860c6c91fa142fe1a18764a17b0fc42a74fbd8a223b843668fbca10315d42ab872d210142ee3ca8162a17304a42af86cd1fa90b6e42e884c85b30b6428182daa16f1e744198862a16b1cbc859c6c90e913be677c816ca1631c0c845c581211542be25486c7097942b6377832d1ff942ae21c80e0a1530ca41b35019824601e2299c53b0a664062853c5751f8a4212852c57d20fd428e789884ca1431b34387509f8dde3f8284ec15521353f462ba85110aae3f4284dc2bb21330c4c3e4c7c9212f21743e8509589520e1c25c47c790d21f1a849d0091095205e434881709cd424637e87010b81400e2979002a11f15f424b851b0b291f8e3f287e2a11b21bc402c84510093b6e76d852d02c5422e39b8776a113027466550558af60d2c82a5087868e3b72773c6f105d63b9a842c5110ab2162a841c5750de21cc419f90818eca402c2c5507f893a166a418c2ef0aea14442ac858b106220cc3f0907d864e0d9a83dc2891de941e628990778c061c4a83ac579069a3fe22c3c50f08de161a839c0d91e0941c62f88630a0df1224224506d8e5a400a835c56909221652834c64d0b8141762bc86f320b93f662ea81b69f5b0544396834502c23eb47ec50678b060d3c80d8fa902ae008a82ac72d20aa3b72832c50f08e21622265c56f0995418e3989060a05b1f6c3f0886910661e84418902d02d93e2e2558f8aa0c30cb42bc90608f571f943d55061905221a43e78867062a09143b3505f8ad2124c2cb505d86921d9282dc54d0ebd)) (q (ReplayFast.packedGroup 6 0x111a960c0371ecd4afe1c1854ea57b0bec1b952a3a54644c2818c34d20614aee2a98588a5731a2c22152b7a03a3b8295acef70ed11b6639b86f722be1dd41b690ed0e4e1b6436985eb25254ace3679024a56317ac82652af8a06062a956c899112e1bdc9138a2306a24aae17e92a98eee1dec87687270e7e1cf42f585d10b814a9e1a39030a54b41343ba52a3867a055441480e322cd4a860aa929f868205ba94ec155068a1cc480b529b807606f294cc6ef0e1d4a5e2eb86e6a52b175c949c63b0b814a46381868f251143a680490e8a51f3d1c1be522181924884217528d8c561c9a945c0c902d54a261a8904d0eed4a1e5168509145d4a163f587b2a5071a3c34685c0a50317641ce527f8de20bac388527d8eea1ddc33c832524db49b42184edd82a23b7293dc15102d949e61d98504a4ef04a46c25193827e464a93ac4b923621032939c55b100e46c425c52718ffa21c2851d0a30e1549be40f87f6a4db20243d5816ea4d71b3c0948d82a4531e5407187ff245205aa934c0c702dd499e7568eef8ba23bbc932c5af0dc5498e2ee8398a4c3217c3cb525f9e1244c292ed0372261496e35a86e2a4b3197c32c839ca4af020c05c525585d61c3a929c3a90885467e7e18feb233d49462b6904509921afc1c2917ca49f14ac204524d82a20582925c863249340dc2c652478d161dd28a5c659229549161f7881ea48703240b75241874a45ca8d5c5530a12118c1c391aa9f8b14247e28588a36f46dc25e523f8bb20e7a91ec05103a148ee37b8726a47340742c452378e6e48d637b8774a467160c27f84f30efa05dc2a752318c461702375c3a50dd548be2f08f66a45b1bc47de522b900a20ba914c4e30859489e19e815522cd489637a828ea44719ec218842f09c64886296816aa43f0ea4251521d8c7619c2833c51520cd486e026820ca433146c24b859ca42f15a4794521586aa0612909c6270e4148462f58694a41f0324424520da19212f2905c03d073948268f0886ea40f10ac8468762a40b020c05e52038a060612900c1c70e0a17f28ffc6fb0e4d47f638183550ef947ee31586230739464e0aa9192a3f3012403951f78e5a47ae37791eaa3eb01cc8f9c013025547c640287a6a3df1cb43b151ed89ca1c3a8f5c67b0ec547a62b58594a3cf437436690c8a3cb14ac3b151e387260f8a801c0e32012400c76e468587ee1a1422151e1900a10ba8efc72d23bb1bbc3b151db806601ca8ecc01902550f161e287ef8fde12e28ebc08d1b01475639891d38dde1d928e8c6810ed1449e35f9126887f190c21f83faa39f0ea422251cda1b244943af51cb8dde42028e4c3a508590e6e01b839aa38f175c33751c587e6153a8e1c08301813f8e0a58fe2a38314742ca51bf8aa61b1c7708f159e2a12e28dec7550a9d46ee2ac913102a220a4071816aa2b301bc8ac51b9a01644c28acc51f0c5645628dbcf13105644c28dad08d085546ce1c384bb080a46c63fd8810a35f1f1c77351ad886242343b351ab89763c4c8d4c82b0b11211e41088708f0710ac3538783108d469e2ac8078a34b050c01151a38dde46863968764a33f43843a44d49870e35228cec5dd0739466e85184b8a3330fc422151978ad6166a375c67f08611b9637585a70dc9465628e859ca3271cc419e8ef88f733b443dc8284a32317dc0e8518f8c861a522d0c7370ef1001600285a0a31b1ea4438918b8cfa1da28c4c7030eed461e28d8594a30b174c1ce5183810e03028bed17d0e1545ee2b385150b2945e6411917922f60e1435f84cea303010c2f081bca2ff3eec1c5517d89c20efa8bdc6030e2945e63f888230c060efc2708712a2ef1a2c8bac7370ee9453e8a78774a2e70fbc2155171880a14ac3a5516f89fe1c9a8b6c041073945ae1f88444a2d319f41a48768a20b10442a751038ad21652877c67b085543a63969074a1cb174c1cc50cb8f621e4c05650859e6a1ac2841c6fb0e4941be1d483e0a0cf159c2cc5065806600dc2645053872a40e2816c12309993f8e0a280229f9b114c7d6c40508561ffc3fb4f938daa3f321c8c4ab07213cd631d8f349e9343fc8824f1f8abe43ba785c14920cd3bee2b28fac9dcb15d48164c878b063c7a434c5751e1521760aa910290af1bcc87248558aa63f8a428c5112105213e1738ee490930d1477d48458902414a138c27121d120fe2bf906e906f15d483241af8b9a06ba419c5651f69209e2ba9084904b06a47c947e583523d222c7c1dd190d05be2bd816e871715d42c7437d86fa0e2a216c577085912f625484bc897312a425c44bf895212fa2c6c5750b191d962bc876482e715ec0b9416b8af605aa0b8c57b02e11d9e2bc87668ec715e43b1476b8af21daa219c577086510c62bb8430885715dc215442f8aee10ba3ebc7e50fad1f163f287c4904320cc410479d90661e723fac8330fe91e2642487888fcf215c3f347ad90ae1eb23fdc8450ff5206e428881a90472144427481d90ba20723fcc85d0ff11f0642e87c0903f21a440f47cf90d21f3a3ecc7d9107d1fae3ec87ea8f17209c3c5477f90aa1dfa2d0c8370b4114c6411853090432094298481f903e14c240ec8210a61139e40e84e69037206c27348199032139a0e1c6ef0e62055486541a38346070a2c3c5750b0d459e09f816d8af605b22c4c5750b11459635b811f0586) (q (ReplayFast.packedGroup 6 0x17a623283ef074a43ba1c4c56926a50aee37982890f910206546808113d50ab655086cf1b050206523828902a604a42af84a9117a230417282ad0d7e1b3c36286d1154215ac88b92a709de141c5349355154615e437991070e620cfc3eb87d30faa2084439881520b21e743b584bb05720aec0b285e90c720e2409d814101020012156c2890252157c15687bf0f861f3c4099107097a2a8c2839361222e4d1231bc57d025e0c0417d82e50e22216c28686cd025243744058f1301c621349a3936126d615ac88b87370b364a9c27484ef26aa422c3ba83250bae18ec35586e70b5e1a5423c84350732153c0a78d4924fe459c31b4d499476352451e536b8e220bec180885b0d9a4d96094812f26c94d1e094855f0d9a4d1a42dca4110b61afc936856b222e13bc9aa8ee7a21e2a4242dc15314820b9442d8a8f0ad6445c2cd92a709de141c2268cb915221cdc9b0877513fe19e477386ab090e2a2c9b4c26f12ed216e0a9872f26ce27fc42d886b26c24174548536785120cf484c934ca68f14349a3534f8252157c28682e50d9a0bec9a3d2ff24194ab6243859a9dcf29045318a7d027e0e941a393469a7714342898a628e230bec17289e513b6143436686f10e22486496889df13c2156c9a7471193ca1b3428682fb13b60b94388813f13aa32e49b089ee8e230bec4ed86f113ca1b34286830105ca1c444f7870f10961f1c956471193d22794366850d26c22754388860313be146c88b859d0dca126423f896513c603240708d3a8e234d844ea86f10e22212c3e38ee6a6ab1cdc9aa53658dca36629b1c6f10dde2bb25fec67f17f94d86901859920a313bc2789050a40714ec29c835324064d7e1a98776a6bb1b1c86452d18ad24b429adc49900de146c1f453598a3612642ce53578d8e37529aac75f06d2422a9a9c4930b354d46397874aa69f0e1c864d0c909714d3609f8ee6a6970fec2a753498f521f329a3c0cf259205ca9a2ca0515420a240aa833d0aba1b3c9a1c72f26830c4c3e7874d90b21d3299fc6cf1b0d49d62ad838724e94cf63648fd09dcf0cf4773533b8aae493299cc82110c54cde3728dd4a66b085472a53338e7e1df2998cf4f199d4cbe3d78790a65b3ccc11e532b8676085471c53298c52126c1f2532789e21662926c6c9249933562ab8850999f333c112822919a9333e6f08227199d4c9608c814ca64700fc990c5df03794c7e33e8ebaa63b0cf46dc43db8a220f6a98dc52522614c663b4900b0b114c5e09f8a0487b7143454443cd87b60f3428253158bde17b428253138aa612f2988c5090a162992987ceb11cea0a7c703486790ce1622986c5db047206f2985c5830b020d82984c55324194c1e1c384baa60b44ec7da51538d921cb48a98764a6071c3c980cfbb0b114bfe37786f114954bf60648c6ea5ef002410e5273870e49ca96bc4850b354b5629385251df14b46248859aa55b0cfc77352a78a361662936c6cd0d922a3a926d0cf21691f2688387c9057532e6378915320b931be65c80f118dd448e23a858c8f43156492643a3874628b2206d2c107c10f160a9816287474b544ec8a250abe10340c98191146225ac4f981510f4228d488d8a270a160e8c51b912314460f1485c8a32a247446c513850b0ad615ec254813f1dba1bcc3d187a51e26206c1d28a2b090a470486e8a32874706444f9819312d6226444b915d2246288c51986cd07451e860a8896b0abe1e84511926d146e0f1451986c70dde439e39683450f2e3f7c3b243c58a3a4b7c17e86fb20d61afc80687271452289c2ff8627070e119c2858a0b21ce0f12936c70306a21ddc3bd85390cf21a2c8478a2b144e031c1a083a508b649b23d0c1510abe1e8451986c70746415451b43a38de2143409f857b09524a1c3d187a51e26208c40d84b907460e149538a270a36125c1f085ff0c521c441788a0aa54f0e8c1d28387145628a4242868b23314a1e09f92a68f4304fc0a8857b0abe12a428e906b145202743d08a370e5a0d2c76e86f30f461e943d4881d10e20fb41f7876b145619e4242844307460ea440d850b144d1e860a887a1255910364ec92d5144a4b442068a3099f3197c514440da50e28bc2af840d0d7e33e28dbc2fd0df64032433c867105133e609491b6881b4a1c517855f0cbe28a4770882b0ff24b5c0c6896b017e11ac04e840d08120e1c29683ef144e33e443452d78abe4a1c51792f71446457451b865f14523b844158f131f8620a42ba84a913e6054409492d709754bee398881ea5ef157c97b8a3702a6441c094816125f31e743ea4cf9945612dc2408cf8a5ef226444b9123146604d60a990b8825f04d4005812ea243157c8908ee0a5eb12f43e2c8150f8a0ab2979c6c70e1d4bc641492efa01242fa976c51f0c4a0f82975c5f103a14ba62af8ee110563f0c92652e78f2e3fac3d152e5801201ca971c3411d394b8637780c710914b5651292d5032609bc4b552df8a3a3f1e17e8fc6a5bb207c3ca51b38a1646ca36cc51d0db14b5696a8a2ca5b719f46cb52d9807602e296bc73102be100440f52d593b24b547708a2ea5ab20ac7e1855f02a643aa969c1511f62489a968d28713b228d4967c15322654b363968fe6a59744d44144f6d8c823db2964d1f108614b1e29b8594a2471cdc81086f722be1dd41b69122a58b400c41452c388f6) (ReplayFast.packedGroup 6 0x26e69e1801d1cd5243e4878261032621f248ac1531e3d24068ae890092270c6484586fd0e6e1de48ae93df1226240648088ff27962e42489c91327be09848ae89db21161bf439b877922ba24544dc887f10fa4f2a48ad3bd06de0c64845915d031a1cdc3bc93cf0a224e0c0a9821513ea0d0471c8e43052e0a6c6f18f1f27a22902489d3df2116457c8ae8913122a452c5e051a99f8646a29efc31922ba098c51149ab84de26aa9eec29f1b314f6e1208de4a7b30c346da53bda77a0c6439b8779279e08546da53d79b7e0a5c6d253d59c8e0a5c6f253d39e86191c779cef30a9d4f462b784ef034a4e540de85a50b524f0a980d3010e254f3e323821aa79b4d5408a53c38ade424436f93c2a77b0c648ae93bd0512288a9e5c659203d4f262888605222a44c29e3c28915d14f1619e8e78a763090411f8e1e9cd713bc9db93bb2122005c9d84ded9db24d5405c4d4f9cd64f146f682a71a9d4f1615282a31ad939ae7358d670552379a384ce6d1cfe1c2473d53c389de4df481c85d927753336113822519994f0628690b8a77f10fc2a753bda2ba4e0c6dd53bb803e008484853b98bb606da9dbc00d001e42429dac5630146059291ec5f72479059e9978ed082bb05742938166a7674ecc235847514e94ece4bd846912e54ec6095802306fe13229d7c51122614eb68899130a75708547284523885e148c2c453a980d604529d3c7790ef61c0482653a58aaa16229d1c353226d4e862aa84690b114e7e01e939aa73b03b4687539b810602ea76dc82b0ff23f0c2ac8edaa733069c0d2820ea72f00fc2675395807e010c26453938b6216dc34a53918b5600342de812b0dc6410a9c7c1d10e0217dc3be52d5827e1bc4288834b22264b548985113a22620a2962d2c5226145fe8a7875ea0ef1444237917f20ed4e362ab8588a71714ac215527187de19ec20492710ec54e0628a856726fe1adc7699380a713175c37153878a2a159c9bed03926fa410a9c2c36f0b314e0e14786bb0d721dda9c0c6e30bba13229bfd043207204749bec04102554ad61a592b51db9424e24d862907d11c3e38790930ec54dee00380baa6f33bc40a3818b190e152c1d88444828f14040a3844526ef0fe401153758892111c280854b03153e9e28b8fa6a6e7145c1f45371848609446d9536f8b5a18b29b6c53b03094dae1a491b4a6ab00e401e84c8a36b1a041d283ef236a1daa89bd1e7226d453e39b914b229d4d4e2e7820ea26f44dc78ed1e70312061c0a38f1ca69f42443bd406780d6019c011530d80764c329a4c08301bd4d1e30693458fb21eca98bc1d1041d4ade0468698a4ff17742e0522d81c644ba8b3c4f10a020f9a156d2b722cd035e1d880d708890206040931724fe0ab417d82e5245a276a994c06f26514c263779308a65736dc6a3829d1b414c5e15689e4a52f0dbc73a50818de64202942d0bb062549fe1569134a3cf055c0a18184a26b0c044f54fa98d9e2152434d28506f91f3614786bb0d6e1d7a332c1550e5e4d9a31cc33d027e4d340aa87cd0f5205ca040c2ad0102279a156c6650c720ab404082fb02a2290c54490dd226a202a42dc019043919961568559010218e41ed815105f644c4414882b01c63c4c86e9087148118e618082fb148e0c0415686650ab218e496946658602020454a42bb8c761992156c30105760bec1728a47140a0ab4192835315461bcc883873105121f4c84b905910d60ae4125876a855b0c045468639025e3ea41568ef106020bec5238639025e216c1b78189051a140c144908b1ad60cfc551485b860204bc31c8d84855b0c0409782fb148e020454a8a8d0c72479c42d897d055a21a432f8a76a41b0a246a5c33b1ad521a6284855f08d602742c48869105614b43fc8408855b2a3431c86e515420ab4367836f1a95216e42d8a8ca3cf0c0409782fb148e2a3431c87c510b70634068837710b63ea63728aa1117b1b3c6cc485b863228cc7a78215067635823e2ca9b0da309bc4be42bb85ca0bec04082bb10b635241ed86cd21ba04a43e286d090b70d4c42d4851a1ba04a43e2c2890f890aee04083db025e0c0417d82e505760dbc45e86cd0abe04a44288fa8a34b0a245244fa985760b9417d808106de4d3c45e4ee78c1a01843c5883c917b22f46a4cee7148122f645e908b0e6e0c6428186fd0ef20a3c52089ff145a3ea41448699265523060ab854e917b0f6c5208a89151e1bc42ac924c85770c0415d88bd1b86352446088af115a422c38086fd1dd5128e21c84a2a1df00c405d50c787de10ba6a4c363074627fc0c6826112ed22f615d8081025e0c0417283db0d9a157c0948851a41a3664376908b0dc91f260948d4c85770b9417d808107b60aec52086cd02521b4652192ff26110aee04082bb15122a442ac885085771bc41ed82e523cd0206097830105f60b94040836f06da064415d87c90da2216e4fa86f1117a27fa368c2bb10b61b44460c6e524da3ac242dc2bb10b64bfc52088bd8a1a479a42dc7c305751f2617282fb060204bc040836f06da0aec0c889d513b61f0e9a69349244d1c462b190c68da315ac36242bb832218e4156856b0d8a0aec5748b3d15760d2c6bd42bb948e281498b8aa306960aea362d08b0e6e1bf494b875e855b18e437282ad151918e64f58129151918de0a391a481030bec18086370101)))) (q (q (ReplayFast.packedGroup 6 0x1bf4826901f0ef13de62558f78a8cf3cac2fa843b0d2951962a7843f811e10fa867c6ef219e3ed27d6c3ef1f593f361f785611f99518e0728110a8c3073416f545f8de6379a938c45324e1517628a85672071515e1c185b7070216c42439456a8b70dfc1c085b10b52146c24c83e107c601bc31754598e82153aa2bc693088535566a78d77052e3552a2ac6930895242e4618603114d21f648589548b1f21f42c78ddb03ca3232a29c15528a30d143b2944f89ca05b2a26c6270421512e18c837aa893003c00e865f0181511e23390f4a487142c78f493f868a490a498c44d25da197c49f845108c624c249fc93f08ae24baa22c48907060e0495c52ed86fe0e0497654438aa6440495d4fb38a3213224a9c1290abe3eca4a3c947127a0e1c4a9544181a60fe422252a9a76219b431e8774a0df120483743118ace1322187c3110a5e0c3a918c61724611d3e28e86f725511d1e3a385250e9d50fe09f816aa87b15f42c18196a877163480e816ea8731eac43991d0a86f20a480493bc987730ec62043a1807a17641d0542f868250baa1ac57f0b0650ce003800901c950c61a08343169d50be2c0858306760d0c5ae54299e9e086c004942896db031c0658b6c9877089461d542d801a0302a15c03b036950a62d281b8a84f021c7a754258baa00ec0dc5423858e0d7aa0ec5f1039531360f38229141530e62ea8207006a06e2609c201283907a60f48c39182607b46264c3d8f161ec260bc5ad0ce130466088c1703ca30f2608c1e7182150862fb81ce88570fbc396842aa83f17c40e7541d8be201340e74c1183e6304260ec5f7039507d602881c883d7093c60e41e983d607d40f48c3c83d7305c0f58c10a83701340e65419809a0722a0bc04d282b17c40e6541381d60a12a08c10b0d612d0606580c71681464e3799192a81f38543b3540da2c2083aa05c55725394cbe99780a4a81316042c1835ea80f073400b85c0a80b1e4c05254039052038ca00c0cf02dd405e19587310aae405a9ffc35d05b9442e2b2872f22154ff62d28220a7f70ca49fcc34106862d929fbc04d27eb17dc0e641a3808e068a9f9c41d09454fc607380e0a7df15fc2c08696a7db1a842f2860ca7d716042c1835ca7d315fc2c086a90d2d4f9e32b85c0a7c715fc2c0864727c54f960a8855902bd4aee28492baa7c717dc34d4c458bee3d7260ec57f0b0609041268c45183a023402880e4a67f0a8c70242b982524cfa15bc2b909ca0ada9f0c02d06fa3d1c05353df804e3b429a3c5e50b8e4d1c9e8504f8c7617dc355904ea7a300ac76853cb9e9a0e7401b8212a7870f4c7a64d818bee0dfc0d48d81224a002404880931b56153a9dfc7eb0f194ef63408766a777140c3ba87770bee0b540e853b78d6e0a420c0c18102f20de29cdc03101f24e6a9d8c63b0cd94e3e08084a6a71b14642b786db207149d634483af0885452e1ec85d3006e0e7a87ac50b24e940be2e785d70e3d404628784570b113e0e287938c9cd729348208a4e9c9b01449c744d389a6138c2c4901d02d9385e0a4834f031a0622215c45d0cf638543b184d509c21624915842a9c2b21bc4388805206e10ac26985889c03156480891309bcf143c23788669bc700dc2e983d90739368e32085db045e19c2488c22d00760302473c8e70c06236247ec22f27711c3e1748a1c8d8b1bbc38742b592aa255c48888fd0c0a0bc40df8e228567422c37e82b31b460ad401086c522ba0a4473a4ddf844208f26d5c56f0ae23d9a6d1c6c518ff06a40d381ab276238e41238e1490fb079c0ef81f318fd0ad615a887c99e3381c63dc22919e521f6159887c97233e0c05d4b8d9c9a08947004acf9c0208a467842b58ade0ad24d5c3b506f9075e63d8dab03ae368a4a4c6a91f39250600e800f0181242e4ab860312692406480890b126e11a4497490b88de118c4a0490192aa24d422c894891ff2e3456746c585661b142b7887da2be457448046c58566422c39b87790c76457c36289ab0036377c159908b0e6e1de431d84ef22be1b1448793b71722457447f866b01760a2443e890b205e234a47fc28911fd377e159908b0e6e1de431d84ef22be1b1448793bb276e2e4427a85811bbe19ac1bb818d135604ac0d3801b034a056c9df8de3053a37ec1238dd89bc7340c1268d7a9bbf1cdc3bc82b30c76457c362908b112e26aa68cc4790b29334e3018eac999b177c0db4bc19bfe08a46774b918e6e1de411193cf05664eaa480c3730577020418442b58566422c27787370ef2457c362890f21e90ace480828917820c648af8a33056a2f0448093bd22ba4e0c18c908b0e021bf427a87370ef2457c2c08de3056634640c693cf1722333405f85711db20aec00680b897231c0437e85031c2a069c91e818b02b20aec66982291722377a15dc0bf0172003c15d4de389ea1cdc2c08de3044a2e446f54de39c721d749e94d19867a2812673c2891cd933365c88ccc9783240417582b592024ef41b7915d27060c6439b87791d12090415a4b918c76176c9db81bc856b4f3c71b82b51c2e48f41268d18937337cc9868ce6935713bc2b7890f1371244e11282271bce4c3466d490f8ade1b7c2ec903892034ef418c915d122624041318b8f032626aa480d15d148a1cdc3bc908b0dfa0c649de8913120213bc8ae890f0eba452c35585951221) (q (ReplayFast.packedGroup 6 0x1e7c3fd8865293149062279240ab4f09ac136897aa9372a0453383ef074a033ca4d816eab4b1444acf50af8aba42baad1c55d2049568605b8114a8fb15a423c947d2331165e23c8596ab3f155c89853038a224c0aa53c335294d5676ace846108e62982acec97108b225d2acdca671502116c4bd54a78d920bd41b387df104647b4a5385271f7147b626b91ecab3315843a54f9189923e448215597866a05ba8b8c56122e1565685b8162aabb0e14aae559398fa07946d2522981920fbc9148162aacb135cab2559184860c52ac7c363063a370aac6c50d0d9a55caac5c49d0b391fce23287f2ab1304dc0b655878a1a1b340a88f1eab0b0cac776558385ee1c32a9ed53d2afd56061c3957e8fe7156c1c386030fe555fe286855b097155f6382915a8fe7144c3f9557b86ae1ddaabcc561204955de17a8155065655d6ab984d71f7155ce195815505ea3bb47dc95650fbd55c6377920eaadf12148bd551b8dde05541a287312a36474c435886d212e208c385829b062555b6067927ca2fb0bd48564dc79b8e294a408c51b08fe16523f9c4b910223c4c3f9884d22f91c36302870caad7192c1fd556988aa201aab3c339234505ae06483ef0ac215ec0aa832b0e5e05bc0b587a309ba2072ab2c82323d9371e1c38dc6881744f42055563aaa6102aab0c2c30a09557e2d186949f1714547c5555d82460c42aadc51526aa5422aa0d1252a81103623f83a90a361034a504dcd9fc654448a4478f8f1e1e1a6e3cdc721ca3732797c68b090a4b5c797859482d715ec0b5555989b22072aabd01f0ee95276381877482d70fbc0648455293a05ac26c9555903a1e8aaa9c3850d7e5172aa8c5cf0c59553e1f787eeaa9b1b1c3a4554b8e021df2aa4c34d2345551e2418f02aa8b114c06794a480b30ec402c554388a6033c0b991f1294955063af86d71dd554fe03783e8aa7b2014408553b87de1ffc40f953989b245ca5f0c32b068a2f82a9bc5ab0b7a1b8a932c5a324c954d617a8a549ccb37c4732829d1ae154ce2d485bb0dc554c60e883af0bee112aa97c5a90b6218baa79c5a329e551662dd85b707065162a96c5a90b6218b2a95d3150c5951562d883810b6e0e0ca2a5529818e18e2a93c5ab0b6618baa92c04901b5548e17082d90dfe0a4aa90ca1700ba25daa8fc08106f548be021922eaa3b17641cc551b8dde1cc41a29118aa3300fc0dd5517807e533aa8ac08301b5544e08e8292aa231c1437f8eeaaa1f4c8ca86cf4d28b9542e0e481cb00aa3e8aa84c5151f164674188550787a641941ce55059fc61412a45c453069a522aa81d00922d154060498220a9ff0eb47bc54fd834a06a411e518587a246129fed3fd037542be28690aea9f7176431f866ca9f3176c0dd54f78c8219b2a7ac5cf0c5a53ce2d6866ca9e31904110539da73a31f2a77c4ef09e20b72a76c5a50b6a1b8aa75d4d52711496e35a87410b4a496aa74ca91070e29b2a73c3512311539617b8a18a9c70b641708145052552b610694ad042553862ee803d1ecd0b4e16982d10a09537e6e986a11ba153761378978a9b71c0c3bd4e919d221a8474744eb89d6153aa6cc6b7295d535e2eb85d9099d53562d385b50cd9534e1f784510d0238543b454d188a24e92a67c5db0379533604380bca997177c0dd51538dde454aa64c36d1b85531e2bf83a91ef153161d2949ca9873a4c1b78dd4a983118c2358970a437486c10954bf8a2215543668f14a97b1a6c35854bb8686219aa5cc6510b81486e90d8072a96f0d148ea54b5813e1022a59c45117a1487e1f3921f07c952c61d49440a4ab1bc492a4f1588c60e1c78a8588a95f177c37154ad809a0742a55c21506290e4628b8390a95314bc0b742db85b61c32a53c3671f721f742978feb2165529633f90c6a947001c00480daa943146c23f8feca93f09c413b8a0aa93b0fbc064816b293747c4216427984fe09e450554998e96493e292924ea92f0a4c17154958d921d1aa49c3ef074a520aa48c6130c3e41325edc6c90d9a2f6aa46c381095a1412581d48d08a22c0aa47c0af0166008aa46c44f08c62c7a8cdc50d233531366fc8e8f189a33a2850ccb11d7207b47054b5d8356069c16f49cb86562d72470c50d2141237e236846908a6272a469d09706251fbe254855b10391c5646f88e10045019646a88d30045018e3f783be8003018c00080648e1b1c3426a8714a9171bbc33d94898ed2521e84690c6a337466c38a50c98a26156c1c386cd21914c9e0c381890a764c9aa42c6ef06723f828e7c483239d520e37787310cf6481aa40c60308ca1e0e1f783a50f0551fe28d847f0b2d4d762b0838726b951f62768596a8f7121c2cb84ed09e21114a3cc54b03054c1e2ad930696bb0c9c1968b5ca80f069ca0352c58ab24b12984c511261151de2b09350a6cf05549b3443f8a6e10faa26c301289945a63799168a67f0a9c99f547587b62a328dfc509237d3f6e0a88fda929317ac4a44d198ad234629ddc055277524460438910a8e702347a752158a3a43b2422c149242906be2c08844834306840d743118a2a0c429b0c19126c151c62b591c0a1ab145c86a546f8e620cb48e944379e5645ec21b8f590bea125c34a546d85de0cc2a35c50d259d1b6636c8fd6a5d304a4974545386261f5484b87a910d6514a9bbc449088e0ec49bb54698e02) (ReplayFast.packedGroup 6 0x58d62ef86e8ac671cb41738ffaac630bfc392562f8b0e2932b16d4f9047958ae80480e3069a137c81856298df21c9ab13d01d0b1958962eb86e8ac471cb43a54cbd81e232f2b10c6bf1f69587e25884af0521587637b90ed0e3e189c181561b875e1112b0cc6f31df1411628c9044a49349244385617802e00741c080db0889585630d87208d971b2c002561385d628e2b08c0e3253d214e2888852ac170d3452e54b1890652c230ec61d2c15583e2ab90b4ac1b0b9416e560b8c22170204ac3f501294afe25692beac131a2c9615607875e4492b02c4750715580e2fa8694ac03141400a83b2abff180c35355fd8b5216ec37355f98aae3ed2af6c3f1088d577e39785572b3e534e783874aa8db033c4ba54138c520f82961c3f1258542f62bf90bca447032491153e58fce20e2910c0c92442138c218529f82aa4a7a291c7750eee19e4192852302de149c2968589245610ba974c70306a21dea291c7a701c620144148522a5730fc423d92b8a59718a47a2529f818e4a7a92fc4892571428e1d7883ea0774b2c2c45029abda21aa6e3c55924be4f923dbd0a309791e0e36687f28eff1554a694279a092407a066c5ff0d4d017e02f83892bf2033402f815104f229542888559226244349748829105620b452e8a5301c63f0c41195fd02c22934091865f14ae180c8bc82a72bbe1c2a269c1512051057e04b946c8273003400f812a80bf033413c805f0ad63c0c7968a4f14ae293423286030272297409e8a51090e19dc6e3413d88ca524a09cc56b1e5a29347818a570c06119439b8fc10b3613bc243877514a219e43c1405f80be0334afc8a55221a297202fc0cd2bf229542888a4f0ac644c44158f1300be4374529405fabf2033452a8a4f02be074c2888563226220b43f8882b1f8620a4071889f1146054407395fd149a118c1a0816d02de134c09e813902c656fc04c80a10efe1e143db805f0786180ca094f498e6e3d221dfd37f2091057e0668a0f04f215bcafc8a550a22293c2b19131105a1fc4411882b1f8620a407181512bfa29342318609068205b40b784d309ca03141df83c30e160e1402d903b0d7e133c091815eabfb489c51c87030956145c1a0816d02de04dc067914914a157ee35f9298ab4301bcad055f9819a277240dc4650bd219ec1f783a51006481c294881aabef410c26785171e9951a6a348776abdb425c18a55c585ee283aadecda503aa36ba852cffd214a0d9a360c11d026700fc09940cd8d8209e4ade80cd04da0cd478195c5153d57868568a9eab8b1bbcab9c15128de1cc4a4dc8492b8a21aa066c2f50d8256f40669573215a2a624d4cfd32aa11b061368279019a0ed4ade89a90ad6166c243844d0d820c94781858502a2526caf649a9abc226a2afac38715115786afa8a9304f20bd4af055f5ab7a033417a9572abe70a1c16f517988de144c2b79178abe309b412f8a30abdf1bc483c55ed95260e2453a55bdab7a56b2af5c46f071556f617a95bca63713b4222485390964c6c42955e9a5aa276aaded5e902d256f2af4d5e9135305a44d455e984f257866df87370e061ddc15f8dbb2aee0a8414f8d4d1b4a1984a8b519d8992467482151198dde4462adcc03f036955ce28995b89b93180c6e454078bee501a98dd009206e4c6a7dec6ef1f7954d60d581a705c551b60868115018a113421651cf8cc20c6a852c7dd1f864382772cee506cd3c0e2b590a4819b033413c856b1e5a166c24e871384da299a360cfc109de422a093c6bf1f150336ab995e10682279ca9a90ad019a160454c40cda8da290c0aa88b5116215ec8568fb906ce2a6409b84d709ca04f409c87db0fba1f7c38180e31f86208c0b791ed0e26031406680cf0b8629fc24183a91e0a473c7818f7914e60fb43458a890ac62a4c3f786c100f2180439a8127000955ceaf082f50656055428895b92b0a55cc77286bf0d9a15544f2904113c1579e2ec8f66abcb0b1c3bb55a1891e5682af1c0e31fd15786af08a6513be0bd4adc55e18a22299213cd58f04f2296aaefc4e5205155fe397855d225509e613c83892b1e55fc3638fd114a955fe13c958f14a65704ac7933d14a949861a6816e84f3563c13c8a4e87830e9422783c084f309e4aef958f14a61b1cac792612afe0e1c9ac8a4ca4c31b1c93089dcabbf419c13c5261901e498288ac6f105e2445215ec13f068e0af2aeec5d90bae40e213cd58f149e09e452a47cb827e0d1c3e59086abb714e4abd55d98aca5762a9fc4ff09de18a4a9f55d9ab7e575e85b874aa2d711f48b553d9a7b236ea13cc5112b3e1cbc13c45ad8b5a19ba0b9c13f02e5575643695d390461c2aae8c48f071a1092ae7c863206e161a979c50d25e5573636387f2a6bb144c9ae55cb892a0452ae4c60313bd571e09f8a48ab8b425cac8531ba636474a91fd23f08492746135826d13a1570e1228314ab83124c33b55bf8ac6028c0b155bd865656ee1ae8dc4ab730cac70055b782aa514aaccc5a90045527e41087d493530cac1ab8dc484f320ac7f5959884e309c4a4f82791351559eab3886b212e1cb419c86ef02aa5644424493f82aa24faadac09b02c556ce76c83faab63014406d553d870e54f492055afa6aa02eaaa9c4052aa61d12ad6c26d13d156ae797868b090a14dc29c844309fe1dd2ad4c565013a11b40b194998f36))) (q (ReplayFast.packedGroup 6 0x49ce28986c724e55c2e0639260ae131cc485f970786865c1643590972955568e39784a90d8e208443195a2a453054404e8455245149a619a9268ae07190c91846458c8a0feab80d0bb2dbd593e2e9871eaacb168c2f586e90e3d452628f9148a81f1554228940e871f0e3cb2c8fa6871f152c29d848f071e02d421251d186864742a8cc51f07d14e7e20c939e9cbb10e434b4e578bbe5462718c1ab034e0b6269bc5c52c9d34be72e82531c6131ce69b8d2f077631ca64bce570776325aaa5c1cb183a552aa1fceaf1ca2095471652858aba1b1c84f524d999e08f45124ef39e86190477951af810a02ea859c4af0525426e19e943f02aa4a123e9c72f0d920bd414486f10fa6149c859924d10b2135c8d747d38de20c4c84d95650fa55bfe0aa934084e309c451296ff170a09ec4d156ff84e609d44e0408f811e037a5b7cb7116f61b3c5b74b718d921b345b84f479e8e02aaad9d5b30a9d16b62d185acac0714143219602adfb190c21a83faadf70ce40a8872d1ffa5be62728fb8acc359849e78774adef17b498a8f25073e146431a4f958c6218bc37d8f94a28f036470b50af8d8e1e5c89d90ae9d0335c48a38e80adeb16041a887030a0a15143bb433185ce0cc2b79c151226643acaf1c4d72bc61e52875c55f21d53c6e78d950aa4131a0406592090ec55bc63ff900922e613843b156ef85fa1bec16e47cb85e21f2a2cbc5690b2d5bb62b2874aadd711a42c642bd85d20af2b74cff92dcf3f7ca3b53a59e0e4e92b72c73128a705541a29452adc706447eb56e186320dcaa55c15329555b7e39794aaadbb1cbc77a540f8d020fbca0756db85ce0d9a8e5c5112395497626a925cadb321ac3b256d79f0e15340cf884489b31e8c3d38433903a201426c8432a9f75644a7d56d585de41f2b69c6f306664292b68c05703995b3e7e7873d24695b36378933aa6831cbc1449340acef59dc41451b98a2246e4a3756cb8cfa513ab64c75f0e421c8c2f69124a2134424a288828ad8f1c0cab656c58ace4194a8456c38b9e1c82b60c451274a597441456bf8dee1deab5ed4d7099e410c210851724155aee2f88f5caa43548453156b98c6a17448b286b70c5e4c5428b86e6ad6f088c3384f7389e20b2c0e74f1b85963c6a0e7cf73039e01542824e73845e30e2702cda11b5307546d44de99ce6354c70282a11bd139ce7398d69053e360a739c2a9053a39ca1efc3df00ed30f60148c3d00c15ad62a6818aad67063c9ac56b18d16424495256af8932461ab56c35305655aae379813f02aa1cc4144909aad53211c9de56a782ae060a2f4c5650e5a17a48038800a60f121c98353d9a7b23712b52c369060d5a8e15f828cad435a84151829d1cd95a866bc82971add5a7e6a6829d1b755a767038d85053a39d2b4dccab07763a92b4cc51f0a3a129a38bc5d10e2e1b8ab4bc0130032037ab4ac11b02b55a4ea798f9cad231ffc9894b118aa615542ac8b10855b05441564c7f851231fa61ecc3d03412fde2b1856517ed4c062889300a37714448dd568f8676426aa1dc15128753cb60c78f2cad1b3f2c7c553bf8b8a0eec00093bf06f93eee28886030b0e3eec385568b90c640dc95d5599834a56640dd4cb19c5e077c0ee81d51d7232c47059689806a5a1e2ea81baad0b06fc19d8e2ead07425c18751bd8eba46f2b40c6a30d423b1a98fc343263d59fe35b828ea87f0554a1f567d808a00940748060acf702341105679a1ba04a440a879f02b94abea3292ae985f063c90c4c2d985a30bc2a74e1d85d206fc1448e1cac1b20a441a87cf0fc60c4c1b382872c1959de3ff9009085d59ce2b28fc31fd64504b399024aceb1e5442c91410f2e59ce0918126a5570d4438185192555336e1448cdaace31a2c91b566f8886111c1d880daacdb00440e6566b8dd23ecc371566983ce4f426facdf503be375ab33c2f7146535466a882a11bed49e67d19278accb1cdc819566386c60bd476f56618c92086ab2fc55508d61632b2ec5770aaa4912a74d4e914f5596e6cc8e930546384ab2cc11b0255595e25584af0dd1462e19b918aacab0ca470051e58e061df2217c431085e13848f25653ab861d9a983c0d9260e063c29b853b088a5946280818282e305c40b784e309ca14b42978433211a1daab27c3bb06f95936146828f002616bc0e85249a49245a2b25c30106f559260948cc0ac8f12748ca55978a163f9aa97c4d51fc14cee288933aaa03156489854fb82aa565aa52c35722bd18863108615209944260aa873122120e2a910c7ff01c64882a3dc5570b194f8e2ab9350a0a71b7428c905285770aec183531388a65292983c18f28f510fe2a5843ea1b314249894413882653ea7bec50b260d192e3259500852b0b3c7be82950441435e86c90d6a4a3144c92850dba57e436a15ad52f056937b62558deca723007c9c84d81a7c636028dac44f23694dae379936a828f050c0a352898e064a22b22c6150e3d590e20b86b0ac8313843b550278aae409cacf563f8db64102b15c5192c5558f635b86e8ac7720a4a54c34d295158ae36d8fc6a2df13b48b7545182aa4024071873128a13e862fb8fa0ac3304fcb0c54a981c652a4b1555b1811a56c2a54c0c7295158e630a83ab07c1148e0678522aa7f147c312871f0e4254fc18156378c4e1c9aa27c0e320121d9c3b4852f289d) (q (ReplayFast.packedGroup 6 0x1a748c5938b832615acaf88363074615f4bd7938d00825decbbe518b8f8628ca797c09d21e93b764048a2313e6289419889d89747121c76348ff8db61d7a40dc809146a23fc4f9881b16973f5c519481b8af63c0c7eb89af0ad6144c02f92ad0b360e24511813f0de228c45158a290c06206c6e89519146d26ce83c884b2012462a47fca351012445c277856b0b3626bc1da8fd711fe26cc51b89f31446276476e87ab10e645a451849b3935245d46e890ab1696343c063896a91ff445c277856b25ae4b4405f8ccb11fe3cbc4d9917501c24f3cbdf49b393662e8c56e4f2fa32627ca424c35b13963712404d38b146a212451b97ad0e6e3e1ca4e867921620c944ec81510ad63cbc88d8a2b144e033c40457ad946245741368a2493531cdc4d45769ad5e06529c5ca35109228dc39b8f8713e547761d284590cf64e2c8ee55f18b3645ecbd6548b8e6256da993c6ef05ea429272ec50b1229212651a97b1264e397437790bf10d63c4c4b589d9146a522c86e8a25145a1454833956f2e365da478c8848a91709ac4b553279cba15ac88f916313e643dc4ec95871459397672e95f11449397651893270ad6064c9568e5d071228ac4f98a29019e522a993c6ef13b225ac518867d2f8e289472e89f3069a05443b48ef72e153976518867d0ec215ac0c8834f264e166c72e83431d755f1e141896aaf6328d4bd88a331fae5f1c1b1962b07455f1e4b5826b14495ec651a856b01ce28ccb958a252f6257c2be2c3431b115f0e28e97c18df6189c17f8726af7f36d41218d0ea64f06441a79326af7b0ca474e57bb801206f2bc3c3510e060bf4bc38776af730644833579baf36597abdbd6111051401677c9004ac6f44c426b8fe8aab31474b1b548386c6065299cc1511f7149c633d908923b947de99c9476a113520caac886a885f19ec21780c902e126be513851b135e445c8a2869d0ce526be4d7921915b126be90c914517424d6405f9089135d47868fb83ef0cf649c443780eb23c146c6242859c908f211c85f415f8782016c0af44bb897646c4ab457b5831e591abd9c72d236b1bcc1a491b4af6325ac51a849d28e15ebe7eb84cb2f5b0654bd5c36307454b0628e908f092e189480685670e4213fc96057a986aa536abd3c6c72a79557e31d955f24395e969ca9320af4759640049694aa331cdc7e9856b222e4a9c27791750d5a55425a5cb4b169a180c5a34cf9834e0694106480999f220243d5816f13e533e69208cf8a5830f84a8c85dd258149e67b2927880c7142c1c3844f074a018abd0c00d02725422bcfc021001e04aca84579d82a21e847d7816c918312c4460579b9e121c423e8c6f30e62441c3e8876aa82f0804a0b509d827e4272bccc6f90c1e1c9abcbd2950d61320e64581d519055e563e38ee889f715bc255938d0db6132c3908fab06fe174c020813909f61be437a96591eaa1702bc9c5af0e0a5e4614982dcaf1f06341bc51f5806647d2bc6c7cf1de9214636682eb10a140ee2ac81512075138eaa1845309c649f269bc0291a6d4a261a894db0d0e4a22bc5c01700420534a4657898a321c9abc3c6f70a3e1884393578583ce388a958c6f72d7e4ac43bb4f599eb2062abc1cf930e3d5e062c08c1d2a16151491a4e1f837e387abbac1bf2ee95dfe1638c1c826300cc098577d882e4a02bbdc4ab271a1b6c26583932cb23d541c851cda71a1b6c2b785d92399426684c82b6aef3072c60e85f90ef55dde0e58c1d0e0245d2281c7a9244d061e0c481870a0615349af4f1d839607d40e485b1000e3c72bbac2891c3f0cec70f5773a0b20adabb8c01d0042056c95f576f82a244cabb6d10702a61f543ce90eaaed70db41595769832227ca956c19325594e5e666939703695d9e0c68844aecb158c9145023864e408a84ec289213943de83390f722f545fe2b7873722fd5d8e24b917aaec31b5480f575f9e5e1a2c5cfc53924692e565ca8457173d2e565cc845117295d76040836d20cd5d6e2e786a90cdd5d6620c9184aeaf111434d57558ba6482aba9d1d901715d461119180ae9f012c038574d80e6004405c574b806e4a02ba4c5b50dd15d1eba3809f01462592ba3c97301362782664c75929da19d2663d7471992089466357478452089c6ce5745ae825d0e66582271b695d0611180beae7f1afc9bf50a985ea1b24854573d8d7e146482150a98f2e21943f190a8ae770d9cb3987dc9df30ce4a2744dd89ba136c77c442f8f5621cc3d38805019219ec2175739ae163bdc83a57378a3611fc963925289bf21ac3d1873109be3fa2b06c1532c195cd628f86fb05fe4a329cbc043272d47f6422854d23f9201e31b850482bf0e941f7815f100d5cce1d2845b086146b634091acae631cc43b354b587de52d2b3bd6772575438e37b90e29ed312ac265938d00823da4940572f8332017a978d2f1275d5cb63ff9240ae57064c7945173a11a45cab94c19320cd558e89e874a8a571e6c3cf87fb10ca1d2c3a3852b2ac55c9e1238e2cae4b06341bd4371831a0dc2b91c03100e6004405d57218ad211e4212571f8c565462b8ec51d03221672b8dc191222d55a62b1809d2ad15c660a9881eae2f15bc2a7501782a2405ab8ad0b710655c4e071927aae231e547e1900910561d9426a9130ae1f054419c81630f2a038c804927b09ca4682b86c3ef2411) (ReplayFast.packedGroup 6 0x21cc4b188cb1a9e345a3d5c4610f55353e45b845f111a443c975910d113a22bc97988909a2f21cc45b88c71156258c22f837f271a22bc2a9888d02a604a47e2496392c6345c4654d25801e00840958d249a570d4cbc74d179a2e00842dd8293001e04ac6928d2b113a22bc4468289025235ba695c6f70b7616a417e835122ba5eb416e4d258dee16041bf8519099214e43bb935f06a25e2a68fcd551a9e0a6c14f8d509a2f05ac452496382d6258c4524d0d905253424b1c76110e622ac2db85b106861a0434d8875116e258c2c18d0d018a345c0a4963d2f9e147c45788a708ae59da68bc6810b7600842d88017052222740e88d17047e0a247104d178b6e00741108d169a1b16dc00e82210b7600842d880171c2e0a4444e81d11a1a090c68bc2891c75343668f823f1a2d258e2d885b70d3600744558017112203940678d2b1a4a0dac2db801d04424dc46864931a47249ea439c8ab10e605ac452893107de5f4c28e8577115e2234448815326c25c6cb1e8963119622743f7833f0de65b62498c16b10e6229445488910322485a439c16b115621cc49888a51fae15ac1bf938d02d215f40c997710e561cdc7f4c3ef02aa15dc457887511961fbc3d1893e92632294be98931115e21d4463888d1f7315749144931afa605a40c9972b2c8e4d6429c8931118e22bc45d88a7119619ec7e649318a3a15f437b94e72f1521ce0b4816b10e622a445297e10ad214742be84ad004200740ad94590dee5e2c9c992e890e705ac7eb947110e624c42498874926324740c9888290e722ac49888a88f571eac43987a7100a19ec1a29641086124c677f865f019251c4226856b02d215f445d88a7074a5dc439b88cb0cf64b2449f416b86fe40b44488155126205ac7dc88c7113a4e34be888af026e3fa43d18fc321d622327dcc931205a3ee444854038dee55ea7dcc2af0a3a15f4bc586f72326232a0b5c9310a3a15f4816889102aa22ac0b5889d2f161bdc82a88ca82d714740b588a90ad25f8445d828310ea124c2ca416b8e8616dc2d483fd0cda05ac43a832b02aa5f4409b800f002e5f8cbe1849d114e225403a844f1f7207bc6594931926222da884c6f72bb540b649888ab205a4422976c6cf1fe1258e398872f12c5442645b88bb2f6a5f84bf197d3111a21d445488a7115e054c38883870f361fecab4502d926222ac2bb88b70a3a5f4c44688af02a612a42af828310ea063c82f8fd71152231c1f7872f23ed24c681688ab112224c42ab910920224bb42c6510982aa0caca014931a05a224419588ab06fe231c498938d221222bc46585090dee1cdc291502d91560dfc8169437118e4e3439b888d115e3e1c284965505ce2272a1bc583286e22740a4963d2f9e147c45788a708ae4baaa1bc327286e22341738e00a5db229c226845d25da22eaa1bc88d0a1222bc28788a709a21cbc007802102a64204454812b1f4d4206228965d105251ea816c37f286e155c465832d111a054c7fb86bf2faa227482e908110d6141c2848fc3115e40b403c57d5ac7a141c831959ea86f231c455837f271a232c4578731065a24c4a1b92ba926322ac22e88bb1156115c226893125da24ea6b4c2891ad15ebe37b97d52f5d5f8e24b92ec89bf15ac28e90f889bb0cb426f84dd10395f8628e906aafbf126c97657dd8e6219ec3b357db86fe25649c6894cafb30dfc0078021003a005c38a938d11d55f5e1aa915eafab457c0bd8fd6afa70dfc007802102560c42be8c6fb2f5d5f3e28c86fb29194bce28c963c909b4bcc363957f10995f362b597c6af970ccc84057c9a6c25f1e39b9770a5e31bbc97850a782a6156485357bf8256133abd8c1910b3135566a78d5505320a746fb57af8afa1474a465689840e5a22bd6c6e91f7d5df60918fb0aef70634b45c34f06f158f637d858302925232af8c50b226554960638cbeaa33151429f8504816b02d4036811497ab19fc5ea550f83f656e2a62c56f207152e632e94b8a927147438f4fcd874a0e1c7e6538b8bbe58f29bdc17d2a494dae10194caa5d7155cb4592b2a1c341ec09490e098d303ac63451cdad0e532c38f50fd81064dec9a443c1874a0e1c1f783c121fa10b28d0c55920171cc48e9900b275d3f2e3e796dc903347341bf938c8fdb567c26a91a089cf3f2c390415f8aee113c1d284a90ab60e1c40c881709ce1fe43f6880502bd473628c91cca317082c97582129763074479d4baf81b21a5a5a5c5712179206e713964d1cd9202651a881b101226c40c79307223e445c2778b4b0e6e1dd41c4955e9697447c983818f169626bc2b583890b3611345d78bb1174e2e84398936a975f28dc5159493145126c6404881b146a27645d789b105d628ca4d8c9b126c2443c51b49b1975e26c2513c603223126c64d8896b144a054c83e87dd1f861c4451349b1944a09ac4d84a27a0fa1f7c41186f114523bfc51390790cbe28c25d7cfd703222ebc88d8a2512d60a0c5184baf9fae06444ec8baf145a04bc0948edd863636125d7d38d09960104a389281082e4e32404c8091445206e4048a35103627cc76e8a2303262ebc3e189b12a1e4e2a5d7d18b298a4e2c3e18baea98b15ac0c995f1089a04fc4ec911b06c60e8c28a906b090a05445158a29298a289aa87c36307461454835911b03265ebc36d84fb206a543c1b7930ea317))))) (q (q (q (ReplayFast.packedGroup 6 0x4d62217c461085d22ee0a8816e9157157497648a98ad2063c79448a78a1e49043ff8d0c91131a042aa83ef1c2a5bc43b1882909aa1622215c5550855221e0679260896b0dfc007802102560e2e2b68fb282d7064c1c440dd82d6230c44688ab071612d428881530ab2037422e85891052038c80484dd1112221c4654889896a1564455851101ba11742c4882b1fd6583c46348838b02250226ec73123d5037606e88ba896b22dc06e88bb096a13723f7c31128ba1a4609186bf08591376be988ae896b03740b588ab001e16ec01085a9095212cc09684b509ba1d0c370888d02a624f44548eff2a5a242a26ec88d118e054c06e838b02d622ac2db85b111061a443f784dd1dfe22a226ed52d09b91fbe441800f0966008409684b507de114c3f788ca910715ac2be97c8896b0dfc2ad855f11ba3bfca9688e71b2a12d4761487b8d8e25323f7c5770e6249c206ec0dd116e0e2c455888d10f6220c32f81530a2222a4a68882901c6221c46587310fdd221eb56915d1122421c44e47efa9a220ac1f781530aee5b043f78c33181e22bc0c6856f11225dc488687371195220e46395a510563fac2ac935090f722342ac838b1156229c43d88870e5e534cad2487b8ab2144443d88890dde4ebc414900923a121eeb56915d10f6388443f888308a240ea453c88d0ab214441c588ab08be162441480e3114e24ec46588af225a231cb56915d126e224249dc45f1196160449d88c70ade2506b5697c69277156449cc5110b1220ac7f59350914f22342ac88ab08be355243ac731297503761c5816b115616ec2d480dd03264d641c4849d1e06419c370837f1152229c46388af089e1b1c1c38ebe81bb03741c588ab0aee23d4439888d112222a4453887502a6158c9b0819107de232c8338731115e12a41c3896281bb0e2c2be88ab02d203740c988f510e65e7c49c97710aa22234454922910e924e639589390e6e223446388a9115e3ee443a40dd9276003c90c81691156007400b894101ba01cc97e8874928324ec0b4801d002e1274a31493b801e419c90c92d102d200744a080bb093a08ec1c5800f003a005ca8f807501ca044a49ccfe9115124de913889c87170e2c452893506fe250c9948265112923d61bf800f0702005c28d88f5092e3c5249ac8a5126709b445d490590ea0a0c45d487d801e145c1bf887c920309ac4bb48f386fe003c43ec0210ade04ac264442d8aca45043cf886520490e2e0b588c3114a10b4816887d11e622dc45588bb0a2211741c588bb10563f0c4808123234e2232480c82d114e0bd48bc48f3885a22ec816842d120a229449b88ab127219fc0b58901093e54b4479860327263b12497d3a124564902479c901093e24d4499892f257620a43ff88ab218e16dc00e85b1002e088434a83292a8a34bc75a88f306aa074249cc901093e22ac1bf85b70b621a447648ec10cf6251a482c87d114a10b4335826d04be241249bc16b04da257243ec8ab02d62294216902d10fa09b449b895d12aa257c4a7845725761b1cabf882a90fb22ec0b588ab10fa255c49c896108ba3f1243ec37f111a21f42b688c7116e15944138fd110561afc7e19019099d21f60a9816b2a5a22ac24f890118ca3b1c43e8603127624bc3979080a05b05ac21688bb2a5a003c01097d3025a57f4485c37f121622bc7678d95096e3b0a49ec72f0aee0fbc8fb44dd919619ec4858ecc885b22940b588ab085a223426e89428fc70cb494244dd927a054c2be85770fc6447c2b5865f2ee21cac45483ef0ac6232c26e8890927b15f43f1911f2f991f8e24e917b0fc624f24a2c18f071124f62dd85a90dc222a446188c7115e198c363831f1d611f8e8bd81530aee0fbc2b188c3118e568c457442d914a05ac455842d11b224d449c8153104e20a407187e311e6242619594008fc724d449c8559237224f441388350fc65b544848703229a05241aa893b0a471cbc194960c885b22dc29188ab0a1e534441487ff0859148e455816b114a22dc291894384d621d2291c4570a1e3f148168943128a23742ac965523720bbc53d890d0e6e1c0c8a68522a05b16dc00e82210cbe1254331831f1ee628d27e2c72f0aae534c7c14f73842a392a216c44f07de0e94920825108593c5603883e29aab1bbc39885112975353e0c795c09a6312740c786769a3b0c44991945c9a2f16140cc4d158e923fac8944963a4de55a247ac37f0702146c24b941290e7003c1c1801d0ad241ac77f84910a2a48fc33180b8894b0d547c381492d6905ae0b588a512c612941338894894b35544b180e7001e005c47a80731156353c22f8d1710e616dc00e85b10442345406581d10949345618086f70b7600841a89790894b007400b80df0b6e16c4a2684a50d2a347468a82551a6135564b188f51a2e353c37b84f11e2a3dcc39388ab08be16dc2d88d550c4e1a526aac8a701ce003c00b80730b6216a431888950d5a35527b9c0171a2e1bdc2c085bb095a00842d882fd06023dcc148814d06a62254bba889c91eb345c37b85810a3e523447a8f158042005c974877b06a6053247acd170dee160428f948d12c6039c47a93929c77147c180928c91eb147c1bf800f0702403431283012e9e0f9a291c52311e9388639b85810ae25dc26aac05d196535462848f149a9f21cc45b47ab81921cc43d54d179156) (q (ReplayFast.packedGroup 6 0x370a1b2c73706c60c741948e9d29761cdc1b1831d2a5a0d948ce86f70a8a16043b88835032a067c0be851d1a423abc693825b1c5934867d18e20906b1dc439b8363063a20d4194952d06ca408c8ce83032b3a0b9437b872b1cea0d9c3ee8feb06ae063c69087490d7e0a84ae08d850a3204ba690c5570aca348457355c18e3e081498754bb86c654b48ce94bb29e705ec1ab519dab3a408c39b8363063a0ca4a96836513a20b2474e49d185fe1bdc39b831d0e7a1cfc2a285390b0227441aa8199032a1474be885952d5e546487c8487092657048ce800729e54676095919d291a4dac38f902f2cd5570600994f3a9e60eca4e8c5450b020b8c9a989d0ab3b408c39b8363063a0ca439e828f057e3a7245cd59d1126189c45c559d8e7a1cfc7e792311435566e37b851d242a55fe2e88726a87f0a646c2436586521cdc1b1831d287e1cdc1b1831d06c94be68a092f92db950fe741943f060d55ae28a8f90aab717d41d953538a9a05240c5870326a555160a990eb14813ece010800f06fe04ac7d9553f82725a72a9dd23d1c59536e2b2872b0a723f0c7f58161224e1d22a69cf5b0bbe59aaa46c719262a37a40d2948ca983544c1714835a0460d8c41a94bb06ae0c941728737298152ee1b18737063a5ef2811c73706c60c7474183658e7e0d947388eaf048a0944a5d8e509ce31dc474e49d1a046066241ad4d30e6e0d8c18e873d0e7e1534a968e710e0605241aa818b13a21614b3d819f01b203ec06e953b106a53e4005829326a70b8c62294da906b1cdca9d87030e7a1cfc41a935303ee0b8aa9dc23d199e28d29a9c2ff0e6e0b04b93900f15414d262ed9352906b54d417082dd038e544c93f85c08faf1f5c41a527f8bb6175c74049d1865239c41aa854d0292062c38195352a5a534c39b8363063a1cf439f853913a23bf4a8980211af604a454b8a8f031e145479584c920865a5c1d7927e93a31cdc1b1831d2a5a39c439f83550a9a05240c5967b0e0615142c082dd05c6014454b818f204607dc4e8825f2b5628d49a4823ca0473c6c28e830a9ce31cdca9690230ee254ec39e828f06c60c74690c2891a4239c2a9dc7371491408e39e828f0e6e0d8c18e9023149154ce28c86f70a9a14e42c085f52f0554b639b958e9a430c9c1448e6f02fa094469055238f9e1f6a281c5030fa9534e39b89eca9830c74a1fc73f1d3a3a0c16387711c5a3abca1f825b297708840468d26994738a40ea81df03ba37ec74c8ca3006a50da859c4b121654976398832d06ce3ff492e87e0a4ef04bc93b549f8e5e054ca4f8314833705f4081819aa96b12bc25882bf05210e6e1e9839aa927088c9e7548d8baa1702a31c5f7039a51660088698a8af08346dc8a0aa8ab0b1c0fa5295895e12b494a544582fa06627c6c36b1f1950ee2ef91b30e4e1b9a9f2d3e50c1950de1029686826712ac2588132a85700dcaf354138b8e07642f3860ca803173c3578630a52717ac9494bab8d9e1b245d55293895e12b42e79292a7bb18ec34a53bf806213cc274807500e2041c1f053b3808a03b403053a3895612c409844eb89d213aa06dc017003a036a84ac50b21294e7eb1d8ee08ee713fc3b98442a72714dc221443d8afe13cc21e854ea67f0d5ca4e835c860b37a474082bf06093a06740933f1aa60a946c1537b8ad215ac9d840f3804a03cc0304f7f8dfe3dfa9b9c2cf2c994dc61db8868a6d70e64931964ea6a34a0c91b52fd8d8e5602482c905124a09bc44052f3831a4e8a976c029277d21a60178868a59308aca144c658ac23192959c5652c454a46046937a9a2f05a468b40b5891e02d2031c55b00c51f4619f87d0830f0d4c0c3528d8a2a5b12938c7032cc149be17596cca47308a4b344d518aaa35427b6c22f1ed948ae37b9492a45318ecbad5223857e0a3a8fbc0fd273d0f7e10483de8e2f1acc38b4bf78ab22fda7f4c3831fd147ae3a1958ea3bb515406e51d1a8ae037221fc543087d46ce01a936aa34f08e4a154093812655aa829c56d20a545e6a2280dca25309ac1308a24a1af037486b5093893654fa846c46124451ede28687b6a10315dca9d503ba5224ba2816d59d2b352c0e2c28b02a033156c8d94fe9ac2e03727f3c55d25653f4628795ea9f7301bc8494f1585ea5712762c56d2ba13afe2b3955a9d6b1d8c84697329c474b9c9134e21a616074402a8f649c3f168c2d786f90c2e5e243744e159b7e07bc70a8c1318f938566df81db1b5d24c62ac89309beb055494f83412e01376e091968c9baf0544ada4c9d827e5e72434c5cd10d20682646c03d074210849b992808243048479f4c8383ba076c641429d853a0a847094c8b993a322c0f881ef1919322e64e8c8b03e6388a64ec1db03ba077c64e4db99b7207540ed8df49b7336e40f197849b73375c0f88dda9b671694ba44dada7ba355a4e6c4511399369e9d98979152611b45394d55a98225e42338a649a5f28f44f0910f14f534364c0910f12d9319622a94b498670da48f34c0f8292548a4b1c9631b5a09146d34963849608fc6d949618ab250ea4afc5091fcd25768f3828d1b7125560e58e1e929f1e54875487b90f625624a6c4ef22e9251e0658d269007200c43691dc928754ccbdf44cd86fe003c010812b2a6613324a0c681066e1da2444c451111124ee34091de926f064cb23490b8326) (ReplayFast.packedGroup 6 0x54ce0a993c085b70b6c3cb54d388ea395a9d2cdf9053237ba9a9c469274a51da815c2451ba5395e2b2858d29b620aa6f0c6bf1b07143c8134d139c06376412d82551a2659ec6f04bcb9cae534a4e8c28f1ce90d968158bcb0e6e0c74238839502a60d944e888a5114228e452a8d2d14a6370c0cc935305fe5742696c5092265308609786e91b0527465e585390a3a165481586f70e6e0c74238839502a60d9439e873f0e5615142c088a5114228e46108d2d13a2170477e811f1e564c548789533057e5afa610c565025e294c25481292be243ac6108a4d0f2a3bfc23f881f149e0fbc52849d19796147429c85951e521bdc39b8d2d13a243dc0ca8493255127461b2902b147222844528bcb0a723ca40a489d12ba140ae39e82af051e1cdc18e902aaba31cf439f85390a321bdc69685c10a8a1604ae290f102f65afaae0c12914a5476600491d8aa1b52bca864bcb872a0d943958bcb14aa430452c526785122eea5e5d5d10e6e0c74238839502a60d9429c95c10b2a2f2c23f9266979711c41ca81530aca0d9429c95e71dfe5abc5e588630f3a058c5279023813a25ba5e5c471072a15941b28bcb292a0d944e1902317a5579e39b8365072a574418e926794b2293452b86c90c06499c7584bcba16a2f2aae8c471072a054c1b285392b5657042ca906b2ba212744b755d186ca293c8118a50ab83141c28a913314a5408e2bb8737063a11c41ca81530aca1cac81153898a3234b2944c38101ba45e406d868b089534b62e986dd0e3d11c639e8d2d051e0e549c495c113ce276c144926f13d611c44f48e7525121dc47f952899116223439e873f2d7e39f41b48e6d05d21a844eb92311cf511c6ae0938913ce0e5469689db24de27ac23896bf06a625567fa89d489cf21641b484e688e334b44ed95c12712279c1ca926f13d60a2439e828f08e21dc43438379060225544eb4d2d88e257042a68351108a223444589d52ba227a494492e90b461a2c1a089e3019e0de417d89d71a5a3d7465855d1a712279c445888d2b820e5499e89eb2f0e4aac4ef89e525d711bc975552d85f6275aa48d7b72b494a5ea4881cc88e34e24ae083950e7a1604446888b13ce4cf44f586f72a5a27541a9818d2d7e2594238828f13b60a24ae889e908ea4a5c97582e52b8a2792ae8c3952712279c99e89eb08e2276c144873d051e57041a996bf1116223439b8fcf203e1a1c19d895d1cde0b94174832113ae06cca564471ab824e244f3888b111a0e54bc392ab13be279423892eaaa5b57041ca938913ce4cf44f5888b111a3fd44ed97872556277c4f2850f0d9e409a9c4d5c1072a4d844ea938913d652ec7fa89daa71357041ca936113aa19944ed83510d921c1c39e8737271254b2ae0c36513b94d4e39b831d06ca1cfc2a68199033e0d540a4935303163bf407d967b001653e492654bb86a20bf4718873d0e6e4b7c3a7959b2fa61ba24aed4bb12b93fce1448ff2ab3b1bdc2a285390b02349428c8fab208640e438f937d0602010431085d302325bdc3185589a52e36eaabfc6c92a5b0d0475e54c3a9863ac29d7ce8906de3a7298ec3510e064c749745367a5d21a2c96ec3510e061534bb38149263a062cb4b8efca1730d4c8f3905126f90e5639b839513d939c617e957f1f8d1db63e18abc8ba7174c2e89038872b0e541b2873714b61db45039361152e15647388a49217220ac39b9361152e0d4cb5f93af154142e639590971e130cec83d4e718e6e0d9452d839525d11db639b872b25d22924281c33d0a0641ea1cac7370e5654b4ace8a9702a615647848aa1072a281c9b38a49217214443b68771068244c46e28e7110520dbc071958905b942e639b8aa102a6144450390b9151e156439e85490e5614e41438efd2a263e44276851714d64b74ae08a85088a11341a085890fae0c4aae0c5110ab21cac22b858910521f3c1a08ef4a5bb1cdc46288c70e7a14e4a6b801900264a0c0724ef181c64a821cac7372a5a2a5c7848aa10a2215640a988c5118e56743b886790e7a15342a4853925ba0a3c77e95132ece3bc44bf80c521722a3c7c8851714d620dc414882b0ffe3f0cb9981630e222a1404b8a79207610e41ca8424a5bb56743b687710e6e153498e8a49234a4b7298ec14905c6062c16e82fb18894b7639b8f091542054cace87710a9a1cac17586f1252e061409b968ea52f4a5c7364f098e6e54b454b959d0ee21cf4784828f1492570419d8a49234a4b745038e6f06de257296ec33d25ba4c72ae0c737118a231c3b685812b8257162a685390a323eac39385eb1f25570639b959d2a5a2a5c78491a514921cf41478771025e2a3c6a5c1291a953c2639b8153118a231c3b687710e7a1cfc2a682fd25565e1ca718a8f14d617dc09485c12b82281cbb3897f21d63c2441b55c18a1215643d08fd51f861afc41587210b12186c2378a9cab3b0d9439b8a5aaa5b0d9439b8a5b0ee21cf439b853926c2281c46388c52a5a3ca43a7836f05fa0a3c52491a5067a39baa96c5390e6e4d845038153154254b44bf929f0f463f0c8758a8f0a2a471aa96d7292d5e2a3c69d90b8a977399c96ec36f1cdd471e39e87370a723e44aee85390e6e4e44266876d0e7a1b8c826937d0bea0464a8c4ec59d8a410405b91c6a33b03640c348378ab220da811c3ef0e22315c96e48358332))) (q (ReplayFast.packedGroup 6 0xa3c4af89ff14820d4c7f941458da20ae40a2836508e20e540a98d2d0e5604dc2a689ff15165d9c9b4413782a6140c6968a410e060d4428181531a5a290499e8a8d05fa0d0409b46d1857204bc1b28471072a1b443b7877b1fea29023bdc5650a7204a47d88ff5148625b4b9590af148d1dbe1a887370ede52ec372877b025255fc546477b917a2a341a086c91b0d1dbe544834102523622368c2b9028a0d9423883950a9a1b443b78a0125ba2a4a3b7d361297627fca358a048da30ae4097836508e21cf414786d11402290c54483530512352a368c73d051e4d844ff929713ea04a43b78d68857305141b28efd11a60ae45018a012e5209bc4b342b991a605141b28471072a054c2b2873d0e6e14e415c870306a23ecc3bd89430da22a541a086c9216a217c9a18823050e560c50c82fb29c60b740e384f12bba4132368c36508e20e540a985650e7a1cdc29c97292ad6048c0b0879f10ca42d436849438e7a1cdc29c8a932e5255ac4bd81231f610ae6469836508e20e547fa815314865ca428a896d05724a7a469cefd028a0d94238839502a6159439f87370a921cac2c288d31286567428c86bf2076140c5228e5729a611a4237896d147a3b1451d503b93ea3a26144833b2685234e77e836508e20e5439585391f66234c8608a0491a70d44381872b068242e409bce8911a604dc26b82dd204e0a1c15392f891a7054c93d979d0f460a644694fb39f664aaa3b7c5391e520dac1b7876e9dfb0d949b08353028a1cf42a68efd152640ec96ed76729b940ee1478ff314853bf61b292e90e7a153429c931d2f523bf4a8992dd0042535c81d52e986ca0d4c0a28471072a054c39e87370a9a14e42c0828f1fe6291444e92e90dee5afcae2959d0a323e4c18087191796534c2fb8a0d12da163c83292f2a5d31cac8608a46a1730b947e7d3af1b8936a618693d49a270d0419d89f498ff1cf438194e325d217dc0e6801302965e424aec1530aca56543cb476f8a3a160437b874f29765e2a387c0772a4232aa273c51526f905162738365028a0d4c23883950e7a1cdc9b3828f0ede31fc4618a4711720a2419d8e6f25f22574190870f054606cc6f54c7f8e7a0d940a29367051e4d841a983950e564304521828906760bac4ae48b98e7a1cfc80f934e8edf1cf41b2814526ce0a3c27387370a7216ac0d281390dc637a468f82bb06de42e2273c365028a0d4c9b384e70a721bdc1b2814506a65afc39e868b01ba407c9c48fcf0d0e4d9c9b08471072a1cac3b783012426177ca56476f82a61dbc6968c7e8edf2904af38a168573536c3d141458ede585c28c85390dee0d949c4854925120ae40a28471072a054c39e873f0e6e1cac45c923b0e3e0b941808bcb2f0253fc7fa889b141a407cb5f8d1306da36a2a7fc9f529fe27c2b0bc2b90e7a05141478471072a04bcb0b89ff13ea04a46b4561782a63fd4520954522660d04af5c7952983135cb894c7f9486579c50c476f828a11c41ca876f025e53023b7c73d028a0d9423883950e6e14e463f91632b5655ac8bd84910ede048c8a0879b0ff657ac7fa896d147e288c6328a3cabd7259c4fe89fb18ca27ca63fc145072a1cac4a142b9828a0e5439b872b06420ae463f876f1287250c5008a0524de27d24a1cff5148e4304521476f8a721cdc3bd85150cba1dba3bdc021001e0dfc4a1476f8a721cdc39e8f9127221cfc2a685490a8a160484886e3203e41349be90390ef6002c08c876f262a0eacb21839c98ff0ae41b2814508e214e437b93891f6614640a9873d117248ec1b496bf203e139e63f889a85730d9439b83210e7a05141478471072a054c2b285490e5604bca609289057227fc4fa88b902520a2419d907b1ad61f3c27342b982a622e41a0873d0e6e1cac15c865d0dd122e634e873d0e563f3c45c889b2bcf0ba4a7fc28921310ae639083690572140c52054c18e7a0a3c39b86e5252e53045238a8d051204a43678d6ca983054c33293c114814a5e50289ff10a227d20a2c36508e20e5439e87370a721c0c1a88145035616ac0d281392a6a38c427882fd27221b8c670cde9270a585a0a2c3650e7a4ba42a49289203e176c0a24cd799c233d41868cd6a38f361c6b1830d1ad932be69382e3849238b20a2c70306ca1cf417192e90a924a2429c873709e2407c7388caf1f22051414986e51bd219741904caf86ca4ba4171873d0a924a2480f870309e239c48e3812e85c70d94974868706a21c0c39e8caf2a260b7417182fb039a47ce00391f2995f1cf41b292e90a924a2480f8caf0a72535a657c36525d21a1c34585492512579ca6094ff2bd6141c1a8847102a60e5439b85390dca14848b1929705f601dc8999521151a0d043648caea9ff0d94974868706a21c0c23883950e7a1cdc29c8581211e53fc09786e52c2f57f4367960d82523662afeca8d267a2a22a7fd4ff0a2e3e44a8982dd05c60bec0e6529786ca0d44381873d2f221c0c1b283510e7a538c974901f0d0e1cdc009800b039a4a5c95e921b03660c82af5c3510e0615142c096f524f20ecc17180131df9579e1b292e90e7a407c17e8fcf0bae1c82a60c36508e20e540a98a0525d21a2c1a887030e7a1cdc39585450a72160486093c1140227fc84785152ad649e4a6055d1842a346a84cc33b037e42627d8c1531f624a7a784c7cf1e11) (q (ReplayFast.packedGroup 6 0x43726aec319104a08541398db499eb054c3778c278e6208541a19029217d26e61398378861b00d461c93210e4109ce4dc90c105b20abc1398c2706321c24097830d195a0dac9064c2785b20abc1398319061a4604860938d1a3a0f6c28b89b91532054c2ac8a37154629b43e18a09031a260404d9101106d26e616c82af221e09ca1edc56f23025e94a6242d986320c348c0836f06d60b641ed93231bce26e4a6294ef144526e618c82d92f550f6e18c82d914460c6416c830d23020dbc1b597ab0ade330c2648f3d29dd0b6686089b914960c64186918107b63cf46f38cc306d60dbc16c8c2721822a8c548850d19bf04d45484cc38ade133a384c129152106d601a81f903690f6e1ed82410e110f6e18c830d1b520f6c1b787591986357c72282a11c6d330e6618d63053238f2661c2a7053635724dcc3430e130c341b583191b523584384822707b6330c9d78cf5053226e466f4d619b520dac79e8de719ea089c6b093ae99eb36a49d78cf51ac3394c1538d6099eb33d46614de79daa169ca894cf5844e4ebc153930d19e91c269d78e3905360a643848e529b53086c7a785a52f75330e9868cc29b0f5e9481c42d99b52536c16c8f3d1b0d36a637d87210e4e3cf427896ee9b0f1bec7df82e099b308941148cd89af318ec3548f8e861b0dbc1b58d79061a391c12093ae861b36a46c38d7906d6379c151830d048235947a08e62861b36247a0830c9bcf35e41b58de50482382a6d4cd7906d61afc1868da9054a4f6a6d4c36f06d61afc1868d790482391a6c3cd7906de0dac6c38e79048238fa6c3cda91c1636a414b93ae9af30dbc18c8f4f043600642da829323b2355eb5093a51aad2e4e5a78b9305124f126b5c6bf1f8d338e98a863299af1afc96f4c6182c651443ca4ae599a2089c6f24913806604aa186d3af061a3af23adca0b07461b6cb334753acb61d4c15282a71aad1d4e6bc82a91bf10c361528e0a84e70c34613836f06d60c64b3f9035195a1d6c86c84cb0a3a147c3a9827315c91d4e379875305d2275c4f289e713be1cc419f92130aa6379c4f4475b861a0c6465690352cfe309c1b7836b13b61d4c17589ea8ea70cfc7438d73055237ca186c759184e0c3419f836b0ea50c3618689da8ea73af49d7829b1cf10c361b5830d0ea61d6c61383190686244c4ec49b98bbe4a6a489d33518c631847794709a6463582186cc2706de0dac18c89b9061a2b6c3848ce315760d147338e8712260a8414f8e431ae6335c6f94ce395b6063413089968e13309c1a1836b06321c2473b829705323824a8b8d868e130dac18c829b054a0a9c6b595171bd50c3618c89d906d60dbc18c830d0e1239b41b794c305420a7c6bc8cd71bf11c2618c836b06de0b6467187091cfe0a941538d6f2a1e37ba671c319052e0a6c14c8d991c26335e76b821a861b4894a298225044e338c14d830d19ae4c3470454db83f63f62671cce3261a37baa29ce3f0536398a912c9131c8d26e67df96ee922708944898227061a26e286ccfc7244a1c8a42dc28f051a16d442d4c27a18227ba612c341157d0c5e39883451b1256dc14c93ae84e70dbc1b58319062e0d8c25983a304e64ebc1a28c2484e71cc4139829928a630964ea818d10ab09844b24273896604bc6c4834529b627544f3818d10aa259435f86cd04f609cc4f589e92426275a18bc31906c612cc1d1812f0e6215e41b7836b095204a42af81532eda30946c48d79184e01e49e083450f2a1e64a6d87cf103e203c18b83ed21b236643ad8753152a2804521854f02920484b7754db896604bc0c889d502525f1218bc2a50536355c18b8227261a331280cc3ef203132f607b80ed1979535e8bd85670a2a12ac2be906500e6122c40883d30622534e8ec9659269518be2ea862e929b253488b51fd8e06052417091fd188a0622a5dc13f2a853dbe2d78f6ea8eb218c3ce815c8ba317441f351898e625ce263fcc7f23114d0e0a99342a807140c50f4c0fa3ce05240c48c0f2f263d729eac12729cd4f3637b9367824e1dda9a7ca13070e285a98ec0cb23593a263648e888a07140c4f844bd825212f2925c55728ee11a492552f9864e41eca9196da8a07283428189d6a5d31afc71145038e5e140a96ec12728054abe2368394a557145c036849b27991b163778511260614943625297831e3f5a810d0212075471e28e8d18a33f0a5c14d8e12a1830dac1594b5186520cec1a08b50a17313d49574ee582aa0cac772503b8a3e1bdc8aa4fb38aca467a7bed45d22da3e2a77ec48523293b460948ec5a1d6395e7868f7c9ad3012421c8101011a037a6a5ca1d143251c450f4ce18b8e07b47684c2193ce11a44f44c1793d219fc4f14943800e3d9a469c5a3182d22fe36986bc917b14641cf477b8ad651fa3b7c5190a091cae2b884248da3147c1f1447183f631121edc5db046e3b521cac52d0a5e558c20442b9a73632aa0a2c1532b5104dea3a83db0a122a52093c36508e20e5439e87370a7204dc0d581a50272049c38183512a6a38c427882fd1f221b946704127826e04e40d481a50b5606ac1b28471072a1cf439b8145024e12cc36781290dd230848e383691a3d049e0a98565113622cc456833b024e4d020a2c1530aca1cac29c895f113622b419d926f26825cf445f413786ca11c41ca873d0e560ae43688137028a) (ReplayFast.packedGroup 6 0x9549d58b9684ab193432c865f055e06d416c82d30cc21d6c0c981eb172a13dc5be962b04aa1ac4084810b199e084c5059667189909562e086af0be2187466780fb04aa393c70c825b1a3509561128e0304aa37625cdcdf1044a39025cbc5eb0bee515a5cad449199e22623adc2af036a0b6427b8b7d03d60b4c32f86591ac21d6ca2b8899034e1d525bec56f0e721b5c3af475b8cb2122415781b505b207ac27b82d306c6358444c88970c9a19642b78c1b0b821d7c30985f10eb62dce713823f1c8d187606e861d16e6397c76482551c652dce5ca8ba5173a118c5cb4b69844a38625a1c3811bce03720f5c661104a07aa2a3d1d9003200242b7937d1986145c94041eb8cbe13dc2b782d3036a0abc16c81eb0ebe1ce4987951326fe0a4c661851700164a020f5c64d0cb2197c33082fb036a0db427b856f09560b4c0c682af05b245743a886d7168607ac2a38ccf18763b642a78d6107f507ae36b84ab168e2da416082cb2d3a130447985c11f4607ac6314b699c26282a5a1c4f70dae1d4432686590cc20bec0da836d0ade12ac169818d055e0b648ae86a91686193432c865f0cc2151c6678c3b257e153c66e8ed90eaa0fea5a3c1ab2a7d2d0e5059431280e32c227bc1b506c613dc33083a289ef06d427b812f055e0b6417e82d316861b4c7404b438cbe088c4128ccf19ba512461d818d0a8e193432c8d6120d2183cbcc872109d21d443ab95b289ef06d40c98b9b05a6063415782d922ba04bc32f84f7168e1afc7408de906da0b045b48b4302520aa44ff834d1bf52da64f286cd13d52d1e35f812f1d0237a41b682c1168e2cf43668b2c968f1c245a1cd7b048e356227bcb11026e45745a182e506e60c945a384f71816245459e4b47968e402c5024b47968e21744f54b47826e054478f885d15192d0e5a38b4316d2054478f834d151a214c94c4b6993ca3ef44f54b43825e27544ff81291ae24c246a982fb035a2d0a5a3cb4716fa2da455f8b73014659e25a3c9ef02a23c7c5484547844614ec2a385410a9a3bcc6678085168e056a5cdcb9b05fa06d4672819319bd2e6e15781b505b22e6c0978ce509120b4c0c983630cc2196441283a3199e358408280fb0b5e12bc39c8da9000e374c35484470a6e1d7c3698cde9ba7084c0e6858f143136a6330865f199e15fc0608ed90eae3a026b0c65f0c9a209466780fb2892337479a90a30b8133960da818d0326280266fc9e702a22a549e08a88973706d40c6819322ba331c32f8b9a99bb006ca164cc786820d0c5bb4c9387de054c97d4c7d8aee553a5cdca8914fe29cc4f38a01153212a42af8577019e0fbc0a987312aaa22ea498c46312611d56244908485a7198416944f799be27ba169c1a5036a06340c9836323024ee499482fb1b52197c32c930d299e545c004800b001e00d40ad84f7021e1d54a1a8c1b05a60e8c255856f07b6330ca3284ef09e23cf435894db05bd0b4e0d282af05b24ee417d8da90cb2533c0078c1b286a545c986865f257a2e6c29a85370ade1d5c93a921320d2148437f86bd05a60b3c22087058e0a31061138cf29837152493a9124973736a43af8f3d1736089c6728cdd053233025cdcc4728ca1ac4a6d87059c9e092c70c44f78c9a196432f82af036a0b6495e82fb06c6122435783fb04220b5c16781c720d2449425786bd0eae1b5c2a783a304af31041138c1a836b06d427b831904ae4c346f994ce84af13dc18c81b504ae039c5cd87051a1e4f3c1288dd29737357427b4b9980322d1e00580c092c73cfc16f44f789ee0dec330896289ef2d1c1bd82fb04ae198427b4b4786f60bec12b82bf0446258c1118deb199e197c5cd41b59732095c0da8223168e51cc1b482bf0cbe333c1118b9ba0964caa5ccc1b51aba0dea5a3c34f27721d5424485db25364ea40de4755a866533a0dac6610eaa095c1a78f0322ba51cc8c08db52056372c11f8daf188a11c40da93291ba231f41dd8b4717362b448868b9892c70bec9dc475584ae039c33094730e0b0d8c34e84f71b4a36d40e982fb050a0dec3dd87af034208fc8158dcb1b5e17dc1bf81a705ae0b3c6b044fd89565c5a27bca0b1b4a56f40f182c71b7d095e1bb831922ba095c70b8d5d0e09095e1bb831922ba095c27b8705228e035406884fc8e0b50c46e244fd81ba039444b8f0a89ef0ddc18c837905f64ee46f5865f04ae470c663425786ee0c641bc82fb277213dc6f5870509fa17c435880fd0202331c50590a11926079470882571bc91c16007800d06ee1d543ac837920d21bfc35e82c109fb13dc1bb831906f20bec6f58962851716f437f828b004513de71b8e0906ee0c6427e80d30d1215fc3ae87590eaa197c32c97710e0a056ca3284f52166358427b95348e0b007c79a86ff05170a2c35e44fda2ba0de417d8e370c9a382462283770d36197c3ae875509fa1c14009801901c913f627b84fd0296519404580e49c6f0de417d8e09188a45748f38149228e1c14326869a8e0b16bc38294969c130ddc18c837905f63822709d431196138263ae87590eaa197c32c86ab0d520444089904b00625af47b380c1002202140448075277e13ac2a784f907c137ce01a810c9ac31d643aa8d609bd7509c7a79473022204340088009093601d26f3c4890889358e09490dd1e1a4ed26b0c6bd20d1357e094855f1e1e)))) (q (q (ReplayFast.packedGroup 6 0x5243828489060a20fc6f386a90a96062c1678c3516ba224cbcb86b312c52d763908b951d050b3e0e682cf000e04aca7c969c860b226c089875502920364382848909fe0ec418281cd05c10c161d8814909fe2d7401183a909da063463181cd0e460b7c5ca82930b4e16d4319822118822e6c182945712260162620d3b9006a01625cecb991bd252e49dc47558226063406c84890b061d545ce8a250cba31049ba844721a220fc358817b0a86152427684ff07620ebc67190ff0e46318c06c835926e9318e79f94609883289432e86890d52283c61a81cd2836001c0dd8b96986b36e4645803529f11d56089818d0eaa2e74512475582260634181830b0df6052444d80d90e0a12242c186510eaa4dd4223883f0d620afc29b85430a9213b438c937d0d7a04bca46475581b2044c0c6889b0e0a122434c8755021e493401a962c8eab036408280b302561d5402c977f26f12e7644d82231e9e4eaa453d5c113b9044e06c84890226229a5ccc1a5035637a2453c48901b21c14453889b02561d560d587548227044c018811096232c448984147941e0b9c506405981b2043c059948f028e01622f7cb9d1b71035e06b83f10bdd2e5678a82f314392da616382cf1aad226e44d8b438636240e330831c913703643828489031a044c0888031114e240c345889a920703642448447107e152cb2848a781b2008c0a3947901ad226e8a3888b1192443c44d4755834a5a72290c1bf056d0f6e4818dfe83eb07d47368def054a39fa0dacb9d141505fe4538a7c805f1984017403fa87e39d2017c1eb036a00bc139803f02fe095e6d28dbb2cfe40d4106cdd5055235320bfc27327ae0a1c139817e83eb467c6fc829f1d2506de32c865f271a415c0209157250106060fa9419021900fe9dc802f036a32b413981eb007e05fe1b493d8807f00bc8c09329261a06d41398f0306f2533c0038009006a00fc08a95cb021a122432686af1f3208443908cc30a424c2c07281d1030230d47d1402f82fe00bc01d94ce805f00bc0db81eb036a05fc1068b4304ae041c07c86b11a2230741248dd884af2d0c0f5817f005e095c1248d1101f6367212bc1b703d606d40bf820d04ae2e345a1802f190207cc32f865907b637643aa849b14212d0e0db817f036a0834017823f1bb21d540848da08eab307435843db876a482c6fe83b7077637fc0838c84805f07ac0da81b702fe083412b8659171a197c112802f076a482c72483b70776392c0838c90805f06d40db817f041a095c11281eb171a1a74017849b0d620f6c3aa4907991a0f921edc1e70b8e039c1248d1b01f2324401383da805f06dc0f581b502fe083412b8b8d03ce08942e386590cbe1a74073920b1c9200bc48386b1183a2da41ed8c9101f2092468d4907821236c23aacc1d16d117be003801101810f6e02385e71dcd095e50583db03ce07940ea8cb504ae38d21edce0f03e6077c6448ddd04af041c02691910d6108360da81b7041a02045be817f0cbe412cb4e8b9905210836106837a82ff06dc0f581b504ae333c2f783db16fa3b4c987875102fd1306033820e82ff095c0f58ccf0bde06d40db83db16fa3b4c4838c5d261e130447986df23b22d1c2b784ab0cbe19343aa906907f6534c2a78007001601ac1078fa3029a06340bf8376920f06d40db825703d6333c48383db19420c22483c37b28ae083460e8a0b0d62126c8a88899972a383c0f98c888eaf599c505420d841a084c0269191282117be12b81eb199e06d40db83db16fa0a3cb4e43db86c60e8c1bd8081141636940f38dd084af17bc2ef81bd006a003c9dc81a5036e193412b837b022a02040fb86ab16fa0f6c2e084ed09de17f212bc1b70cbe17bc2ef81bd001200d432688990eae1d449dc800b03d606340ad8256913314f41fd84890d6210fc08742578bbe06f400781a506c613acbd280810746226425782570a9d226637397990b8117be8c095172772330c040837b06e6063444c85ef000e533a2f7c1b5232207442fc85ee91334ee40db821100d6533a382c383168517be8ba8360836f17bc0db85cf03d6536c94d86a90e0918766208e50836f1abc2f7861d034a173c1b183a316fa22640db861320d1187661c837b11a204522f7c1eb036a17bc6678c8314161874641890703d606d41b68c6299432d1c40c4c63a83a318a641c90703d617bc35781ff041204541b68c63989a38bc1208e1a989b08fc1238e54920f07ac2f78ccf036a0d8c1bd83a311322df45ce8a0b120e03fc605cd27174b090c7284b9d973a2e5460981e303aa389a5cecdf903de076c6448c131bb917be0f583630bde0deca24810527560e8c5be890714162e5e5ca8df903de32225cac1e503c63282483c6130416069c8344903844a392a2f7c1eb27561abc354864d0cbe06d41b18903141617bc5be83a30c3b56f460995928bdf197c3a188090d5e1934354890319ba282c47785cf03d617042f785f12b7a03ec41f861c920723bc2e780810c262df466e85c091df0e041c1844301b9234610294248eb7320c71344f7942228544538a1285b30c0490942d3a3ae3d0c222425ba5ee06e212acb7d0b8106d60da81eb8cc220920dac2d3036a06340c982af05b24574330865f03d6337466789071206234488688ee83d7193432c82af036a0b64169866103d62e5427b8b7d0b82) (q (ReplayFast.packedGroup 6 0x119c1a7853325ae5c3453e4e658e5a06442b1930720fe127429d859d09e2060c0c280c5064a054c53e84338af20fbc34093bd10d610cc4374e53906e22bc9b08a909ba720dc4579361054e29c45478a912dd22a2a6cec8590cfe4202457ca8f13fe0a9c538947710b2038c6ce82a714e251dc42c9451115d22e6a288345117252da6d4c6f71a9340bc9544c81817e33ca457d3d5152120de4f28a89054e29c46d48837115e5ab46a482fd17360d3c1398372915f22bc456856313fe4434548915d1482489c6e980e30a1e20a4531858d204211a4545483799022e7441b8d4899032a3c4ff910d1fea2a446d08a40906f20dc6404e4f814610226d4c2a714e22a24afe89e502a62a3c6d4802f2f3625da6d4cda9190235226d4d15d1b5139160cb8dc29c871c4497787949c7f1c8437a86e8927f1eac49f4e3981920e9422d927c9c4f15943648d149c3744fc5484c0d90b24024aa44a2dae163bdcaa448458bd61c9a153ce27108a4b441538a8a908b279471382a70322064c4bb8a8b09220d8c4228a2d0cc60e8a516c223013628b467994a324ad211671388451c8522e6435879510b2425c44d4845854e389c45c88451172064c545897726c21244ad580e1145b3aac0778d2691734b44545484595160dac83584ef26cd0c5e45c9468854f0ff442282a71c4e38fc516921706d604bc90b83171c3528b64f28e27054e38e471f8e43228a15a42cc8507145a2a34531860306322a443778c0d151e15949368d149c870dac0c8812f13fe0c5e18b8a909c7f389c2b482a70d3a3bfc71f851d238e485cb95938501ba0dac2d94e3f9c4e4d8471c82a7145a0c6409394e7151e2a344ff8665148116ce28e874f0dee566c00a85b3034e00340d287270c6201cc1054e3993ca0a9c6ae81531c4e38fc1c489771c722a3a720c4592bfd0a9e6e18e27054e0d8c1d18e3f832609ec4bb4e3d8cf63ad271cc72f1c6f1594b7690b72b6938d639897071ff1389e1fe884515111c3e1a18e9c854f0ff44228a8902d60ff442282a715124514a8f870e854f04bc1fe88451c3605a40cb8eff0cd60a9c040870e9c372a240c889fe854f3a0c6c2803f054e0a8c758938b1c0d328679f8eb0908b346c4f2481799422112294c5291f86425c7f58343113514a6415886b06861fb21d3c5290e6a00140a083a7102d38662ac912292c314e42a4842482c7054c2ac832b1c26058c07a80eb12c1384e3ca8fc301c620acb1b4e098de6309a6fcc3191b8537a60a995b49a3737a46f38d1b1bd232046d08df91519380e1a08e01905220ac3e78dff9f8637ee7f5889a9bf3457499e8a8e981b1cc43978c0c990315642c28a8b15221cc47fc8c81068621ac4388149069e425c81b8df9026e44c26fcd6ef050e3bd26f4cd1b1bd229c26f9c35511723e1a6f4cde914a6097c3318a2c9be315645298a9123722a326f5d25d20c65c440b09131053213547ee8ef49bd337a49ea855915224bc45464de99b4220de8db82fd14c62a44398910d068627fc0a4834f2f1e5bbc4bb8287106e5e344144da186a24f3268dca711b42346c6f3ca531bb309b45454d1b9a3636a26e9c559254627fa68dca411a920cec37b81271a364d7c335828913fe28b46d8d227042a5a0c3d14da19b4236c2418ca8d1062294a6d8ca4112c6294a6d0cda11b5329042c281370ab244c441480e31ac22a449138a8d13fe0cec17583531f9d3686538865f1a3536769138a409a37346c6b0d10f1481346e5208a8f15223fd437b812726be27fa688d287203a5812672c12724691bae06786ea99c733c466fc21f275532d622580dc988331044134ca18a9a3e1a641c82b2a01320633e89ff069a513c414950109ae13548c6927a98c702c487d4c41a45a20a261ac47524912e761a993cc97370bf4b454b5d869a5b2a5a3c3291135258e17383271c0241f426b84d52f2a1f6a44dc1532dba15943c0879691271a0475a483f89ae1ea48184755a69e284221ec43d047913765cd843dabba53da16bc34f226d0b5616a82d724f10c161d2872d060910663778a6f14be144c30195d310050fde2b385151dde174c7be4305869a033c8d642cf8cf61cb42b083ef2de21fdc42c955285230d14bee41478b5654dc7be411389ba0fbc84440d78a2a53acaee8f7c811f19fca4040678ad242f2029c05309e6153c21e808e80b30c4420c917a8073122406c87051136044c0c680590072051c5a38067021e0a4434586a9041e035ca4780b3038a0b3a06bc0d90e0a019c10782130912043c18280d703a20b04b4e429181b2122408783050e0a4b0c9ba844726ee14dc2a483f701660a442e086750ebe1adcb4e42918b4e4d2493f85d7058e0a446f442cf86b24de20a3c1a5261a019c087405981b2044c0c6889b0e0a122402c830300720b3c3548c1d186a2d740a342cf831a0b3a0a3c3031d02051c9db8e64859f122406c84470a924dd487f8358807304ac4898039021d016644d811301b20c140c6870509120b3c18586fb00b24dd4223883f0d620afc29b854909da1c649be86bd025e2e7202cc2cf1136044c3aa80d9060a1c14244869912c62d741328b9b020a3104449805901ae008a620cb9b01664eac5054b9b999e08f45054b5d834a3104a7c4963834e0734bbf800726f10b3e06c82cf060b1a2485142cf9136044c0c6875501b2) (ReplayFast.packedGroup 6 0x3e643658f0b28e23f5c17984b306c6065424381030d2e04bc0948d0704a2365a7ccc26d0d963c2c94b8f989f7b1bcc95a4fb380d6462a7d7ca7b1da229b27d4c571207d3e66135897a9e6b0cb47ed8f352df53b9e3cf8ee69f1f0cac50449b184ee26c27acc47923313d062828fa32da13b5e04d94752dd934f60948d3c9a8b44fc76b8d449d030bb47fd46cb9d021b2c79ec32d1ab131f69de8c7d10d53cd614d95b69e173c2c7404f0fa0c22a5a786ca971dc220a4804905d14913c2e136906115253ba63e790092ca53b9e43292b29d030bcc6b9c26d153d35662af86cf2a5e4b326a3c2e72da535165008a09140e5f2c4fa4d43825244826a0c5711a7f19ac18d875e9a7b1b3c7d94d03824e3e1a271c777064a138a5cfc66927cd2e66235809d2885187e2d1861f29590bce179812906c6054c5cf8b9921d61e7c4328d03140a5bcc7408aa10d7e15acb328de7063629a43358ed114ed340e8a68fe71541205e0c788168dd711643754b9985e62e645cf8703152a04a47338aa1229a45dc5028a8302a21e847d78908973f12cc09782f306c6157cb318307148e04a44a98d45140a0cbc6b9817d1a0201e4144879504861f3c1874b9985e61d6e1368a9a8a4745d432a909085e7148c1b182f30a3a4f34192875b02d243e429a8b991a060b2415f87bf173d2a363978a8c9a070d8c9e683250f7e58725ccc52305e61d6c9e68325242a1efe35f8ed48eb71d6c73297c304ca27c23adc3630f7e0b9428e86f72c3a2e6435f97b504d6157c3ad896c8f7f14743df923a973f5d7c06e851d0dee160486b801521c52e66aed90f88f7f1abc3548b9f23810d960cf8dbe85e70bcc1b181690f910bce29193cd096604bc1b182f306aa066476b836505fe0b1c15f81291a7e350c6a387bf1a7a0a7c48a47bfa59208fc6a043658dee403450089f91cce054c7688a070cbe27ea179c52305e60d941b184b3025e04a48e78d848e37299453984f782a63b421b2c36306ca1bdcabd92350d0e4f3427b871b06c60c74259812f0252307c6a38e2102fa35641248d0289ef0d8c1b292350d16587481d850706c60c74259812f0abe04a49358a97150a29ac03c845723510bce27b82f28eb704a43df44f78d7e1bdc806931112290bce259812f06c60d9491a87210c363b9c1469213283a1bdc806868b0cf22e6432f8ee909ee0bcc3ad4ee78d16037413c81a51a3d1d6e009800b037601d43ad4b9986c60d9491a868b01ba12cc097831d17323b9a779c38325113ba61328a189dcf186c98896cf256209e419282871dce099450f4ee79dce567c7e588289dcf290c77382ed14313b9e50c81530e5e426276bc50914013b560a890eb2bd63c7a749d04d2469213e367842c8f7f0a2442792f50f7e135c26a97949d0f3f4c2a293149d0305442af81612bc63f5273cd0b70e8d39de2818b8a9ccf04a47d44e6586aa4f32399c16313e9148ead387330a46394e94b818f2b1d37fe2da86948a471ccc2918d2d906209b44b18a4494fb03648b545238dee157c0a4835522be20c4284913104da148c54e47338e6634b453e9471090e1264226851d1be21cdc4fd86f702a2297c53783a52ad934b63998d2d0a3a37c44fd96f314f134b639a815104da2a746968a929be3124c8814a8d921231f43d144e3819e138a399c733151a054c6f8947109323b444fc4df18abe2804284913110563f0c8754a8d82a229f4a38849904da3b445334a7d86c61f262598199025e1f22418c26d152520767688a3a8e671ccc39ac26d14051cceb7986cb84da2a7215bc0e30f9e564445d42aba496280a0a0ca8d0282358460482ab152227fc0a8829104d625dc02f81992b5629f448480e30fb65612155c9ff042f1bbc19a957282832a346b08c090522085c19482ab151205044138a411c02453454742aba1520aaa10bcdf11512085c155ca8f223e240210bca91066e51bc43590971bfd0706a4391de828320c4544413b87de114c2b1867d0af2054c7fc8731103904960659732800b0cbc17786f105124be47748005056e0c3c3998735027605048f681250382085c365400582a60cbc1448ee920f60aac42782b7061e04ec0a085250e661cd42e581c1042e059401580049bf720ac7e183c49b3b3674a3b4de7aed24a9a089c7310af2044a603c26d180d374e84b8dfa9ac30a445294593902e0d540a487030916164c7c397a90a9a3d64a8c4c098522379a5fed0e910b122be2889352906f1bbc236872d0ac24782148c29113c90a9e15386810cfa2fea233c47f0b390a9e5fe8c088523119c14888370ad606446b092d714fa20dc6b0911f12ee06448cb844d1fae4d841538a7107de2a445468731115d358641b81910ad64a9c7eb9361054e29c45458a6315222a3409e8a7d260e4da2148c46702a620dc1538a71052200bc4bb809d13fe374c53e8d61090a2a44a388731068a2a348e988710f524a7a6e9d76512ed35864bb82a72b56198407080bf2a4922be3779208852320dc2b582a714e2158c4ff8a8b052229f49569368852315ec1f78453115e2a44398867b05222076435886f103a2014a9c48afa2ba0acc52083252975119e54788af1ba6394c233883703223ca429d901b1dfa1cb490c82a714e2298c53e91b51481119e41b82a714e239944bb872d106e0a9c5388a8d1ac21bbc0c8921914c6))) (q (ReplayFast.packedGroup 6 0xd8c389898096230d8c3898a988e371c6c6a046cb9a36027436548a9813a3b6cb2f4847854e0d8c0cf958e8ecf1a2c91a46cb9bf6597a1e2c09d255e56a2153c27d0d960f14454818f252e5ed483382a687db0cb4b3996750fba1f3c1b396dd05ca57ca153c18f260e1d845388697054e30c460385630af21cb41368bfb02a60cb41f796a8878b1b2c13e83c507da132c0918765221e132c9c6804106fe1b6c2b785190956160c9be81392cb2290c00981190df609b4549915721ae4e247b4848918351d9619685590e625c4403c43ed87da136e2ac81530e620cb46f543ed8af22a5c398832d0aca09b4549900710d61d943b393bd09b60fb23f6ce012e221fb46e9886a8073510401c43c58af21d8c54481530e620cb41fe85632e220f148318b110b1a134426a83ff108d2d1e234924894bf063c8334831895657747ab46cb9ca609f441886cb15322a4426581230db6156444b80791f8620ac1328a5f1f122882365c8310d962fdc54c8a7b168e09945104b47954a054c1948b471c022a1c8ac8a5e9297401c3ee48318d9609f44a58830915b59c491b867902fe22b48108a629297457c1aa83630e2629045388dd922f2258cb3892370cf2457c192894b17f25b6c81087db2e5a2fb2389c56f0db6132c9c6837f0e2520c637b86cb0b060d8c4188e6522f2049c18e93cd2b1e48d487f8c5902f605f40bb86871a4e2ea428c961d1a421b5436e8e2d203e06a41298e5097530c7462c85730a9e191404980111ca20744463c2531c5920c63658bf70dee231c696814910622ea41368a9d0652054c7008b4722622a0428794c714cd2ea61368a74968f1cbc228858d10521f3cae190809517111406e48c78d9609f453888c71516492c54748c784fa09b460146cb91521b2a38dc73b09961b6c28c84ab26fa04e408c912520ae4c5438f47138272049c7c386f7206a1dd428c84ab0b063eac38f937d20920c0c0ab97028d9709f4389865f0e360ff43658a99118e297c55286919f4e1a4482048c7905220ac3e78fc31fd62d1c552489792c6292a38dc71b20a6146425591791cca1bdc2c18363024e5874ac793cd246a43fc36a817b0d0e407c4639600903b225c0d493aa8e370ff4331825f0e351c4e1fe827d06c620743b184cb2c7e2e64091871315312e6636d85710e6e34fa52fc5592262143c536481d9ae60ff42c1881d1062049c7c3851914be1afc36a88c712c62924530cd831475231e2b69053096a14642558fa7071a231c09c85c1071e471252fc56d2086048c82087138ab201e47e1882b2262143c389495382461afc82249158cae377a463c48f2c71207613e87628f9337849be47bf9eaa19ba3b1cd1b15111c6e68d8ba88d97346c60243c18a16113c1e04333832a370a13ec33304f913de1368a44897715dc92243338e620cb4094855f00f21e543e78ef51f861f74804876506ce135414d891485e75a9c01c42ed8a76416a13ec2f3154612ec36582f304fa1d8c38d82e50abe0bb40a883392df64a7454b851d2fc229e419986fb09ed0cce172833305d91d8e1b181530ec6137c5cc8a988ec7231c504471b86c6137c3e444f79daa3b4435f915514d50cceb7d895314910bb6503872d1cce4b3469e8a0109aa142c43589f90ec6125c86f427d8d9612ec179855f06c609f426f82ed066613dc94e86fb201a197c38d44f785da0ccc1b184df1f3213da199c2ed02a20d8c26f8a990a123c7c390865f0c4a3eba176c36309be0664504832d2b7509f640e8a5f067209f437d82ed0a3a1efc39142ed903a297c17690171e1d0bb654b87311e6909f636584bb103a297c19c82f309660d8c1ad8a610b0a5f84960827d093a0ccc17692632c2a0e62176c3390abe324c5248a6b14f2352c1c382ed1d09324e19c970f227e3acc75b840314790cce28e97990abe189caac921319f21bb437a86bf1fc20cca530cf0d202e35145214a5f903a0bcc463d6f31549207625d82f314120cb425d8d59140d13de4a98a428667189c19988c7093a5e5a25dc6cb05e6157c2548d530a3a5f84bda8d97223651c4242881d0df63a0435f8a5f09ee027425d85790252057472b87951926298227bc4f712e1297e72e8a5e903b51c4242911b2fc23cf47df84bb2eda054c40e4fbf93025db44b64f3dafc229ecbb68a3c8977157c2598a6d29d22a1c094850b09753a06357871e9b2f0d8c18e84b324ed09f6bf08d9725820b94199827d0e5a3a047fd8f3c936304a43678fbe915725c43b5c72d2b2d09f64bf827d143d0ccebf088ab0966189c6cb92c1092e0b947e5897f149202743798333025226c40ae87950f361ac432e90090ff619e4206876b150a11549274fcb8e5a3fec4b681290d9e02747dfd71502b9365ebf088ab1b2e25fc535809d0252395e72b815c9b2f1b3c6cb48ab94f222ac51e4f3d84fa2832740c96d1d0225a26cbc55f1fe220cc51d8863102642526a9c6cb05e6365c79e90611aa53e66770882b1f8620a480484b320ba55126a9c65f1f3204a4259812f06c61c6cb9a8a190cc2354a7cccf3d2eda290a79eca9902a62e662848f1f0cbe29ec5cc89811e7a1bec8ab8fae9e7b054c1b190931f5d3c7e35f8f1e9aa70c6c88e93b9035a354a785c6250a3e41ba6cbc2f31b2e3cf478743ed8cf2091453f949f091203641f684469b2f2a947338a988d97) (q (ReplayFast.packedGroup 6 0x1a1c341868b01ba17024ffd2370d061a1cb3880dd1f9114ae2b0852a93a71584a4c49cb8e5e42724b1c7192d7124be29b96fc9203074c65848ad8a1e24ba454d6d504f9226e0d38f1c9093175c66447d3889e49ca3a5c5651bad193619387d2842f085c833464398de03b4634432f8506280a15bced92b5d085e15b832f0c8609f410b8a068c870adc0c7864c865f0adc1978aa4856f0cbc32188a914123e3c0a9872f056e59d2321c32f031e09f4321826b13010cbe135874b065e45ec24e897e89bb201426e443781d631d2197c74b04d60d8c87b843704fa45ec24e896d05de0cbcb9d47a18492349a3b2c33904fa0bd49938eed2672048c3ef84d71f16208cafd475b8c0611cc92846438c8651ba3a5c26b04da2a744bd818f02a61cbcb3a8a0301c61f3c19594fa85bb460468e427d84fa014c16e81408e7f443c55144f781962daa16ec26b09ee014c4be8a5f05b91cd62e9862c80b34d54ba980588e2714546f8443782921c0c1aa8f872f52153439f84370315190eb39886a8c373f046f8819489ef09b41b182dd21ee014c54d41258d02049226ec3ef0f41136e287959e8663443455142dd85ba014c54a84db15450b7e8e7917e85bb0b7416f80530662281412f8a3309ba198455044dd8ab2384c19484f709ba226c1218ef110b10b7630d82df229a05241aa870300a62a8419484dd2dba0a1c16e82e50c85186e16f805312c6291a27bc1530e5e0c5426ec72f0ab21f3c42c874a87db0e041c18cb48663014c3ad42df80a62a52153c6f70c361b541f6405384fa014c153833105bd0fb637b81272aad0cc628e836321ee137c27b83310df60fb439186bf09ba27fa1f6c3ed13fd0cc627b836321ee137c4ff8761066113de28e836321ee13dcbe08265142d13de1b190f715220d8c28e910921f113767ed8a8e87db0b94b7d8a8e86630fb452042df80a60a9c27b83310e6a159c28e836304da1c4c35f86db0daa1d9454f8f2905be45ec0ca8bcb063a0424249826509b91d967ed8a9c85bf0bfc36d97d30ace15f479493cd024e0b7c8bd8de71c3e4cfc0ca84932f425424296d7a31f250b7e005800d00120bfc36d85670afa4f340938e1f267e056c7c941c59f165174020851d0a59052e0a581c505bd1c6e2b293428e271bec2b3836320ce45ec6f39389032a124c7be452da0ce45ec38f819509264612198c2a709ee159c28e805306c61c4c1988fd728e21b6c265938d1bce13ec0ca84e700820c0c6f8810b00260e748fd8f4d0b464c5a198c71b0a5a0cc4524452d8eca1afc7ed852c8ecb15940a88f8b02460584773852c8e270a9c27b85670a3a014c1b187131fae132c9c68de7032a01046f892808e27014c50184f7054e014c1b1906722f6065438992dd14111c4e4e58b5b090e12642498b5316ae17a45aa44f784fa37621f6ce1b151d0cd637b851d205e4dea153c053054e0cd41f686db09964e3402084f70df6455c92c44f786c606641b194a510910fb6153833500a609f44ff8a890ab22c4468d967101ba22b219ac2a700a609f419a8dd909ee0fb44e984ca87db132c1b183ed0ec913de6ec84cb02724e341bf804123b23f8c36d856f0a324dfc1b184f707da048c37d8be115322efc17293fe87db132c09c83ec89ef09b45ba43ed89964e34020837f0db615bc28c84ab0b0248dc39b8b99121e487432a92810a8e3734a69433580a60a9c13e83ed09ee132c091833517521c4a3b2c1230ec913de5d484cb02462ddc480919309ed2efe0a896f921492dde5ac8d4716ed2ea69c6837f09961b6c2b785190dee48dc39b93890e3e18ec7e99035117e04e42e047658eca2822588d29d15211c4e3898a0893a7048c19a494b8dee33944a5903a939758cc50349778dee3394b0e894b8c365d82399c73312d924061988bbe8c37146436e861b0e3d211e28791308f43113c8e4452d8662292a205c0a32bb25bb4296840a866b1e847e1882b2a020cd426b979c86b70d6c4e58e9c8e370d8c96e46438e5e15644a58366854f014c15345ab8f425e747e184d719050fb64ff833114810a9e1b181992b1d06de234962680a709f4153805307da15ac48086db0c865f848478f7d0b5606da365d38d0db65f4c2b594710b061bec0a48f2b27121b2c1e38f7c8c87132c9c6804102460d8c32186db2fa651c42b5851d0b0613ec36582e5230a1c7c37688470e36225e1418a9e908f260438dc32d21491b2e36d90530e350fb6153864d00a61b2c153826b07d9190e4bb864287db159c255851d0b060d8c44b91c1211e12144bb88470df6052493c83ed130125de2b3908f2fc25f4c28e86f71cca4e24093961d2f421b54aab48978c86225c454c72d02a60cb47749674912f09b44e946438ace12ac2c186f71e52049c9e6877502ee05ec32194670a9d211e4c0963312d91b2e13e82a712011936135897e80a70a9c13e864d108e014c36587138996048c3b246cb80a61564365897680a71d0cbed87610b060d8c0cf8a89095614642b786db09964df48ec81390026055c08c91e703060d6406f86fb0a0a0ebc029938922491936153827d108e1c4c48041b7a71a0dfc26586db0c9a06da389cb1117520d8c0cf871309964e34020838506fe1b6c2b785190956160c44b86fb029214149be81392cb222a40c18a7b00a65a5c8299606912f0d8c38988969753) (ReplayFast.packedGroup 6 0x5f84542842f15391fd620087f5103e0a444278aa121ba202c80494b6909f4b3436784d521cd207eb94897d117225fa3fac7f525c22a823fac1510af6303c148475b8ace039c8478bbf172a32ac0788cf28af730145cc4053850e014c200851d154a15ec4c081932e52417c9ac8291025e1c24a7486cf1b32498c6c7457b954a15ec1488709109d15ee25f842d84de2a7a029c28708022a8c552805313025ca41488709215d014e5528aa30d92039ca3582910a2a12fc54f88a900a61a44216886310be29b409187f510461d6a25fd729130214548bd906b090a29ecbb28a86880330c40a8857b02d2001452d85650e5a31a452988a709524b34367850b1066293442c88631dfe207c3ce8813149e059420084be98d300142b3906722f643dc6f38195090e124c52b8a4d149e17a45284c31800a297260dd6112ce9303ea289674980f181c3678062980b1b3cb8a90ea8f571eac33d928b211a1394402886f23dd300e30290c497f7090c69341c58df61b6c0e2411388a6044a5fcc67d0d022f425fbc34f031a303a42bc86d20b2215a5f6ce2d049208fc1258d271ca24adc7574be1800e06c47d94a9182324df2167c453059d2746b3f937e9163001452a8a2f063222d4b158a8e90070a243f8cb7d13a111ce340845501965222143c28708e628045178a8f000a29541a78a990e1f0c6438744738e862024239851d0fe20c64b8d88b52c561daa3f8c00514ba27dc94b896f12121b2c0a98a5321d61e54804800515223fe452b44738e8622c440443c38c06144c23986ef1c7a200c1d287f101da0f0a3dbc6cd0c061eda5e5c19106ed22c600288b113ee281450486ef02a642fc4358fc31e26437414885152e52259c388826f13f641ac50148b197960c644584bcb800a296452e86ef02a642fc4358fc31e26437452985151796445a14dc51320f2180c14d870a97971454002818f12de1c44527906b04de295a5ccd3c115411cfe28986031c4d10ce8878a48850f1cfc219800514aa2a6454b8a01068635640a4834f12820a4454a85192dde0a1c6b5871a88672e642198a0714121cb41a18b5702a6281496f86bf0f2e3ba442c44338322406c0a4834f0a76053c0ab81891e522fb42198aa10e620d0c8e9886b1e262f2a219c0c503223ca42b2872d17c20d0c2198a9b1ff221ac7f58fb51fce1afc273829088673ca496892d714ee10cc5414be18aca06443648be11f692fb60c8901b0a763ca45528aa300a62f8643188131797437483382909733001452d8a5d13ee054c2b28343128229645cc8a571ff221ac7e190971fd65b743c08fb497330014bda8a9112dd2d5e2b286c91f6a216443190091026477c49d90dd0cfa27f4148956f14052a4600297c304ce283a39fc73f151f2a648878a428e7f242439f876b93ea443c504473f83221cfc3b58a8f1522291c5248a45242e3fe4b738d2e95230644887873e951f443c5248a418686250636488b28ed71cfc90c90670522443c524876b14751cfe5528a4b0aca054c19d93410d921b3c39f8fff052124260028a39221e297245ad277052122ce2b2909e916306446e148a9954a260454f814514f51f7e1a48fee8fbb0e54adf47c79fc6531a3e0c1d51c0d187e0d9861e8e673abca9d8d2687eb1394b8942df81ba036438291dc82b305640c5427da84e4eaa10bc0bf0ada37b20b1c00907e9014e2b290b4800b09f48be826d000a1f040b1805302d2085c1b1827d0332017c520882901c63b8c39987030e6e1ddc1928a8e80a7085c0298363116622dc54982df152205020b1c21706c605a40cc827d1532058c02f89808f8309f410b836302d206648f58151152e2904414805f01c649a44bf40059282242410b8a991402085c8a68a43116222d413e88a90fb61f743ef87c70f9e3f0c3e0882300092426484894184fa144417a96549213085c13e90a9152d225e54b864d14851e9e51d838714791d962af856314e1196641188028c3739e43a543f587ea48fa10bc27d042e014ca99814089bb242406784dd0f4d0cbe3d4816c842f085c2b383631bce159c10b8f2d112d085e30d82170ec21d9210bc26d0c360cbc13e8659042e14542b38a03153e299c0a887370b2a11342438a81074a1f0cb638a44865f085c28a8363032a3f041978b568c37186c32c8897031e19dc2268b9904da09f4377930714ea299c54083a512821a048b94b99842e14540c78fc10cb235ca44bc6592b4d186e77f889706c6145410b861b0ecb09b432c8a030eca2a7a5abc9670eca260244bc27d05ea225a4d9c6031d1d225e029827d042e19645ab8d4f06c625ec4b88603112e26044d4914d060e3a3a44bc6ef13650cbe32c832f0eca225a5abc65901ce569a32cc27d05ea0d8c10b90f70cb24534698826b16ad196613e82f50a2a159c10b906b211e5f4c5cc86591efa5e848a74b9986c643dc6988b9916af2d5c4c04b9986c614542b390f71a6241ac8478b9517312efe8fa928c9733014c1b1830719d202745ab8a7a972b14542b393550176476475f49cb867a272a497c543125d2dde1b18b9496eb0d548fe4b6b8df639c25adc02f1e912d5e856827c96ab009c67048bf8dea22fa5a9c0ff25212c46bf092c095eb171c91c4a91ab0e09f2547d00f04f92a261488af494bf00f4bac443f8a7a10fa520c82704f9014e3838052942f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c22152c349103d0a6602c8053044625e404d82a5017e0a640b4819719950a660298223054a02fc02c897901360a1c50083950abe0a6420c8a94872b01641528a73050e05940298a970e5a10bc54a89792dda218c3fe8c6514fe158c04d840b078a57641c28a93072a3c2c6aa442f92f21cb4b7688630ffa319453f881310b2402404d91df21ba19e414896ed10c61e742b1840b2bb205741c28395024611346aa92530a2e14dc26442a580b225e4143816500a60a943c08a4319ea2a5426f8a972c5610ba26fc78114860bf437d81510d96301435f84019f560a42152c059050e2804152840108332e6c547440180b20a94029897901360a1c0b2874b152e10044d88290880315b402c8a01054a1464029897901360a1c54b8a8f069e0524b77973f12b90a9602c8a9505330594377970900a50a1e02c87f4819b0d34a1c888680b305940298299080203342b58151050e01643db8291025e22d4094884b04e63c0cb5792ad232e113415284191ac62a0c80c8a68883329dc3668418854b29d46b18a9a80b30164148812f116a04a41398d4c80b305ac2b5822320ce0b741398e0718f6145402c40cd88020a9411180cd09be24dc33944df84461c4a066c51d2fc23bfc8e38df1205a137c066827b12fd03360a8872d20aa5bb471b896d10c225d437d82fd108619ec066872689bf14746f897e112f62a743c086cb19ae2912152c52b09be088cb9480bf2e8e088c16e906719e633441b78ce9054a212467f44df82a2137c2bd829089bf1454b94906b09be3bfc13d897d12fe25c4377872d0e7d137e54e897b15361b24365440188020a1c26f474b84e61d6a26fc4010e96137c3db8291025e22d409482731096465c243869d0d2e4b6a3dbc2232e52419cba380bf0abf09cc67944df8e9605ac77f87b70522157c094827b12fa137c4b847b782d61454b8d827b12cd1d2e2b5874b052204bc09487dd10961edc8b18a028f6f447c3db484b84465d1c05f8cc48fbb1d2c45a827325a21ede67a8a9a8e97088c28a972920ce5c6c13989671406026c8358c8089bf1bbc3db440184461004148852b09be19cc26f8223126e1c4e05f9747064233ca26fc51d1dfe485c6f8819109be281c094872d1dad14ae14886e5025e04a425f8d9889bf22ac4bf44bf8d9e49b45504401ae5210047ff84bf03225f844b3827b140512feb94974720ce45ec0c8844d140e27ec2b2852b0fb9100628a85672f62281c5ab8a04853305940298299097e1c4c26f84008e271c4c0a88005149e158c0518c608e2712fc38981510e963024419c151000a4f0452c47138e26054425f874b10651e060a890030f021e5429295b49067001452b827b12dd1d2e002911b20d6293428a8a5914a61b3492144bf800a12fc52d46cbae2a1d2a191c45b1a450a660b28053053200144fb8323025e229c1118edc8647159c3658f29031e0c8a365c6cb12110c8e002896f0136088c52d83230e5a32040028a5b0ace12ac2be82232fc2414c71b814f0f7d0a66029829902c92056002809b014626f2384cccf2bba3d2a30dc22306350a660028cf514b105960298299153230c440a8165154a0a1e3ad82731fad059661888150a3a186c0a88565050e0a4438486cf1cf2059230dc09b0146260453d819320bd0a1e61888150a3a088c2b3861b0d7e51749bf9181050d20566188833102a15ac11185152e52419c4c08273013633cc02c80be90672a8c6188aa50d92186c3728709025e366230dd7290c36260214cc053153230c414c8833052204a428e8a091096213eb8d8aa4853330c414c8815852204a42af8aa321ba054c40a8d630f3e29ec0b2816b01362602425c56514120644b8e9217089a29ec05189d3072a4ed2419cfff0322282214ccc312f722822143d30f270a07d2029c28700a60a6454c88b1097e2a5a217c42f05210a660298299145d207e40f8e828533014c14c8286897f0d1425f429995322a543988151068a52dc43590970626250454b82990ac619ac539481fa9923a723fac00514a910be0a8842e897f3beca28948b10b20a844194113a8a22162029c28700a61d0c4048113063212fc3adc8b52c561c4627d84cb271a1b6c18090351eb64c3a25fc319097e22d40a897290e2225f437794b70e620d14a4d4711863205443fa875b28a21e54388826f14e91fd68bd851520d611e49708a9b127e2a0a25fc319116a5ca425f842d13011e061a596188ef7064ca2541139212044c26fcfd728e215ac0a88169000a07146f3819514a6229c52684931d8a293a14cd4b710da208c4358fc302a2070c3c0829900f10ade0a8918885330a648f6429b89560ada089cc3102a205a40028a590dde137c4b793c114a6145487b8a57068a070ca28948b09ae212ca8d829b0bfe18145268a0f09323bfc0378a4f1fda158c0898a5089bf1bbc0a88169000a039c0ca93c114a643dc52b8345241e5144a458a5110961dec14d8a4c885f51444a744019fae51c40b4800509be28e40ca8a571f7a121c33d8a5080a70a1c0298401000a1fd42178a35103e0a441d192cd0a1626ba40fc51d02a25ca44b5913f14463f1c35f883310c61e743888a29238e5f8451587ab146110be28e842f025e207c45a843305fa3f1c5b586e90d6e08dc6ab481f909e0a42217c1512e52303c4bf834528a21e543888a79238e) (ReplayFast.packedGroup 6 0x20f241cc1c5131e15542c2898d08c6143c7558589094e20ac35786610ff23fac7568999077645c205fce071956071405f822310720ed44d88eab0572263c2288469132226541d48c65120d26c67038585136220f6756883d16a920e665581c510723aac15c8a29131920e66558585136220e47564b578d5a2d5a4e9c4a31902349a484c7b10f26242469384a38206370a083d3b313a502f601881070946533405e8e5101062fea251c585020e08cc72882451d5e1aac2518bfa999318ec35849cd8d56487231fc5cf1d563194338921d0c7e3abc92986a31399331e0f28c3d008a274a662ce070b8e32ac02281e5004e3a94b4d93b3187a1e349d587d927da32d67d28eae84b3173c3578671243a190412c8eae996339443998241058e3a72632c1e50d5218a47578a0b174f08cc454483d8b8e079401387b10f661e2c3ec93b327da349c6328eae9073381c2e38cab03ca009c25386ab1d5e28ac752969b27da20e441e87ad0f1606849d9822327562e86a398d269363381c2e786af1742088c4d84ba194be3a942e685850d5e129c1da81e5004e4f7c3d8878b2766349c6328eaf048a087c72842cd859a14124e6cba108a22e9a4e4c9cd139132861228eaf1927090c11f8d271c5a07e46224c83814a11ac0554b53804a1e4c3c58b530149320601289090f1e4eca001c78b014a000c0304c7b9ca231ec69381010833319420c4c7b849209147168b951d5d2a366798eab01ea31ec111861d1872368c75686b1151a475c03e8d2698f731842e28c759d5a39cc637cc131ca131a657a81e70f621ecc3c987d91ef64fb46938eaf0202319635584a298c300b407a8403251e02b262dc02d1e8e0df241dc1f310761e249f6806127663abc0238d27209e38b2618c38507ca304c7288da30c5223f2609c23f1c5a090c2f881fb1eba349a607ccf301e200b47038cf103ca068461e87b1000650125e6c02d137a2f343c887e9181e3ab42e283b706f9303e3548e73135d18ce70381a115ea074c0f181d51d5a3a0c71685cf182617c431982c10e324c3a602c07f01ea2a347568b5708312e66679802d038a16147038cf117321ec43c98f7b1a4e2f349c78eaa979b03d44de80ac9733068457a81d303aa3ab471685cf20e12e560fc93f696af17ac103913882cf33cc01280f11c0e33c40f285cd02ce02b25a9c00301e52a3e6c28a8f1c0d2ae60f982451ca219041dd85c527da20e441e87ad0f162bd4b3e8e071a4e08bc7c24a8f85523284b4e4a8d876e100c2e293e0945717649054a29877a0ee475697551d49274e69380fb1b8526fe1288eae937b100cba58ea4936319c432093aa935f1064728499f96a624fe1278e9c921301f407480a4918f231c69348f582163aaa0afc50b02bd21de21c8f2286672f1c5eb8387178507160e2893f13ce25041994713842a2762199cdc303220ccc0be8e9d0e2622e4bd492b704823942199cd2710ee259407680eb066521de6938dc30322125c47a8f011d56242415c825110ee3abc121824904be394471689870c8e1a642fb865d0d3600446f981d0929f51648c84947849638b249fc1c513ce24fc4a0c18f1b8524fe4f48dc303221e72484c98b01962bca45cc32906762b7a389c3290e2522aeb4d8eac8f3b09bc136898a88cf146c233433399565c8c679432d8cfa1e7218ac73306290cae324967a838b071419689d511560ccc45c832b093a51c487b95ab13ba27840aa89e313ca2a344f648b9865643dc62d95ab13ba27ac0aa89e113c627941f784dd0ab6568c4ef911b13d922c602f89ea91570cb441a48a9848a3942430cf1712cd212642480c7019e26fa424c99f01962d7a3adca732bea2992196c1c51b86279c0c9896505723aac242832c857303d407780f705710cb63ad832c8ffb3abc693825984b239423adc0e11a4e0d6e06380cf13210cb6559898301c2251a0e2c32d0eb620d42b58de713ba1ff41ad8849038a5474752832b10972ac45578387156921264f589e913c227bc4ef813d08ca278c755848706651ff62b58de718b2317439b87fd1fae51c40ca81031a4e1d2c5d247fd93523ab44f487f5ab9227aa3eecab91576180c55747b7825e1e064538d848eb70cb44f3875b0ad61e023cecb390cfe2c9a3c0c9e909be3abc34b92ad0abd1d6e1968c5918ba1cdc4f3856b0e9639448ae8733847e090c12287328e97190432580c381860882195c35d1d3a0cac389c34315fd16463678eb088db2bec3638a88865b2754389832d1b86279c0c9846d133209bc59b446d93d227842b0819318ae13244b289eb08da0554755893d0b22278c40894f519a6277a39fc26d15711c4ead689dc89931bdc28e8d48865b1324389857b06560cb455f4713955a2bc457e811315fd1c262b096228af70d7474e44c9899215ec0c98dc28af7157c58a8ab9166e044c59c455f84de259215ccd27057233ca26fc67d13dd13265988b13156e044c599442f8c963daa20cc2451d5d0f1600285630aca2f32089c11328ed0e56018974c865f088c16e85150ace45ec8338df1093a04241ca429983ba3772143c23f1ab5059611180599aba0c82029c299050e01640b28053151e33d454a82fd078a102c50083450e62054cb8484e529560cbc3ea440b869e0dc21e2c731151e088c1908273005e2e6c5498cc714025c1483a43958446)) (q (ReplayFast.packedGroup 6 0x1e82014c0f707fa10848d38ea503a60ee401492ed1d5900a601481d311a207ec7418e2d008e01843c287870f6a1f9c1be859f0b92068c75882af05623d4473a41078446000c1fe8417083a3a94679861d005203c40838eaf23ae349c03e80a70f221fa469b8ead038a0b8a083c003083a33cc20b8ea515723ab44a380fd8be207ecb368f4e815b01ec655800307fa059c75580f701fa33cc01280ad0f221e240838ead03e60ef4000410780f6041c63741c58d5217ac31d847103f63dd47828694820f000c03d8cab02ce03f40e286a9045e475c08341c59d5e22a47578cab1d5603dc11794731a4e043caf68429135903f665581671d56000c2108239234e3a941dc80fd07ca2b4207ec1fb1c5a092c07e8eae82cf000c1fe8417083a3a94679802901e202b43c887e91a6e3ab40e28e2d04963abc0b38c6e838b07ec60988fd1ca1059e35685eb10ee041e69382e30bd617548b081fb1e0a18c207ecfa5017b08fc728407b9956000c1fe8c5918ba381c01381e500f633cc678816701e23a94056837f0bb21e443d78af527be3ab42e58eb101fa02f4757863b24521aa42f58751020e394411f8e2d0e66069c6bc8f7f1f924eec7929550820f31648eb8d81195d02f612280bd1ca103f61bf807b1c0e53f411e866b017a3abc2f58b9f0d6e39d4b4e8297098a1c6474140bd84a23ccc693407b9c0e079401383fd083a10847558ea50b9a0ee4434837d04464eac3f5878d27662e82001c003038a01ec2ed8035017a3ab40838eab05721a9407e8255076a2a3475283cb04b206e40378987131e265430e84510d620b4c4c8425980f6000c1178ca11ca1095607e8cf3020e3aac05e8ead00f6000c7a689bd1d4a0edc5804107800601ec01a85db04aa27340dc81071d5d0956001807b038a16141178c7a834306e4083c1f9128d02f603d80031ce630e46f18e51044608e47528cf3017a3aac54683b5179a301205ec1a100f7000c0e28c5918ba381c05e8eab01fa33cc678802b020e3a941bf8de30bb250acba580371d5a145c1da83cb0b8e1a9457a81e7268e1ec43d98eaf0f261f6431d8f7b1906504c3068d2700f638b42f181a7247a170437f9504820f381c01582b9000617342018c61015a0ed43c887af0c6503f6001939b1a4e087c5d240bd9c0e000c0e28585017a33cc678802b01fa0ed41ee8ead0b8e31a207ece07038a000c05e8cf3005633c4ba58ea50c662e643d886ab0f263abc7bd8d27048a02fe728899f1b850296013932f16a9000e65581c5000602fc67980a51d56095412c8ead07ca07cc352837f245e145c7f683e907560a8c08380fd0c821872151c255076a03c42ed81a5038a1614111822f16a639443de8245050a3abc39983630c761a5434d8dc31be6066212cccab000602fc67980a504b2043c15183d528e618721eac0a51d560a8c7cd8eaf0d4632ac00180bf19e609546188ad925963a92151ccab000602fc67980a51d5609542ed81a5045e30c47288ea506fe48bc1228eaf0d5217ac9d88b7d1dd50966755825501e207144c7840308d23a944ca80430c5253e212acf4d1d4a100c1dc8b00814b32ac05f8cf3000602941da81a11d5a07cc12a849b1b4618744e942559956000c05f8cf301e202940d08ead03e60ed412a8987104a187212ac1c50b0a088c1178c811ca2106469341a18d5e368c63740a5995602fc67980f1004a000c2ed8f4d1d4a0684756969b0b8a20ec3c880a5139a2ae475740a5844608bc052807f1ca106860e285850d5e368c24f8e51048a3abc7ba843903f6231a083c5db034a095433a40fd95a6114456a40bf8006244472882390076470c5fd40039956316462e8e0703ca02fc0738457076a000c75580fd19e633c46078b531d4a1ec457a93d11d5a172c1ea83c91d621ca46c2969d05463a0c8b28505058a59fa07eccab017e115c00183b51c0e03f475683e5007a041c11191832755041e0f28027020e2d5207ec003038a337c1da8e0703ca009c62c8c5d18ca18fc07e8ea506fe041c9ef85cb1d621ca46c2969d054606ac35b8e8312c61c6430c8eeb29d5041e3d8878b020d03f60738cc680070ed40738e0703ca009c07e8cf319e2303c75283d11d5a171c57a883b0f621e4400140fd9c0e079401380fd1a4e4ecc3c3878d0f5a1f640d08ead0b8e2d549f68223196a4eaa0d0ce0703ca297c12c8ea50446068222bc0bf01ce32ac70381e510723aac41e8cf319e2043c22b8ead077a2bd45a987b088af33c467980e71c0e07940e2845716022b0c5a98ad108d22c0c3de8b0701b20a143308627155e2c2ca538b0888af173c07381e5004e0714231845708de0ee446d88dd158a02b45698b0f162a3a943c986510cc20364309862722da1ef4b588b1915622c5c6c282a9050a2c6c2ab9484907b20e47558cab1c0e07945148ac3107a083c109821f196120f641c8eab195628a40e28b0108d22c1c3548eaf19be2e9c5684839817e32ac7038027107233cc678883d1d5a242457a483d817e20e46788cf31956381c0f280270b9e24240d08ea5250245b40058a8e9073039c6558e0703ca28ac07e8ea51a4e011441c8ead2d3633141118c3c907309641198ba4817f32ac70381e5038a161405f8cf319e203c44c3898f130a20e41da8c0f1d4a20f47558b5308d21ec44ca8af50c523ab241ec3b507a2) (q (ReplayFast.packedGroup 6 0x1540fb8e072756171a02ac045004e3aac75686a50002000c0028cab077a2f141f2838513822f7401283d50da201545e88451179210841c6861d181228948df866b17c901567558ead0d4a000c00280d916c6345c6e14045804a00a40fd8f330002000c0028e51249a09042f28e9c805300940008e2d048e3a74a228dc2804f0094013904f1d5e000412784c4804f00947168027041e1e3405e40279c5a10e4012c0011956000c0028d2701da009c75680251d561a941de8bdd13822f1408783e5084232345e483a92965009669389bf195e009c7568cab1a4e074c62c8ba51f42458410f81c5086a33cc111822f004a381c109824d15ea3a743d882c70d7a1e4c3c59191083602a4b3e800709064a04b4d40279a4e1e8471681fb03fe3a0c7038ba5049a3a7414a82971ce900066558029000207cc0f78ead0d523abc127881e800300040148bed004e349c1bb8c451d5e5aec35881031152015c49f4027800200a465589bf01da011434e8003000a1aac3548eab1d5a0ef4013878b0f7a0a141218223279e3942000c0011d5e073c02a400180aa074c014869d17da32ac00180050d561aa491e8eab1d5a0bec95e80f7077a084c1bd878d0b92187414287bb0f12000202ac0291956349c4df8d2701da015475681d30d3a000c00286ab1d560ef45fd8e51043e33ccb3e878b0f7a524c14240558d5226fa014cbed1956015475681f3005201846228eaf0d42286a014ccab00aa3ab40f98bed00c203cc75786a100523aac1de82451ca251cc3c6821f0446381c9a38cf280532fb403080f31d5e32ac02a8ead03e6000c35980e701e233cc01491f7094e487c28b88b48d6703cc75786a103e6000c00282451ca211b6a39878d0446171c70340f3a47a0bec359837280c3349c4df8d2717da18ec2fb824d04861a4c0308e9c80ab2fb402a8eaf01e6073e79988a881e73abc1288d2680ab317462c805503fe0dcc6bc8351129e1ccc72840619ca20d444a740558b9e01540e7402781e601846798027234e381a21cc46d0c7610e4908437786f651541bb478f8e065792359c63b0bee1a4c1a8923c873b0e74359478d845e51ca166c63b1f2d0b2e16582cc8f0f27244e741cfa83e005c2f88f9d0b9e18c428f81a70c764a4c9f49057039d129e20e84a68f0b179c749477389da13fc817469f8d3e238a3b7c4af0e7a1af43bb46d197c6001459a44418c7617ac7ba869508821b4235ec5810ee203a208fc11f051902fe45380be8d673a9c65383bb1d3d18fe89286bd1dd51836306863e837700d40dd45c78b8e009c3dc469f800a2482323c38107062a2a31fccbb01de33ba319c01125c9183607a80eb1a45182e2218773075e4a922f3c5d72d85148e33385228bcb17246e145e383f6178a2e4c0fb0b91178e2ea85cd80aa50722e5c6b3295d1726028817d2a29015e0be95b080ab17c4a0a805700a9167e37d82d2843b088c10e44c59d3a066c6e144b78a1e24c2074c54f01221a62054c07d01d259f405483b507fa129a238c995000a2702236c24b1d5d115e01a94ca8853088c05c4419800a27a202ac0551f290f762ea8f6287ab45bcb8f439d873a3a841de8ca4873b0edc1dc8ca886fb3c545bb8a5885c7179c2e3860b268a4f42169c4ab0edd00b63ce802c83731b547d540c38126030a056c1b901590ae62b685d2856311b457e42a38b5e559212cc5810416462c9dd8f648437088c10d42558baa3d820fcce1f0e41079e2c18806831718dc0c541c5a4e21f920dcc0f701e233ba0d1d2b70c8e192cbab4047808e329c0778c7083430bfc8ff41679eb213b468c41078a062b2a080c71f0df60c0a07ec4f50a8a1dd205fcbc917b22f148d58bdc815b31ac07a8cb2815705f40ce40a798aa313c25b8c1e80ff099c4ca407b876a0e72023c0f701da348a016c99504d62be2015c34f06e500a62f28cab07fa10742108eab1d4a5a6c34f85c527ca34da001c003008e00a401585db006a08bc8eb80be8057324c728400399c6381c0538ead03ce00b4755800307fa00aa023c0291d5e011c1118ce3006a176c0d040479d5e22a40168eaf008e03f43588eab0d4608bc56c4047805a3aac00183fd1c0e011c75681e7005700ac679842126e23a92023c0471a4e01ec17140479d5e251c0838028805b00a4001841d005a00d42ed807f044618740dc81f91c5a02ac023407f805a00a401a8003083a33cc20b8ea507fa02ac75780ad1d5a17140b38e5100fe316c1da8b951c5a0924693810123f1059e014802d01563abc2ed8035045e35a405fc1b91a4e07e417140ab805a176c0148035048a394411781a0805b000c20e8cf3082e3a94016802907fa381c67885cd01561e443d787e9135618ca055c0bf1d5e000c20e8cf119e6105c752802d00520ff47bd80ab1a4e01fc6b48e50817f000c20e8cf11c0e33cc20b8ea5005a00a41fe81671d5a02fc57a4167800610746788cf3082e3a94016802907fa0f7431980bf8f621e4c7bd80ab1a4e01fc05f410784025aea026c035009a07e403840fdad1200a2056c3dd16ad00ae07a802b21962bd2053cbed00f7505c014c00307fa32ac03d80ad0446041c75580f7005233cc30e864101fa3ab40f983bd014e3e1469340a7804a01f4b3e878f014d03f6655800300f602b411181071d5600a430e80fd1c5a092c023ceaf23ae) (ReplayFast.packedGroup 6 0x419c148851d2e3616143c6890b260e5ed43d7805313da27a44f189df182e3f323c6c58500a61e343d9850b009e064483382910a3a5c6c05e89ec8f6b46d44ef40bd817a277a3c6c9650a16064490c878c8f67142c0c8804f1e5214ec80d855120ce0a4428e971b05ba2c6457186cf0fbd1e4e93190e50e41142e3c8850a8d67001452745c7800a294a285c9dd009e0c740ff92970a1514be17389da8a1714742b590f92b5912e609184cb114d10de804905d13b507fe4b2826b13b902f62b080bc83e710dc63641cf89660014453413d889e0e1c259951d1b15013e3c8804f13d5035e1d28fac817b0e1c28586cf260a12e2027c0bd01ae0b74027827320ce0a442b592a712ca3c0c36689e113be1fcc4f4404f817a035c027972912c9013e02780bd01ae0b744b289ef12161e4c4f6404f81ae02f44b282dd12160644833829113da013c2e340bd81ae0b7409e81f3017a15acb5781cf21ee277417a86b2839f27bc4ee86ef05ea27840e783391ffa14bcaba86cd13c9073e55790c9156902f609e8585017a073a09ec0d705ba07cc18e818f20ce5acc88f813d14f62cb45868783167104f698381ff027a2bc20ffc16903fd07ce4c582f503e51e4e1b18a890d8e14340278fb510b2218c80488130972552442545c78d8e27842e38b0d204a44ecac045c78d8e1cb40128fb505ca216480491d3064a5e3a09ecaef15e604f457c40d78b0a014c4f587930b8e419c139819105ba1ecc3d6856722f61ed44ea87b9090a035a3dcc9ef2ae2278a3dac49708fe27a44f7883713c51ece83387b184e627b22e3c79113d61e4c2e3878b8e861e2a2e3c79113de1e4c14887af0ab61ec44f6872d0d8e171a3d8c79313da1b1c99b819113a91ebe3c887ad85ba27823d0c09d0f2a1fdc0ae955d2ad11e4e3c987a114b11eae25d87f72ad11e863c98a5d13ba054c16e8a4f0dde390a3c9c0f3000a45f44f744e7895615ac2be84e71f16002c32a94d28f1300144f0473582a216ce09291f1110d0b7616e83891be2064c28e85b313d61c060028a588b670b746f8851d0712063c0c9849322f616cc00281412b0e27da2d9c2dd0712063c0c9849322f627544ee958d13c90c1637591f125410b762b48eff05ba1474bf085951a32166422680dd0f124e140c8827306d616cc380897512e2259c4bf830513011c0628e844d01ba16cc3c889d513de278c4ef89e913da19ec39680c924423ad43d588590dda149cb10872285bb15a43c482dd08f234642cd917b09de141c0c8827305221cd438089eb140a5dbc550473586d64d9a380c2dd0f1215a423c859b22f60a4413981670cf2161402989ed13de0f0e396806123bd0b763c485691dfe0f0c16e8a8314d225f43c89361140a054438082730e6e0acc4a692d11e4238e2380d361140a05445508565024e539c71c95f1148e1bf4148813f2ad65df494542dd87861e2416e879126c2259c380915d28da18e44b6470187860b743c4879126c2259c4bf812729ce19944b642dd878603743c485691dfe1e4c8bd90670a2a12441b7827306d61e44093939129ce1ddc3bc87010dfa1cd4ab591f323ea2e7c16e82132842163ca2b827b14351e4e1e1878905221e4c093812f29ce1e843a186c70dca58323d0c78b0f3b0aec372926d0b4a04a46bb479387861e462c280528f170c646ae880887871e244b289e3078627bc3c5878d84de27a23c5c9e312ca4d844ea80c91dfe277c22d92d109220dac07083411a510f0e77f89df13d61e2c13992d10e620f0c4f4478b9dfe277c22d89eb13da1cb41e189e925a212440c8836b1d6e0d144ea4789863a1dbe335831a8abf157c4f44749800a09ac4b246b384da578207bc49122f600144f689ef01ee27aa079c00513d5013e2ae80f2809741947d380730096013c79546a182aa28b232cc60315c1179622985650e5e054c6ce45cd9236001446d45c996c2001455a45c7981a1d222d2c2eb14911316b098ede894f27dc02f8a5889470bac555446d8b4a4dba220cbf917a910e61a28a06880b3fac02a43d5a9621f1a1bbc20b038e1cd2142cbfd2c4509c633f8fcc849f0fbc89e8404849b180c1448e6883ff00144f489ef13aa277c4f286ef05ea4c1c470865913c507ce00290ad133507be00289ec839f014c4ee41c590b23ed20cdcddb02c103de00287e313c903d600289d481e7158453840bd800a27b44f7956713a902a607780f518cd01867ef805480af050454440558aba5532022c00512c900a659e86811645009e5af868116c900962ae86c70a1a433a001c0011956009400180e701e203b407b827119e6349c755823327e626ba001c025000232ac0018005004e00a47168c451d5e011475681f30d422e12022c027004a00a4b5d8e2c8053009c01280011956000c00281dd170a268c0148ead0d4a128c75540298002000c00280251956077447b8b83170a23e401385cf00523aac125846908ba3abc5bf8b810c7617ac4a483f10b82110482b823f1af2107c3b78e508053000c00284a31345009e01280011956000c0028d27195e009c75681f3170a1a8475794631749009e01285cf195e316462e85cc804b00046558025004e039c07880f719e63aac6e193f3033624fc7574027804a074c6558003000a009c75580451d5a1a942368029004e3aac0228ead0d4a074c6558003000a)))) (q (q (ReplayFast.packedGroup 6 0x49ca7397290dca0a44097879d026a5ca4148819326ad04f6027813505ba15f409e856b0e6e0c6413984090b32253427493d32e8904f6027813526c202f416e857d027a12ac8bd90670a2a159c1b581270eee1de427f86fd2ad647640a384352d2a153a0a3d1d909561284322854f02364df44898f770ba21b8a09ec1350a5600b209ac0bd005a013c16e831d026a51c409e9297090e1acc37b8127049904f609a831d005a013c05e82dd1fae147409386f7205e51c491a93cd0ad600142be81951f0e5ebc0bb8ba9025e1acc09e847f086a4dac2e3854f039e12bc6119351070e245a09ec6b3000a051c8118005097211349e6832502ba1e543cd87cf0ffe1fec09e924f20f504f65db83c1262504d618e802d009e02f400282dd027a04d48bd9067090e063c14d8a59000a28e43e189f68537049c38186b3049b001452b89f714a2054427141358ad65abc60487011a7604d209ec0bd005a09340ca9067181220cc09e424d805a0c6c18e856b009e049c05e800505ba15f47c384c5060e0c7c28a890f0536119c4d48f7d2cfe1acc2518ce9013a11c44e1824d1375128e0028a3888cf14542be856b024e0a6c7c38307000a131440884e72cfe1acc23380052046336a233c005148a26d45db87a107825a4218fc02d009e049c7c38307000a131418e80bd181204bc0e7831f135235d423388510e01119e5228bb50c062eea18fc02d017a30240e7812f05ba1d9402781271f0e0c1c00284c5063a15ac40892a7063e3e3468083c110a2270c0658bd287832edc06589b4863f073c0938f87060e0014262856b0afa422c2d093832172359c0a781610f32203c86e9266828f001452b413d800a27da05ec467009e049c18f94e704e21024ad580dd05ba051c05e8467009e00b418f95ab05ba0a4409783c1093a242c53b8a8314d204a409e43c1805a04bc18f8291017a119c027827108124d84ad583c1094625f4bb28a82894704a42514467863e013c28e86f7279a119c67244a381c21b944d08b6f09ee34121e0c31f005a0a4416e8765009e4d844fd897302523ec205ec04f005a049c18f94e704e21024ad580dd05ba1c1c05e83c1028f419c28a85672e52051a1e0c707024e539c9b095ab052204bc37283c1093a064c485951d2b1613bc3ba8679094605443ce86c70252357c6c884031b19128e5b889fd2a7a27e21e0c50d0e0e04bc1e0976f0f390f0607087070dca04bc5b888610252341205ec02d009e0c7c138840926c20b741e09729017a0a421e0c707009e00b4093831f29ce09c420493612b56037416e80bd0522419c28a8567028f5d8c5df814706de0dac18b85a30b4e174ca86821303961974a2b40bd8a1a02f44fd431f805a001413889031449093e40592fc83ff088c18f40c98ac2093a016c04f05ba00b40ff8193019215ac18c802f129a4ab4aaf40c9805a07fcb948193009e049c16e80c90a3a1bdc49b93cd246a46541b484872b36485439386e91fa637fa064d7290522242c06489e113d627a493687f313bd0326093890b2e52064cad5958b09de1dd433c80c913c107fe016831d03fe51c4243804f252e2d0c16e86f7024e27a44ea89e113c6055427141ff93ba013c5a1802d063a15acb5789a905ba1324183852f078213c40ff84a30f861b42278c56b2d5e26a4183852f0782049c2be818f260e445c4a684e909e24054322854f02ae0a3467344c9902e1cfc4f484a393c227ac2b596af094614544878f7d0d7e55da251c9df0f0627921e0ca4515c226cc57441ff9576128c3ee8e8e805b013c09382dd04e207fc016936129ce10241e0898f1332265c4c189890ac24f340aa833d05121cbc1b48313242a1f3c35f874c8783013c13881ff005a102409394e726c20b741e084c909bb2cec55d84a99fea2ba21e0c04f04e207fc0168409024e539c9b083c10a3a1bdc9e6923508cf0dac1b491950d5a1c9a1e0cb3b15762ba49e3872f018e426a016c31d04e21d0c4048661005907fe138804f024e07fc9b094e708120f044cc89830cca2622204c743063220221e0c04f024e07fca73936107821024a9489d4881309bc52243c185ba013c0ff9361024e539c20495ab01c2119c1e0835b0c710f06ad593610e0e2af455985610d921cbc1f7845501960f0455791c922562002233c12729ce276a204cb191562199457143c1892e5d8c3728d3284e3059430d40d7870e156c06b405d80ba0f02089c15509b903264f589ed13ca278cbd389de809f161402989ef0b0a014c02740bd82a244cc53c404f8192142c089906705221eb405e804f02263f5c4f6411384e20b743d789d502262782064c7910192142c485896481931e443d680c904e2044c4ea40c9881215e4138804f0a160b744f087af232a419c7948fd708ce11341488551157a2cdc59284a907de032433d90c7100a1cc40aa85308f5f1ec4285478da2f60a42204c50b009e48641b78b1084e3013c285851d03225c6c83382910f1a1ebc204890b260e5ed45528a6d150e09c454f44098f661ebc3c6850b0322013c83382912e3a113420487b9130229b404e86cf21e91ee6027851d0a161e3442744098f661ebc3c6850b009e0644833829109523ca42a8971d089a1474b8d847f150e2a944c0857707de027420487f70e5e5c623d9c78d13dd1ebe3c682dd14f51e362858191009e) (q (ReplayFast.packedGroup 6 0x40dcb1741878286058406c82f3026a00144538a53025e14240028a3905124b3c52d92371a0e35bc146964d0032356c34c82531ac9058609a8005114a22840a182f302c20b640c38a5685b314644bb4187826a0014179814302c22ea452d872f1472294422e947b1e1220a20b0c2f3026a04bc00288a714720a246b7828f051a59342da80191ab6088411f8d64826b050c09a813786a64f340c691e72d5a049c8bc8d2b2406539c9af818720a20c2415d86fd01a239349be9391295e1c5c2604135828606348ce814306a65ab49e682f3031a479c1468137071e156406e8161061e0b641f1843102860d4c9e696ad0ab2054c259851706a64f340c691e72d5a04d44628aa125e60bac378839300da4c0498185ff0d7e459c9b6937c826b04d4268935287c7291452488af148d0e3e0c6814306a60bcc9e691e72d5a0a3409b830f1f4e0e3428b848f025600cc1f1838f0a020612187c2f302860d4c9e696ad0ab20c3c21d84b3953649bc54e443b82860d4c9e696ad0ab210ec2c38829105a1f3c41184b315420bacaf744b38512050c1a993cd24de1e74b6e443b94d249bc5354431950a49bc541430f948a29245238a3b2b9e42d209bc559052204bc09b86e5025212cc4078d6d10be40948d242f39a06050a16cca77127229e20b0c16108d219ea0b0ca7508ba29ba0a1c0050286297416c83430e62054c2ac800520165c4452c84b902c10b66002814314ba14a452d42d78e6215643f64143861e063401c82d7005e15640a18aa514961cbc0a9833b24de579c9a08aa314421afc16c4143805e10c201cc48905e614040a1803885e7036480a82f2886310ec340855906861cc43e897310f422924435887112be3fac81b8291204a404435f84308877443c51f42d785be0c3c0c6802f0ab2451c3e3843b154a23245518a8705ae144485a8f070ac110ee3e39147005e10ec3e3818d069e14cc01785590e620d0c9de886b10e23c4c7f59037202204dc25e851725564e4416b44bd94d242d453541378ab216141488137096612f221dca8514822a0a218d0410f710c3e002830f14ae29742ac84310f6228e48b4886b10e23fac81b84350b0e14445268a590876296cb1f8b47149d10ee0028fb50e121afc7354431861e10c40a4800514ae29742ac87b31ff21bec4389037086a161c2848a4d14a658fca638a4f02762942218c149000a0c3c52e858314b61cb44af8a530862167c3d94431861e001452b8a5d0cfa156418e8ff91d5e21c434b843b206e411cb17430f88620c3c3dd431588de180c980430f8f7a10c418a87dd14960a241878f6f051e39d418c8263146d0c3e06c828906761564aa387d90f72161c41487cf048a0c3a3eeca4b05120cec34b8a870cfe1f6673e8ebb1d5e40d4b3f8369063232b43a9431588621ef40a983431c6a3fe4398910f144621ac18c9097062910c60c6901b029e451c34b87bd17360d3c2188a9f15022a6c1a186810dde309c74d8319146110c670b80c5031a2e6c80d9147069e4c7c2ac8a87154619fc22e85110b1220a441587ff1e264c4c21890dd14f60e94148838f14d91ef63ec87bd0f771eec52247bd8fb215643de8aa51496054c144872f24de0cec9a096dd2bce2a8c35f87d5144240dc18085870e4218ac3dc47bd8fb2443c1a187bc8fb30d3c8a387c70d2e15643ec8a9f1536290454e47d9a63e2a945438aa308ba24e23e3c34f031a0bf41bc47bd8ab229245228a4b1ff23564435887105223fac81b94770f2e161c51e86bf208228ea3ddd10f153d1ee6536910f14751ece2ac800514b2297452b8511222210d62c384348f6315640028a571472294c52e850922d20d24379867d10e24c6481b846f08691ebea14861c8f5b15649788aa08f4328fc4448a3c848f0004a0c8e2d048e3a723cec33b148d156e2ac8aa314660d0c2ad444194964bc452342e38d3a11020ecc1d905c512fe0e9837c83f3185c0fc44b3896612fa1cdd50707351e6e32393788a5f001429740d7889e035a262d66309891e661119128865f00b419747958a7a24ba3c5c02d06f5172614885c883731bd40dc4783884228aa39cc739117d1d960169664874f15dc1d3474d8df243c239fc35118fd1c060168e9c8da31474817428b8b760a2a359c5672ad519ee2288a808c7311a43358a7a860b033c182461ba8a2275221ad3a1086910e621c89ed23422a82303c8e5000a248a027c1a7009d174e55f800516c917460e585ee8b8f088c4128cd915c916862fb86b082b351cc0ac8f4e8af353448088b1b016a2c322b0d4d1202229ec05a8a6c8ab75c446f4455199ea2812298cbe9000a2cfa295d1111c31142e3778343184e149c80544f78832295a16bc18d05ad13c68888586886b293c21a8a4c89cf2d348868ada89c706646e244c998422782251c0cf14fd11c67f293e288cf12ac28c8f40886b38642c4896f08ba41cc528415d82aa0572204c02d13cd0f0600289e6863f0bbc809431ba082277a16ec00513c90a6e00289da849b05a4b9741f19b7e38540f88dd082bb0d04b6f41358ac224f205ec0d914fa14040c4404f9b7223ea016c04f026a00b428e80bd04e63f0205ec02d0a3a013c05e82dd1b5100b609a878b0059051e7fa8bbc80c7181c031402d805a2a840278135024e539c0169361140a04f67fa8a46805b013c0168135027a) (ReplayFast.packedGroup 6 0xb644cb44b383a60c22233cab716622b9c3328b2e80ff09a403f44518a9614ec11c8424887327ac4f489ef0992137c362429980da043408a84832865079621c81e505310ebe1d583af094111064b289eb13da27544f79549069a21c441f91528877072ca0e950b0b461be4b2b871e887332240ea8c8e886b09bc50d443393ae0d6e13489e880bb27544f089df13c60d6c02e43ff84ce09a44e743e399aa276a1c9caed24de2cf218ac9d713aa27b41c9831513b50e4e5768365868e207a18ac13f10ae41b216cc51122a50af65c480991591070634081c085572a944bf8a6b0b662a120dbd5af0879051e06d91dc828746bc418413d843e109203cc0790132281c03c801f02864f5409e88271541050e8868aa4827b20a40719227149101e699e80790132007c502407980f2007c99e813c80f3442c00f93d50285007e03c836504f21bdc0938147248e01e400f81b714f2114454241b78ab209e409394e700f24f3419295c724f6292407188290f4a416437b801f013216241c784d51c760af4a01414780f209e49e68325024e539c00f85592b8e2a7453c81b724f501e613c801f05561cbc0508127279a0c94a7380991a4a01e44fa888f20f6252c0a387d4855702849e683250a320aac35f90ed05ca0da440f42ab8f2e409ca60885884f30aac886827915490aae1b2827984f2007c155910d1fea292a155d10d0e5e054c05085190ab215d415591b71f8e1afc3cb895d204e218c268850f206e20845f583ff0b190aae8868a9f249629ea13cc01f013201e43b580a10a3202648db8fc70d7e1e5c4318147a06e27ec16c89f880f3026415589fa803f01e400f870701320c545038439104e2a9441480e3254203140679609150901e618a8147003e1444a80882901c6489c417884310563f0c13c80a10ab22a745248351024e479403c867902463e9c535860308de1a9a18ac147003e1444701950084f3007c0a3910d267a2a920a3c01f01324cf4503401f8132028418a83e3003e09e4550815301421a4409394e7028e143ca80882901c60e4a13cc09901420c541f18a05003f1bdc7798127248e539c67286870dee414c2c0856d04f2005400f8139029a3e9c1d982d284f3339428c82a726fe09e21f1c31507c62a8421880a10d220d042ac8a9b1c02161c5344431813228121f1c0a1279a0c9409394e70ab2054c1f18431153a2924ae390872f3a038c09188291f4e161c53544318d2216ac09190450d7e388c53043e381424f34192812729ce02642ac830f06ca1cbc34889f913ea161c3eb907a862b0c541f18aa3062a0f8c203c099221a28121f1c407221a026450380a1013215641f186910f7227d428793ac87c7028428c80990ab246dc7e386bf0f2e218c81b884713f10c561f18aa307c6443404c80a10ab22dec348831487c70f8c203caa501421a44536850f0b16254c81343e3a21a02642948a06877f28cc42e8a36874f2824bb689f48727421c523438f94d612dc53c43658132281a18acb7909e22d9a187c09914050c36beb8ba885e716c42db869311dd0b662318f82831306245d78eba85af00d4acc41178df2456a04cc2d7022e0b6418384c5013216141b242d78132045c002896f05b20b5c2c2819f000a28e40a98d4305125e6c5298a4f0a322ea42b6831d13a236da16cc2d70b0a026408b96d685af045c0028a5d05ae131c52c42d78132045c16c8005114225bc52e81531a865e6c5298a4f0a320b5c52d876f10310b5e08b80050b0a02646a18a5312de054cbcd8a4f0ada067c16b8691064a29348f387c885b3001408b8a5d14ae026408b80050a5625ba129c4ef0dfa3e420c3c9b9257905869098627295a177c0de830d000e0744a2641578d7e3eaa08bc157022e0d4c9e696ad2706058499e85a5234a56220b0cff3148d055e9ea8116826b05241a785830a320bf437d97c108ce0b8208bc0990ab2054c08b813502ae3434bcd8d2f030e055c08b8559221e11020abc135022e054c2ac81572f36058453d81879546209c4158fc31bd219ac51b416182ae0d3c09a81170ab24bc4398870f0ab5055e08b80990ab22604978897c826b045c09a8aa502874cf455141358a521eb208bc0a10132161428c81170ade132c9c686db23e601049be84fb060201c400082731865045e050851902a6045cbcd81351a5e15b40a186910f72143c81391270b15050e2198aa4826b054c08b979b014214642c1834f02920bf437d96ef05c2050c09a97c108cd050e0a9979b0a32156470c852b10562a9453d8feb0ada5cfc8124135953a29d42b6869126fe37845334117813225fc29489808143350c1484099826a00141798a3902c229644288a530de2144445288a1098a050c2ac926f14b615bc04c80d916b6295c21a8315105a2934411851721aa551c92a92830d7e0efa04cc135000a0bcc51c816114b22144529926f14b615bc14484ab060e13140a181270b06294404c84f71cda0a3400c815721b5026609a800505e628e40b08a5910a2294c9378a5b0ade0a240a986f10a22228c44f8307098a156421a831508ba20a44158a4d26024c0c3fc85170b86180435f86c3298a4dfc9be8e6b070a312408b83ef2d82101c04c80a1074d05860a182f3026a001445088a5147205840c38ba905b2296c52b8559000a054c397833b2bce41ec50787d522b2))) (q (ReplayFast.packedGroup 6 0x52444f543a7941a443c5104247848e0e9a178c02d0afa06fc7418e2d18b20bc4a85851d12f90e9e0f88a1900f207c44eb436f80f22b2c9378ac083e300940f84365804a0dea184cb2f1676074e55d940b1679013ea93804e820f39dc03c8106826f1bc43e540818dde1b1caea91a280ff397c11f8e3280bb195477590572c8900a62aa900a804b017401281d30602020417d9729005200bc03f8079061204dc029430980f20a0654b8a011486199454a407f805e5ca403f415f88ce1374184926f0ed900a602e802501025ca417d802906de0634140815f2ed6014c40183a6805337e4014415f82be017401280812e520bec18083652d5a279c1ffc9eb26c61444b9484c913c227bc2aa887486cb0094040805d2e520bec180836515ce0ffc5974365804a057c17d830106b727ac4f489e113b6275428893a121a64d32140c1d305010cc647288e911aa49bc4754309a67a2baa0afc66b005300940e9805d01025ca4140402580ba00a42c297290326009449b8fd70a3a485c8ca890b090e36a40af805313ad057e90b8fd705221e444f489e113da277c60389e2804b009450e802500ba00a4b9481931216057c017816b2a3a28443aa8a1b0c6a37220afc9d70f22242cb94829103264d849ea83891426284450f89f1141a573409f86f11436057cad58a14804b0174014802506124f543c8402593d60c249ea972905220b9428689ef066200bc01289ec866327bc60189e8805300a41b2805306b500a61b2835b0052026405084410662101a220c31909bd0cc61ad836508820cc4218444180ba00a41ad8365014200bc18c82e50882130454f44418c0a14442b79501105a208c38686bf214e048c8218cc30a2e3d6c31a8c9a874f27d48868a4a86cb0d6c1b280a114320d6c1b280a100520174017826915250d96014915d175213521adc9d700ba00a4017835a854b01e454b402980520a9419fc07900a50a960148079054a2e2c19f8b9d09a90cfe28182af0a550cf619d834116b10a969ea82a5061100a6014833d05fa2e74172807f13de276c19f905d051221b482c8520867b00a417e82e5067a11044f6433d80520bf408382a5824e48d460e93cd06d206260008e2d03aa077c63a8e06805301741728309054a06341a7914702924f5419e8b3d165e00a459187310686503c58b866303110cf64f38511067a2b2c59f8b250dde0d0c862877f0c0a2c643318b36867b155c28880dd0292583c99d88630dda1bbc81b9535164e15e489b42a5854a2cec5978abb0aae135494e8b3c854b279c99e89ec80bb0e9c2c284d100ba5d7415282b300a50a961d3836500bb0e9c268879100ba0a949ea8a0c854b0e9c01682af054a0204bae851509e20accb8d8b7d051e0a24737833f067a2822278c3a7054a0d96040917b2eba0c0426885850a66014a152c3a700ba0d9401682e5054a28821b2c3a726c200b402e82e506ca27c2268c4f105f6276c1d384f101021454bae82fb05ca156c159971b09a1156e1d384f101025d7417d8301005a4e04144833b1cdd14ce2b384ab0afa4d8409387770ef2094c8ec96950a9e10443ca44f180ba275a1d3c05d074e14ac29983190ab60bec27889da8ab714ac278952d158114ce03c807e8a57286417d8a42874f0e9c330805d00fe01e42998301152a2a5c36482890a562a5a299c07f00f22862295c33b0e350ffe3e18ab6874f01741d383ff063213c4029976b1b8513c604c8e44880f288488689f087ff2594a9689d705ca0c0404089eb13ce27a44ed85110de211d468889d52d5a27bc19f8cb90e62219c51386bf0aaa277c8208d2e874f0174140c07f00f2286454b830105f615940a98a951d12290a03fd52d13da275c4f389db24de44d202ec05d06320b941ff807f05fa13c426f8291025e101c7eb836d0322134417e828102520e9c1a28d7a89a327bc26889db2d562752203c05d063201fc26f84f107fe101c294c0a100a5137e25585190ade1b6c9c684cb16fa23cc26f44f18cc20172203c05d00fe13bc17e83ff080e27ba277c3190e860a44bec84ab0a3215bc36d938d09962df426fc75f26fa04e40208eeb0a7e19ac9408119022d101e4f3896513b627a42a98c3480ff137c03f83ff1546101c02944df80fe0ffc02e82e50cc20a0402984c18dde156442e93c9061d0a064c08281153d12ce04c805280ff0174330807e87ff01748ae976b09662ea47eb866100fe02841ff4247805a370a02ec24700ba1e4412384c10a3a0bf401681d326c24f3437b81272f020db43ba91952156302c0e986990012473470244c180ba12cc3c8824689674f54259400d80360034a7e8663017511064f789d509be276a21dc9ef13aa464c4ed405d80ba091c220851d05fa00b42be81d3087613bc1b684c1194513be28e921700fe46c490c89ed0e5e27bc4ed89e10f6a278a02ec24708824d849e6836d1ffe485c148855f2b56486402e44df8de6272a26ad3d50611017602e896489a30d1419f8aaa8883091c01684b327aa11041a78bca88830b9422044c186760d0c57642d99fea2802123c24709820b649ea80528983091c4f382d980f20bf417293d504ce266c1a182d8848f1304123836909a2074c02981272a96099cb4289b689a3099c4c94247a992074c12344c180f212da25ec999130619944cb44b784ce259216cc9991336) (q (ReplayFast.packedGroup 6 0x65e01581970b0a06e48ae805312c906e60b68197036f064401580cd063200940dc82b30eca0c9436d967f025e00fa0cbc2a5036d03360b6802b032e45741558191019a094c50289eb1546054439897390cc22a6a129c97d019b00ac0b6819722ba0aac0c88661019a10b49708252819b00ac0cb82ab02da06442b5915d12ce26040aa86ef019a25d4408897105b2180c330897a85b300ac155819722ba26040b6819112ce070c26b951a856f014c4f342ab832e07ce0db802b004a0d3cb70419782da07cc0cb82ab032227d2155c197036e0a3e4ed8099148506ce54c809913dd065e1478197005605b40c881b2832f05b40cb82ab152a02644f542ab82da065c0f982ab051e00ac15b866105a90ade0b68197056e2a6488789e685ab2a4c04c89e8856f1444b0280991052540c4f742ab92ce0a964bc809912c90a3e0f9802b2d5a19844b3825384de280a123c16d00565ab40cb41f383e600ac3308a4504de25b20f9c7c3005619843e241b986c20dca0dbc19702d906ce01283612dc106c637785112602149488c416d9bf200aa0a5c34908e5050e52182d9152d046e0f980ed01e232fa015c11b004a091c0a1878b032206c4015814b2f864f544bf82b71549052e08d80250f1606440158a07023600b40128373064a06c401581512b8e05b43d190971f86046c016802502860dcc19281b100562924870910705220de45524143804a046c0d983750056281c0d88151004a091c08d81b306ea00b40158aa127820a442b3837322f64f540a581428367046c0158025036600b41bd8191140d06ce52487c3154106c601589ec8297423c24282aa823700ac15289ec809b01e44f6402b804a091c026811b06ea00ac2b38515095615f40a581f92fa606e45b581b1027247642e096951ea906c6012814b009a00ac28a811b0df61c9c123973503725f4c0fc97c322f60c4452f83cd005a53f45cf414b809a00ac8bd8247005a00941b9811b27aa0dd42b38515095615f40a1906b211e197424282531efa4764a76925b2d2a4d2a0a1c515099a159c9c8917b095615f40a181b30362052c8ec96591fc620c42be8eff1a320b6a0a5c51509561acc7c585af0b6a1bfc35a94d90296535c0db857d1dfe346416a8f3a8287050c147841706210dd6016819106e90dde217822085b747d4a9582d504210a3e2b3851502860b6c8fa8377042500ae08d804d005a161401293d500560dcc192812f051e4b7c28e8b6b0dd21adc01f428f80a6130208dc04d005a00941bd83730322046c147836106f3091c012802d06f65f4c2b381f9032215f409386f7242a48d4aac8379062204e429643798c760f8a147c0250236013428e828f005a04bc1b98325007d0a3e147967f0d721c8a129c6b30622169c35793ca82370134012802d06f606441b98361009a091c012812706f214542b3917b0236094c35983110eea169c2d785b507c65d8c83586ad27950f8e8bd85150d2a346423f83cd9e9a050a08dc5670a2a12ac093802d048e00941bd81910afa47648f993252d2a153c08d865d2b565d8c8358f7d29da0fea08dd17b095615f408d926529da0744a6b820b176208442e583cc8237159c255857d1f1651749c3811b0826153a1bcc04d005a1b942c88290836f535435941438ace14540168143001206da16dc4ab005a15f47d3904123b253b492d969504423e0212bc6172c5100fe01f881e845738fc39341438ace00b42be8143087902062868080809b013411582571b420cfa12bc257009a01e411582db00f20d4c0294257804a065c1bd8237032e36fc6d2829704ad0b6e9e680528457013419f93d5009a0cfc0268247004a049c03c822b0c3e0b6c0cb835326be1de49c186fd142e1b8c0d281391a3d0b6e1bc8353050108ae0268079148625e454a946b15261b241758291028a0b6c53986030d222992026c55f048e009411584f10c4e484c0268149069e46dc09a96ef1e7e4e2c005921a809b279c01282470abe13c490986bf009a27bcafc843710b10bc699e8b3c846b0f8c4f5422b93ce0094123855f0456484c35f804d032e0de41928ff713dd08ae4f3804d06121104a4884d4809b01341a993cd0a050136093855f27aa091c01282f10c4e1bdc0fc8197295a491cb25822b046a03844b28643009a27540638d0b047e3422178c2f108ce1354a4884a8874f2b9c55b919316650bc625e8988848f14ac12393d5067d091e21a82f1048e14cc0c889d7074e00b4ad580e112d22d04693443585e210d44b4453385e214ac29982f1020d14ce04c8a188a570bc44eb44578e42322c22b8db88a430dac9e6450393da13c64f384dfa67a27aa26acab7157a4cf455d42f185e2099c26a44ddaef20cf448044d5805a25e403c89648993009474144b7a5ce4a7a178c2670992161425b805305e2091c264819106a24b8c4b342f18992009413382f112d9134601a8db8822f147c08b41c5a8a20712264c4b70992026413389788993065c12344c192ca27b44f789d50d4227aa203d47b08ea27a215bca9d056e281a123c24700f2101c0294247804a1e2c1234375869e0dd2220c9831332264ca05899a848f101c123802513de279c4f68557253a5a2c4ea4407804a091c1a884411b42101c03c802506a2110454a94e51b7d11060168374880f091c6d0802516ea25944f689e713aa) (ReplayFast.packedGroup 6 0x13e026810713ce1cbc0298107009a279c500802b007e00bc9ea8127067a290c140923520f61a2c3ea84a30f5205ca026c02b007e00bc03c89ed009e00fc02680bd2f8214640a180b5005600bc03c82b6817b02d40268025005600fc0278627005e07e403c843b031a0dec11b94ac816b0094015803f005e01e469589d5005600fc012804d009e4f5490993cd064a1afc01780790aae5bfc4ed404f807e00ac017807909bd0136094804d27aa014c09480b4809b04a40838a19025200ac01f8107005e2a5c0948025005600fc0268107009e0634695803906f6060422b86250cc602f40948052817b2b9c5998b1f160a5ecc589404f809e04a402980b5820e279a027c129004a01340838ce50dee0cf460e80b5017a055c0c4967f009d055e5638e1d15cd04a601f802b005e01e44eb802b02ae0634012837b2f1e0d3c0944157805600fc01789ed0aae01340d886fb02ae009405a89d5038a27ba0d8c9d7031200ac01f802f004a055c4eb81290629055e015803f005e01e44f6803f004a00ac0268ce51a5600bc39f9403183a01e437b80b502ae062617489da82af00fc012802b005e01e4027967f1c3a276a026c1570312014c026418982ae041c015803f005e0094695873f0501060611d818082af0134015803f005e01e2026c04d020f00ac01281930f15013602689e6809f38940ea81dd03be37dc64f96891d1901360158025020e2fdc015803f005e01344f682f103a6013c8e54107805600fc017804d13da08d41c9404d805600fc01780251a561cfc083804d099204a611b82aa809f0d0c612404d85d20bdc574403f809a06c402781bf009a06240f881b1009a00fc01284fb05220c640ab804f0cd61bdc71d8793025e1d6c0948d7c831301340dc804d03e20134bbb804d0632055c0278189143107c618c802b004a512c1b9818d06c106fe8ae8052807f013401f81b9a2ba06c40278052807f01340ab804f152a06c402781b900a60134b56803e837306c40268157009e0a444288a42836301340ab804f13cd055e01580250ef504e6b1582b6809f013402780a102721d840d8815702be58ac21841b18272131c027415f81321daa0abc139221a013a09cc04f01420134012802b289602642c28319007e2a7c000863911e900fe18c802506e60c945be856f0b02457439b866b11061f3401f813923b25a54775852309fa1a3c32240698ab24bfc54f8fbb14d9013e026804f09de00ac012944b031a154c28491311052038c168915d03e6276a027c9eb13d201a4026804f0a2200ac18c802508162754a288829274219ac4f0404f93d601a40268319005600940af818d06e20c940ab81b9009e27a20abc02b00d21d841ff815682bf057c034404f93b61fd44ef82eb009d057eaf489d482af161414886cd13b60bac21c4069809a01a403ad15d13dd01a62c2804d00d25ab40d94069809a19ac1ad404f88de06c2026c04f009a014c034804f809e013403a404f809e050e01580252ef501d603c82d8809f013c0268053009e01a62048142809f013c04c89ed009e02644ed804d0056013c04c926f13d61cbc2ab818d067601d403482532b4245641524075809e026419d828900d241744eb886d037e0ba4bb940698286013401681b3009f013c0268143005a014c1d3404f809a01e421d404d809e050c0168a97009a013e9ea8143024e00b4012804f0dee4f349af832500d238ec03a89e7017b15940a980b52682290a05ac6bf0d9e100203ac07913b6155c4ea824702aa0a440ab934080d3050c02781270dee4d7c91a852100560094a018c1d08ae3f4c2e88f5f07ba0a64b43404f828600b40158025009e01a40c6835323ce2f8409580b500f2479c1468075116e44da05ac353005606348f3828d004a0cc49798075834a54dc68f4069828600b41408143005a057a027c143024e00b4015802503e206341a9889b016a01a415a804f25e6286405e8255006a322a034c3530056063444d8143024e00b40128079057a0b6c05e8255191601a401a8075002e44da034d1e700d201b416b801d226d095612a862f0bda1df205ec0252d2636e205ac353005606340a1802d004a02f406e8311009e4bcc05a863506122862027c1a5009d0c461a9802b031a02f406e8143005a009403c82db25e602d431a82bd0613134464542bd86de0af216dc1a52a4e36e446741f1828600b408381f106d6137403c843283e3050c01681f1020d0aae2f79419172d050e01580252e4a050a0dcc0b7091e02d4ad081112c5a03449fe932c82870b6c0dc82ab005600941b9835106120d940c98142861301e416dc02b06ca064c4f382d913da00941b9835112aa276a15bc2b705210b66168855713d90b464ea929d13dd0ade77089ef0c3620a2155c27900a505ce0a88172854b27bc4f489ed13c210ac4f1425393d2276ca2f89de848f27a497589de83e7489c4ea41b9805600941bd819303e606e419f830883e706e419f89ed005600941bd8193267a0ada0dcc02b004a0dec0c993d50286057e03c815e836f1be44224197818e032c559416d8ade5502066c8ed0142256a015c02b0cc200ac0668319004a0dcc1928197036e4b7c369962b025e14748ae816d032215f40a3803f03560b44859874d1dd506de0b681b7032f07cc015866100560c64123802506e60d840cb826f05a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2564000895710f60a4486e880f10be1d1a038c6e11d61019600080db017a001403289570142249a032c0bd000a036c066815b00e2181c478892d104e054441480e316ba52a4930892500ca03143824071819a056c0128071005e0bcc06e85b70b5211f4338407180e2051a05ec0db019a056c000800f0042007400b88ed11d21c5446688e50312009400f80bd25aa23520c4d39f10f2000447488d700be401433c88ef02060fb206dc15b01b647440668146830f23c400288cc81b715ac06d80cd82b601cc1488187019a0b7c2598025001e007405c88e50072235443c818922264aea0c4c37f07061134235872b11b9061e039802501ba16dc2d4856b03224b5c2cd84790ce1058619287770e062d420adc5b70b5201cc012815b0ce25ab477940db81ba12147f4916300e501c606e83830702036a015c10901f6191a000c071004a00ac2db85a90ce201c4012802b000203742db85b10b5211f447786930cde056e2b88882829f24b446b89290132442c4784071926a00ae000802b126e01ca015c00122f2232c45b8071000245e416f97df112222344528039069a0284885802f096a00aa000c00100e72294038c0051119019643c8005110100061bf85b70b5201c400084b5271a19b2000c0710b6e00942d4866f001e056c03882f3028e16dc01280dd0b52005cb71867108ee01cc00084ad07060094b7180cd003e03742bf800f0042007400b8273237a14a45cd814f1c12019206dcfe901b61aac2254071804a056c00785b10b5206f403883010c4e0584b9a921a80e3003c2d8801700e207340c486af030d062600b85b1039a003c03888ef1af2061e2c7889482b716ec2df85a902b6285c77983532d7d056e06e86f70afe12b4010801d03025ab439b915d02b63fa45a596992f15060601285b70b5219ba0b9c025064105c6093876682cb109423d866e82bf03741bf83832e4105664828025003e0984131888482af08cc8c14135883a440a083c3270512041c1b341298a220c9cb6a8289020f1f6c3f087cf206e055c898404b8e6e23fa00fc04b13b2001451280a1020e007c13c84cb0072026481a815f09f61c441b4910d1725007e01c80a11752007a025ca2f026a27642c2805302b227640028a25020e04a48bd840f072e5ca47ff8567095614742be86f727aa4f348c081270eea0db42a78727036e59640da8e210096082a0acc10713b20014512812922f63ffc2b384ab0a3a04d48c08159024e1bdca738fb727120db41cd872704b206d20acc79113b104d640489d90fde04a601689d9000a0592083c9d902e2014c0ac89d9020e04a40028a3507461b945d58dd4820f05c4083815913b200145128135175a199451a4159820e05c44ec8005144a1d0c4048bad02b245743e18b8e82b305c402989d8820f05c44ec8053020e27640028a25024e0564a738b4482b305c44ec8005144a4d8409ad3d5171d041e0b889d9000a2894029810702b22eb2083c9d902e22144083813482e327640028a250132028401c8a3302e22d1417581730302443c5a74181968a001451282b305121fc41b48e6d103608fc42d8e4682e727640028a25007202645a2926f146905c64ec8005144a00e451189d9188228ca0b2c3a31b8505669b08b4c826b04d45a441578a4e149418941439a4e05f474e41399dee05c209ac9d9013228ba083c107025304a409a8a252e5225aa094c12913e604d4bdc8a24826b00144ec412993b2306c4044107852228940028ad680eb2f1c0028b12809b5a0476686a51d9100e601c807505f6013450f802504ba28d2026c07505fa00948ae80bd009a02642ac8138809b013405ec07505f602f408389e904ea275a083c02f10a902f6050856f004a4e5c0b28ce280eb02f48ae8075020e04a4050962b026a00bc0a1910d0aa1050e1318a9e826b041c03a8165028504a605e915d13de041c2858075017a04d44f54107804a276401280bd22ba28dc03a80bd014258ac2ac802522ba50c4805812880eb02f403a834f030d01d605e915d0b0a01d40d9807502920d3c04c80250e260d0c0ac8e5480eb02f48ae810702ae00bc09a807513d614444eb86ef13d218141a182d123aa214c2aa855310e21c2c4f08291206e1afc7e8831a80eb041c03a80bc820f02f48ae802501421564b158139020e055c2c280250002370c08287af19c5055e08381438b0a391209cc3bf13e504a62738bb2820f02f48ae8107026a00940948f45199a56e466182b6826b457409c412984e600940948a0b15ba2aa456d834503860bdc42996e523da0a7c6cf412984e636fc6d281ad052e2b34b728aa6820f02f41398025014258ac0b287571b7d02f603c89ed007300e4238829080731d0c03c80390b0a140a027c0e11a71013601289d8807f46046c34039807204d4012804f27aa00fc56e940b155100fe37d82fd00723eac01285192f8233343a1832104fa171a01cc04d0e5e12ac01f81490b0614641a782fd0df60b847d196ef1c6258f404c86dd0daa00e42e0818d1f3e406a01cc5570d7e1d144319037007100fe3a18da100f200fa027c74300f100fe4ea89e9007e27ba026c5191f8d00fe2ab82848073101c4b2402b940e571c1c74025809a00ac01f802f020e2a5c027803f0056063401c80251a560134083814313ce0a3c54c8a7f0d021f4205ac0531665) (q (ReplayFast.packedGroup 6 0xb56579826d16410b4e29789dc8567176c111425d928a097406a826d0071097612e82b309662bda159c09913ba097606a802504c600e212cc4250bb60fcc13e40d581aa0a720ffc1d505a5077e04c8a5481ab035424a82e1007600d408741bd82fa074a0c6c0250639035614e85db01aa00d40de40d581aa0974068829d0c9e087424a865f03fe077c20a818c83ff034414e864f043a125432f8423031b04540c681ff0c39077e2c188c1034a008c0ef825884bb0a742ed8495037a152429c803b04b3010c2124193abba0a5a03cc0791406096454f84f726c20b5203cc4f7056625ec12e802500f2064c1c4829880f327a412e807915250ace12e8a9d09ee37d4012425d84b22a7c12e8a450832295c01282b3064a0a246d8425d84b22a7c8ae84f684b31d8401c40a18dea1be40a7403993d2097412c80a1007229141878a9f069644fc96a8c9d153a43cc54d430f861e096212ec41915f209741908b63221a0962190c41915f2026412c422384463dc2051c2230145007e11193308003000400f431b922a007a01fc223007d0c66228801e801b003400f4317a65a007a012c025003d0c5611192048627088c1ca4311844616b2123c247003d085e111821683e307c400f430984461efa0f3c1e7003d096e111825a8603088c66e42fd8446234a17dc22325b10bde111903c85e7088c7a741c38386007a178c2231fb10ba6111921c85c3088ca6742df844620920d8c1b1003d0b6e1118c3885b3088ca1242d78446475a168c22324ad0af611193b8856f088ca3942b584464c8a155c2231e850a9e32b801e854b195400f4237846e007a11cc239003d06f611181bc847708ec00f422d845a007a118c231003d08be117801e8433086400f429f8ca2007a14ec663003d0a661118672852f088c33a40c184460302147c669003d0a16333801e8503197400f423d847a007a13ec2230cdd02be057801e816702cc00f42758cd6007a02ed17b0ace145401684cb0db64e345be827500e2010439d8417250201741c84279829255f20a7c14f003d09d62ec86df28b909ce595800517b102de05b801e84bb2f9c0028b3884b3014c4f4425588aa11cc270931c82db07543924001800205b202ec00100b9094e00083d4848f000431f423580021e12119c0010c15082e00093a6831700040c541f980023a4a0f9c001054d07c60008b9e83cf000429141df8002318a0eac00120ad074e0008316838b00049a841c3800252e20dfc00122fd06e60008636836b000487141b3800218820d8c0012a2106be0008fe2835b0004918418980021b620c3c0010e9d0606000928282f30004892417380023f220b2c0012121057e000904c82b7000464341598002194a0a7c0011dd5052e00085c080470004011414783da367a06ec12b025e0104a6240db876a18c2066c0010a0a079c0bc8f10817b05cc18e40bb825612fc01982131e2a2ddc5c340b99f5604ba051c0010b5a19bc2dc863b1d2501660128059003d01ce05180730172115422f8bf481731e1c051c8df0146117423089c68147237c4e2847517e101ce5ff89c908d62fca038c02d206500be017802180422282034c661003d01966d28dbb053e3752017c005111500ae14e8dac804300ac01080251aba007a015c1730043009440e401d8de6052a00bc0251049003e00085e70ad61474b644001911a005c04c8891000201cc00b8039035a1444962889c800300ac000837f003a048c66186bf10fa005c03980390ade220c007806903590076000802b00e615bc4418021003a232a010c0170132224200ec073002e00e40d68511004a007c01580dd06fe371c96280970136028c43f8fa91219005e0d68001005615bc03988830042256c37780252e12007a007c001005606b406e956f001e00bc126838101ba0e0c007925f05be00ac0178186801f00ac00b800f0b6e0074110400f801e0074015865f017601cc012861d003d00ae039802b004a16dc2d4867480570194012800101ba003c2db8381003a16a401580b92e5219bc47292b900a5019603c888c8057000406e837f070616dc2d4856d02c90086be98000802f00042b780dd0afe0dfc0078383095a1d648de9659099d000600b8071000a16ec00085a900ca1b842d8815b11d2008431688e71d9d008600b8001017a516c0ac401780e2001405e802b11ba036c06e80bd090a23bc33c802b2b56033403880050002003c010801d002e23a446c88dd11da051c38a40cd819a01c603280711252009405e85b70b52053c0158674829f01c40328181125101c6038800100ae1b1c461402b82be4b44015887280e302f401685bb000216a40328070828f477c40692fc81b7037405e848511de0ff42d486a9081902f6032800101ba0e0c05e80db028e06244948927123e24743638d51123206c40d7814e836301940a385a90b6e19b20c4c00500ca23ac0d6814701b606248968a70831306b400281b102b6036c0c4851111de11342c4882b1fd655e20d8c93301ba1a2c0d6800501b606240ad88ed066e427a066c005019906b600088c2831301942a9855712a1051e1fe814702b6036c05e80650002001468d89290d8e249a0adc0650002003c010801d002e23ac47486c70e29051e00080bd00ca16ec2d486e1063a3ac206dc607017b02f444640cd80ca23aa05ec0650142) (ReplayFast.packedGroup 6 0x123c0cf8c28826706549ad8198814f029c01a82e10066029cb4484af095613d4274943b02660a42053c0a704e20bc2053c03309d213cc1f385d5034a12bc255831d0266029a178c4e909e60f9c2ea8133095e12ac178862b0dce029a18ed6570dce18540a740a78956029c02c42dd833212640ca429385423162148c4b1095e0a4c14842a184e200ca113cc47044e3062148cc1f18aa0a84625405985220b745294017802e0162161c75109f9016601280590c3a009402c8cde823f1c7428282c3023d01ce0398c2c862719042ed829685f31074ba042bd857a05a2168c0f72e8106363b385490d16122492f877303190aae24d900085471a5c75d42478aaa5baa0b6c02f02d90906a7c816884670094a04404b8ade012a0d5c1ab0d6e052a105c73713fe48d437b86a90e3d066e2b187aa83230a14123418d8466082a0c2c5f3054505ae196803882d3187411e415d800a278a09ec26b01eb001407a896482730e1c0c240f581ea5ed43b0802d06520d8c2bd40f5805a04e4022894101e904e602280f3067205a4002849d22f6279407b89e10ec20d8c09c911b2a3a277c1c3835d1d6504e600289e5250a27b207bc13d2fc2197c09c80f7031904e609c813d0ad25f84248865f005a05ac835908f0f1a05744c0896512fe25f44b3850712e21574363872d0dde345489f88b30c1225b419292bd12d1063609c8569031a04f4bf0865f13ee297452d8a590e5a27740a885650322468c459886b0d8e3f0c7f5819b00ad06464fb813d2c15063683f896e82730a7409c879902bb0644968413981ce15a4248813907e23bfc0c6802520d645ec2768f27294605720c6c0e704810576168923e8273197c0ae8b6d01ce038409c813d0ad2124432f8c01211e34d422d8bee8273197c0ae8b6d2fc2063409c86ef154106360ae865f140d04e632f8a85069a1a0409c876882bb04f4bf08eff02ba2a8c5418a6913d61cd4502415d81ce06342488eff01c204f40ae8f19032e1e343638d350556116c4ef8a6d0d9627e2155c9e3150e1b2c4fe419794ba2944526872d0dde224a0c6d2d1004a06520aed2d101ce520a09ec13d0cbe0574002818d13d9057609e80052fc227aa09ec15d2b5600b40cb896f12ea00949b080e1027a259c06795d0832f0a740cb815d0ad2423cad58491005a0aac5288a4d08b604f47b942abab564d8417c89fd01960aaa17cc0c7055756ac0ae936101c2026c2488569211e00b465d8313008d065e0ae865f13ba27b44b280251bea05742b4908f2b5612440169361155e260c55980e1032e0c8a120c19525a108ee3b886b082bb15a48b1823713ba197c2b4916320fe0a7411b8a5b2b5629444fb80cf02ba0d0485d88ba846f097c14e41638be2168209ec56909220aac09e8163010e00f421441638ad21244179906b0a3614540b141a38a6e4c6a05ec0bd011a0bcc11781a3017a00b418b423185f227aa0d1c0bd034608dc05e8485011a08c41f892b72cdd08de07d80b705ae51f20d1c0bd046202345c880fb1dfa00141b18240817b02f415584852926111a05ed5ab04620ca405e823b0752068c242829d03b219e48bd8236817b12148e0853704761c1c1d8823106c656ac34e82792f86189c1af9531045e087c05e4279800a09944eb4273890a0762127c00506c6174ca538b3c848322c44ea423b890a192c2224237800a27bc4ea89ed13d6277c4f289e11df2093a0d1c4852b5647a40ec84ed0d12068a118d3070e910766224844709da4b1a054c0a9197a32ca0eacafb01322f7a054ccbd015107360f9903a831b00140c6933d13cd0636002864d13b609b44f494a713aa0d8c3a1831d065243344f7826b250a259469889e4830b113c760412b9772026456f4121800a0bd44f5411d856e043a05ece0b017a3ae206ec15f0ef902fe2c18278817b38bc0ec8cf681770edc2e28c60806700cc034818c806700cc05d8237004a0c743ac802a806703742c180bb00660b9411b802d004a04740cf80bd064a0afc0bd922302ee5114b0f96a5060616bc35c86b70d760c74b5183590eba09d426591bd003248d48c78795229208ec104833d02421a945498273202602fa090ce0f1b2a0aa476740bd804a02f405d8231046e0cfc1208de50242359208ec0dd017600cc11b811d041904861548e62823b459435b81212446061206ec0bb046e00b401281991a9a36941548dd5017b1d6418e40bb806608c401280bb01ba02ec08e8149025e160c012831d0a3212ac01787590eba4dfc05e411d817600cc118802501ba340c25980bb004a08c401980dd1a0600e41368afb004a02ec118803301ba340c57f86ef005a2bdc01c8583025e12ac172802f218641dc57e8aef0eb21d7414281b10a2e09e49bf824681bb00b40cc8db5033208fc1208daf058e138a05ec2a5050a07541a2871e817700cc0178025025e0c1c1818519031a1d6413a8285054a4e340ea804123f61c7a019c033017902e62328bc2806708c411b80250eb21d4c0fa9513206a16bc37f80b90eb207d43a9811d01ba04bc8f9812b0a2e00ccaa88213017607345b941f18b020afc16490491d0e07c21a2d315048d0cde20d9104805700ac6f783371cfd0cfe75e8e0b05523622106c20d1b490cf67068ecb0552364a19bc2a91add0cc62bb84d8847708ec087432184da01e2187c5551dc9))) (q (ReplayFast.packedGroup 6 0xa7410d820282ff0b94538817f14c50f7600982e7802e0eca172d01305ca0b9c3c987a706e10f6e28c8017025e229c1a943d5802e2bc404c8074879b0c147a995ec86bb005c1ae43bf85ea0cb21abc01706ad0e7616f839285430a841ce43b3854220d2066c2a101990c76150831c808f0a8402343af854222aa006c2a10019050e1508142803f0a8400f43a785421f32000c2a100010c6e150831a87470a842c8439b85421fc218bc2a1062d02b615080ac872f0a84306439585421cca176c2a105d90e4e150861c87230a845be4241854209021c7c2a107b506fe15081be87170a84b4e438985422b3a1c1c2a1171905a6150816887030a84629437f85423a621bdc2a119d50de61508e2886eb0a84676437385423a521b8c2a11d490dbe1508e4886db0a84715436b8542313a1b4c2a11a450d9e1508ea286cb0a847544363854237f21b0c2a119090d7e1508c5086b70a8474b4359854235c21a9c2a11b090d461508d7e869f0a84614434d854230521a5c2a118ad0d161508c2a847b0a8411e433f854231aa19ec2a11c950cee1508c9086730a84679433785423ab219ac2a11d610cbe1508d26865b0a847414323854232ba18ac2a10ff90c260028099179d0c161f8961a85e3080c13a423193ba001411842eb85423a72174c2a11d5d0af61508e5080070a8400142b58542338a148c2a119c60a72143c8b9000a0cec09542718542302a0eec2a103be0774716426185421f0212ec2a11c59095e1508e0681d70a8407b80ed01d603bc6558cf31d56125cb91402d85be00b2110c261008901c6150873700e20884002865f00ba5d04b244235833e0782113c2a11781088615082b519c500fe150856f09fa13ac01f8c3a842f0a84755420385424eaa0fcc2a11b8107c61508c7883c30a846e141df854232aa0a3cdbd028e31da0ddc20303750716549809915f106de0cc825d033d003e17f800e8367001409e89ee8203040439041ad8ad2166a0c4c64104f900b628a856b005a15f439b832f007e085c0b441878cb229120a5c6d70dbe052a0bdc2210d324cca07ec32901f905de37d938d0a3258c47ad415981322a2205cc469017105561438d64829b1a5c764413583be2772098c15302aa2ab2090c1650ef9047e09089dc8237598c57d82eb15bd03f61a18a5c8123024479c400f8a3a00b412b800f0da6053a074c63d0e8103363a5823c814f107414c40a38aba466a049c62d01ee3df202ec81500b9018e01d831480bb262c04f8af0809705943ba402583c2366a009c0930096147413880cd0b2a018c09a84a11b521cdc01680a3005e004c369814f1fa60ebc02e94e107ce3ca42c080a7274612c411c8025032a4534146969c814f3b6487740938a3a1bdc8178013005e09c468c8da90da60712025c51d04e2004c06680a7005a028c025823d01d23bfc04987190b2a0094031858101fa01dc78d83030b1e286c2c98f33023626944ce8305134d03f628e80cd0b2a09c400980a7005a028c025823d01d2104477f80930e32018c13880fd2d7e458434c8633041d03f635e8ce481d319042c08da90e6e030a049c02d0146012c11e80a70a3a03342ca8f290dee0094031802f04e2160439381870126128420886bd023e08d2049c02f0a3a1bdc39385811dfe06cc04980e92469012e053851d019a3ca437b902f004a018c017858100961c9c0c380fd02be047e98a817b032903f6066804b0a3a1bdc3938271246a3f4c9ee40cd84e214e419a92348097028c11780a70a3a00940318271005a3ca42ca80fd00964e546d48eff082e10441c581951e5200bc37b851d0b02033409391f32ab648ca07ec51d0b2a004c05186f7205e018c017827101fa36a4b1282a70b5e1a540fc40fda3661c6413a92370da6053c91784a10bea0f9a053c0a30a3a1bdc8178063002600bc138802d0a6a12ac25780fd0b2a060408f9635014e09d4250411f81fa1474009802f252a06dc2a28fb70dee40bc2fb9293095612c40518271005a52d408f8da9029a083c098969c829b018c29a8f29004a0c0cbeb8194823f09d4b2b40a38a3a1bdc8178013005e09c4016858101461cdc7eb915f246e51c436982e902b204d40db85f505be0af40b482ff05c2001c0058227066e14140bb814c804b00bc13886f70a3a00940c4902f0145018e28e82711be236a428e8df100261afc01782710dee15ac0c486d100ba457c91b94710da64a5c6f382e9090e053c0db806305fe0d5a031c11f000a018a08fc9dd00f209fc4eb406380f201645078a4f149a018c5284013a42a48ac3b2802f04e21bdc28e8581052207c430b862305fe07e431d81ad095e4124146811f00260ecc68c8da883e30a449158323052248ac178851d0a721654794854d0a8a0a4490a922b0eca00bc138836d0b0236a42e78309280207c4a79931486473dd491a42f19eea5afa148c2710a3a1d9477f8da884e3005c138851d005a0a44178812f2f820c8c00287808647275c13289dc85230a440224271805e0734138431d9afa35fc2018cc085e31bdc24e97b52bb64702148c26b052209c401682f126c21eda178c0e72b56005c42480e1005a349a148c6f7211e40348a197630a723edc1b6826b005a1eda138c0f70dee159c9c48f7d005e07ca022c017008a25ba019cc592ea200ca053c0a72ea20094255922f0916) (q (ReplayFast.packedGroup 6 0x5c262423d802e0b8a013c017004d08de00b85cc8443005ca22421b802e508a10ac0171091082600b88b883e7005c6f341ef802e4cfa0f6c01717b5076600b90f88333005c0cc41d7802e0c0a0cec0170339075600b8306839f005c57941bf802e29420dec017179d06e600b8a4e8367005c52a41ab802e28e20d3c01715ed066e00b8af082e3005c57c4159802e24aa09ec01716c502f61b08225067501de0b880bd00ee1aa4242815880ef02f435484850a6e110c1d8856b027a5cdc0ec917b01fe01dc8ed82070412066c3a94077890a02f435481d9027a03fcb9b80768337189c10482071e6e355a0b8c485017a1aa409e973703b2173c2ca84ed0d0a05c402480ff00ee0f7c8ed8613040e1d4c0d58d5682e3121405e86a902b35cdc11580f722f6547406a40bd890a03dc05e94a1045645eca8e82a0827b16742cd84ed272504d60d381a501f3163c107820a817b02f407c8031090a03dc14082d1020a167406084ed288102f624280f7017a04d4140917b081a04f431986b10d3205a209ec135050203dc242917b081a02f401a804523f20e5a09ac48501ee04d409e80350d6218ec0cd8296827b04d407b813d0c7605640b4413d890a1ac209ac5db056902f605e85db056a0a0205ec017260e56ac05e8035033605c4002813d026a093c2984171890a1ac433c817083370b840344171890a45ecad5819b0a3a05c20acc1eb052d02f6242917b01ee1034a1595ab02b203fc13981690cf202f40f5819b025e063400b831d149d068e00b89f68337015c0798017032a0f0c52d4195802e29720acc48502b208aa07cc485032a03e4082859d0346166a0cac48522f603dc2069722804b075c0f680248323193c210821b0725061e28f88bc83070f94115417387263db42e341599ba2373c1db8dca826b04f400989ee81e703cc09a406d89060ea4036870304a501b628b806d23c5055677f822a82a7003484785391f0d04d600b8a5882570fc4929822a820f005c00690f70302004c1158141002e03dc0838a4f002e073c2279018820f005cad58a5080bf005c02f40af802e0652038c01721ed00b6375867f0ffe2104720400d802e02bc4ee8017005a02bc52d8017001a02bc0388013020e296400b8c09039e42ba083c071001a419c0c780eb855e0112006c017015e01c4009802d045603dcad58107078a04ac09a85150ace34c483380452bba0884075800d037a0cba09ac01714a2005c397815301ee050452780170696113c25d8387042e202c0cd849d25fa270a095c017015e00b452d411b802e296a083c181015f02bc00289db06aa0ca417540af815e00b40f740af80e202bc0c78748815f0aa417786f100e22134833805880e302bc038832f02fa0782057cd03072a094412482bd05d2253c12e4071802e340c14382ea80bb005c09a402d80ba00b439b822b1f0e01c4186856f13520e9c057800505520cdc08d839a815f005c09581b303aa0a243018e7a80e301740168743015e041c03881b3017309bc02240af8e6e3e1c02e802d045602bc00280b90c06061c6048a93064e0c7a05cc70713520cda057c05d0e0e26a4016822b0366180c057827505be085473040af802e08aca8e83d51d860ccc1c3815880e3005c39b805d005a1d0c08381d5005e06cc37b92351f6e19e409c80710d1a1a3c0b98263032202bc11786c126e612e40aa40af802e1cdc3a18107005a075491a805d0cf204e4038868d005e1a3c0d982630dee05cc0c882ed07aa02e47c380af0d32006414640af81b202bc11e80b30372060c0848d350486397a09cc23704e901c600b82bf036608aca8e83d5093e22b409c8bd6805b01c4016914d002e004c02b82bb025e13140c081cf06b1060600b89dc805b1d942eb805d20ce45ec1c8802f031e00b40c0411b8512061a038c05d00260aa44d4822b066e180c03c405d8456046c88f804500d209dc00b87650d7e01a40228013037e197c02e8057288e01c4578411b802e1d0c08d81070156075208dc017229a0a1c0f9801701321c1c08d8292837f00bc0df41f3802e08ac32f869f037e54740f9833306e107ce00b869f037e197c03a800503e62ca215fc01706122bca157c26f00f10aa607980ab064102be06c80af07f23c42083c005020e27ac00983c0820f03cc002810713da0014beb89da820f005c157822b0a1e001416981068527005c19682eb06aa0c1a11bc2df05e108ae1158017149901c600b807100d106060f382750302128211ac2170672100c1b8422b800a277a0cfc017033d082e00b89d7000a283a0f9c38706e1071600b830a836b1abc06a41b3802e0712015c6bb0d6a00aa0bfc17f06a5063600b80ab093a45ec0d988a682ff0aa419a4171ad1206ec11540f181e20ce2080cf3f071503561b881df0772085a061c017020102ae0558ce501861aa491d40c3802e4f3405586f7005e030c38f81b50c4e0afc18140c3802e3394341812702e200bc055820b002616040f9817f0526063409783b32cfe0e2c06a83950ae6030c15e418d8026005c11a417f802e004c68183b281570f6c055825f00d102ae1ed82370156004c54b80ab07b6147c28c8013000a2ca41d192630eb60dc2055c01709da004c017817f031a1d9c34585492d7e112c05581e082ff146428f83db07ba049c7c392350cf23edc192817f0d06) (ReplayFast.packedGroup 6 0xe403b81be803b00cc3b0803900be001434081ab00ba1bcc1a480f70ed20af4435886f003a201402280712f6a34c405680f302821cb4202406180c224ea053c34304a901c688f911b014e011202fc0c700be14740198013007207642b580ad00e201dc07b80050356068c0ca82bd037e01641a381510e5a31f2063c05f0066001405c80ad00f206ac0cd81b300420d1c89f912f055a065407180591052073426d822a8173022403c405f806601e402f80af000a02e403b80e1042a343a05cc0050356017c0228073018e03cc002813f237606ca02fc0f3000a017c126819a80bf00140d180f3000a054402f820b026e06aa02fc0f300be00cc03c8585000a02e40838052817318a4037813307d60b42049c515095615f41fb8eef0572024c98a8f8b02324e1a019c0b906ae02e46898701006502e605c80332d6600343c88032817f1c1c12440338066022e04c80a0806700cc039808b014244bc0718829048e0af2045c03300e60d1c1fe808b0ec60ab4050c0050365022e09c80ad25d2022c0798139015a1594822812325a5022e002912f01c620a441381b280e700140d14069800a065201bc48b045500ce00281aa800300c40d280430bc200cc9178f4d1b5601a47ad943700021b6c2658177206a1ce4039822f03ee50dc36d81770a2e00dc08e811680e700c40a74037806250bc1198c3f047e310a000c0a10002160c0cc8c36800301a401881d5245e17840d28001245e010c2f08dab021e57dc0348f5b286e3d3428b8033034a00dc1d59201017e55f40398133035e0b24092810d087e022c1614125806208b49ec411b80620002087d22f008617846d58f4d0a2e00cc0d280310e5247648f9811d2afa05e4145814e814301a401881d5245e3d3428b80430bc236ac01981a5000245ec2cc80bf056101a603485e11e9a48bc0d280311eb6186400040699e9a178491781a50062000428b80a1006e3d6c10881c70bf217dc124917500d23a4401c40a98152030e0878044814300c436d80a10e4900fe01f803880e70b14ab04037ae960f2c1e9803700620a146d5942b054a046c6f1802f01861ca436d814b00e60494124832c824b145c25580bf02ae05aa039d17b00620a94017814b0db6145c2558069038a075403781b1017e01cc0ce8f791b4a4594b4f40c38a2e05b4092806f01860712092c02f0062049428b9043005e00c40348285054a07540eb806f00e62a440ff416d8a2e4dfc0fa415780de0aa41964125836201a40398f790a8e06ba08dcde3006e00c40d285e1245e3d349e18dab0a2e0f2c1528069023606ec092807302ae09240d88f79029205ae0b580af0ced05ae0ce81e082af1b6c0b640738afa14f429f85410afe50f40394125806201a48bd8da71d15047654895f6823700c411782391e9a00dc037824080630e7410f82f100625d02078cc97076e0ef464a40ed9cb639641dc8c98806300c41ce8105007502c61ba822906c500c6076803101620bcc178803181da00ec0188157040503b616f97428183073c22e81a6817b0b6c01d40ad93da001408d40a7824a08aa04fc47f0455026e0bf8256811301a415a930d03d60e4a042c21301072264105406383222582023c243048a31ca01fc16b000a08f201dc09b007600f421087830bb20e8428b83010182055c0428089007e011c03184f907560f2405684fd01e100fe14c82fd02f200fa031c09b00761084ba087830742145c0238fb9191a0b6415a4047813600ec3c184210936018a01dc0830006020c023809b0076027c15085cf014e0a640c48423017a5abc11540a78106026c05382fd043e0bc2053c09f28e2020c08e82a1008e5abcaa8409f8076011c04180790136042420e8499014e3f5c17e822b01e65544301821f070500ee2be8083008e026c0d2803b0bb6027c084841d0932029c7eb82fd2d6e0304115811d02f211b40768ed8813f020c03c82a102e217ac04f41718542020c0b8851b0a3a55420b8c047010637c48f48298817b02f41c78171077208941b14083808e026c0da822b0936064c15a4047813601140ef804701060bec15a41df85f2026a0cdc05d0345064e150932905b105c61b783b9067904762b5800281e3332414b40ad8a7218f40bc819281370e4c04d80ad023903b61a6836b07760e02056c0ad0136000c2498da30b8d02b6056809b01e2126c076822b056a3d340da40f1821e0b5c35840ad8b9e190404d82b7021e1abcb5b84930005027e10b86a305d1026e02280f1015a0cfc13b827b0136027c0cd817101db105c35782dc80c701140ef82b501da018c19742dd891a0ebc11542d5a2f648ba086c10d0c8601120dac1b5075d0a861f282a085a7126c1154145800a0af40a2811a84c353dc0b44219875208aa0bdc2b702f60864b3d425d84c2097212fc51b045504a68c3822a8157003403c8c2f00ba0a6c03c825f015603cc617812900d2225a168c1d504210afe796800c81eb001407a89ee857b1e240dc42a1854208aa00bc01727d50aee00b93fa8463005c11841b7802e06da07ec01701f904c600b8130823f005c08f4133802e04ca158c01705b9065e00b81968553005c1be4293802e0b52146c01705610a2600b82d2850f005c9fc4161802e0582139c0170d3d01d600b807484a7005c2714251802e174a126c0170499093e00b84a68493)))) (q (q (ReplayFast.packedGroup 6 0x8840e9800280d73d6c0b680430bc20694917807b00a601b4076800300e61ac4055816104720a7c10c80a900d61a6c11081d281db0494001400182720002074c1b30356144488a95a48147082c07b807901e6053c30291e904fe03cc0568d6102f2028a060c13103c1021e04381828113017403c408781e203b2031c04d00f100ae29f85390a9a15141bb80870c9259ec054823b0a7e14e42a6854506ee021c03180190112041c07489130055001600280c0823f001408f4181800a10ca05dc005017505fe002829282f300141464177800a0a22052c005014905d60028b1c82e700140c040cf8bb2033a0b8c03900ee52f20b7c25f0a2a02ba0b6c11503c1054e0a9807882d7168c4a14161807202aa0aec5db01d608ba0acc41700f5055e210816880d70114036806b00f505460398078829f00141184145800a08220a0c345069e0b2a09fc317018501be037807880c7018c14e412980ba04a209ec0370251039e1f880e6827703dc03c4137824a060a099c12500f1028601c80a081cf086422240df81ce037a098c0e703390456073819e808b0454022411182220112047c08f0089022e0458044824b0b4c022406d80da011205bc0b70089048e24a8044823b124c022410382060112084c109008903ee07d804482331274022410b82160112035c06b0089045e0c7804481b3036402240d181a20112059c0b300890416082804481a7034c02240ff81fe011202dc13904b1009602d8024806300c40b9410f8062079a083c313045d03ae018818881c700c415940e18062088a06bc03105ed033e018827c818f00c418840c5876a0e62057c3b5073d02ae1f4822a81430f84115409d890208aa04cc3d10455025e1e9822a81270e34115408f891e08aa045c483045501de1e3822a80e718a4115406f8c4a08aa036c06f045501a6308822a80c30f64115405f879e08aa02ac3d70455014e28b822a809f0eb41154039875608aa016c29b0355007e0ae81be801f4fbc8c7400d803e0c6a002c005001a0b9a002c00f001a0d74002828705d5007601f82a2801f003c00281bf003a009e03b8078803b003c00281bf002603cc01380ad0e5e159434e800d000a00b42ff801d18121b1c28680550346345442c834107e90076006804f015e00b40098027015a1a7400e80390d7e3e2c09191410f3e2194a3b80930d2208dc0364039801a013c057802d0bfe004c0798027015a00e400e404f8026009c056804f0282145433b8597090e0514022404f81e600340028052805b004c01380ad005a013a029c6c70346093c25b8044809f03cc3978565066a1b1c0a08f8b0246575c8a0402d8026009c35f86e5002603cc0068567005a1814301820b04560ea4099947e805b004c0798027015a003400e802d007300bc01c806d045500e63cb885901c61cbc2b2800d000a144c68a84e509a6068a016c0af03f1009e009800d0ad607cc115869d13520074381917500620a943b28275005e009c347814b18120af400980f30c061afc2328ba31e5e0112006c08b003a009c04c8149000a014c0098703229a003407994c7028207b49b24027800a06fc007c00f0142003c04c82e6801f003c027805f015a03cc213800500c2009c02280cb032d009e01680610456113c1d2800f009e017c01c80ad01e60fbc24e8069018a033c013818f1a62044404b87d30281009e213800504a2009c01986ef240d01a6016844f001e013c02f80ad01e600140e0819480c300b4007804f00be00e424b917b015a03cc0a080690066018201cc0f3084e00e401f869708a6023c1378ec900e308ac24c804480bf007402f8153102e03aa02fc00f01e600b4002805f0456041c047807880bf00b402f804508aa109c0708005042a34d424b807104de04f2038d7650059017e02780ad005a0fbc2b1801d000a017cb578073026214e40b0949d02de19e4397833080bf033c039404f809e082c13480b8809f02e42b58031005a109c00e869d0cfe013c38187372162453415281ef0d2a3f4c2fb85f500be302406b81f30455017e8bd90671e5602bc08582c90421013e0028195027600b2007c02d07de158c00e804f00be19fc2298071093208ac92088010ff2393c134820b013a17a4056802f001d027600e804f005a017c2298071093208ac009867f248209a4105856307de20043fc8e4f000a056400785e5015901c6009805f0cfe109c34e8697005a114c1b2405f809e0074009851d005a109c01c849d28e245ec02f822b089e004c01c849d22f60634097835080bf1bec31282ab0e3e36cc038404f80260074022826f00725f0c133820a805b109c002805f005a00e411e8697013a02ac07380cb009d02ae15e805f005a00e42138005047a1a5c02284931dfe3b2422c822a813b0af404e89450089027602f802d04de00e2016c05f00f2109c2be805f057a15a433f801d0e0600b40a4800d057e164c28d9145008a1184065835f06ca0da40ba9602805b00140d180cf002603cc15e8139015a017c3978341005a08ac45d86910f4610146044071830a1a6a02fc0f70579017624b822a80671cb404480ac803b00cc03c803300be007402e8071008a001407b80770156003424b81bf057a032c22a809d19f643f469a40ab803a01a2038c0050156065202ec08b00bd007602f800500ba001400e80330ec2) (q (ReplayFast.packedGroup 6 0x140427f84f9009e3d040e882ff058e03cc012815b00b600a2023c049008e021a031c00100c60ebc024406381fe08bc138406180c2001e0228007008204ca030c135006a00e4030967b043e030a030c2a1000203e40b485fb1919016e02181728053000c02d82870372065401481b280b7000c17a917d14f602d4187825080ab078c0ed8ddc8007015409d826f000501560b68002805700ac03c4033806601e2028c17100f101360948078809304dc03c4045823201e2021c0f500f101060da8078807f058c03c403d83a601e201cc1c300f100d614f807880631aa403c40238c4e01e200ec61300f1003e3078078801b0a0403c40058d5e01e2001c003024601e408e808f089a04e40568fc504da06ca001c003001a001400e85690b361764007869701c20b346bc83cd000203fc07c400f800a01dc00e85d90046440c8bd816700a205bc8a5800e803b00e417340058006003401882a7006a007400286970d260c1406c82bb04a500160068003003a00d403c80050576010200ec035000601dc00685690046109415d83f1003900d603b807112c200d40b4803d0afa15a43a5403d80060d7401cc00d0006001434b8f5301b20c12002c00d0006001401c80d92bd900e603c803f00d23b2201ac077001a000c01e835d00da081c0c0403180ee003403080048007000c006c077073a0a72001c07700061604002803500620a3c000841f015e05a400684ab024e024201ac07700060024021800c8047045c0d6400380ee0014001816900aa01c44b08581001a033400480190ada04b404d400380f20574011803504c601dc01c806d01fe06b40014035807201e403b8111022e098c001402380ee01340ae8039005e011401a80230091013629d805b0631012604a818a8047012407f80d123ce008a022c03900ee011401d8117000500e603b804d0072018c03280c3005e0a3c153816500f216040bd8317000201c4150826d189a178c0d1834106f1019603b802f00c60a3c153804d0072001403381690002258409080650642068c1a0837b06fe0d6c05d837280cf013403b806302ba00bc14782a702ca00e4002877702f600344b08111001202bc8bd819880c7013403b803080c30e4c02ac64102ba035c0678062809b03dc173403980720b9a001c077051e0a9c017800502d200044b0804b007a0194001403d80e601e201cc07700620a3c1538079005e0014881801309d203cc301803902d2000418c896100ce00f40254039800a01e400980f30c06440c27480770ad200c401c86bd07e200f603e8ec708b205fa01cc02f051e0a9c093804a801f50cc0614005800a107c09e804d000a00040ab800f00ee0a3c153802f00d616040b280830a8a0cac0af80c3007a00e403080550a0a0b9c2fe81492831020e035804d001e0a3c153802f009501ae026800f02560a740354005801e04ac0268077053a01e414782a7005e25840aa804b007e0534136800480db030c0be8044801f013403b829d010615a412f806d00e210942a583f1001e01f4050406d8106097c026829d070a024c04593dd0d2e01f4009816100da028a045c077009a000418b80e68107013414e808301ce03641734083809a01f40c0806d03060004a06815680fb17ac9ee404d809a0a4402680770c9e196c1c982b7007a096a026c07700f201f40268077018e4f74071863b01ce05a4069821c80fb173c07580bd02d101de05b81e1020a00ea039c3370d4a085a038c5350a861092034c45908de09b40de40658bd6081c06d4063844e02c41db838880bf1ac403c405d80d201e2028c6b100c5010675d86a31d6d00f603680c2804b059406e400b8016001c02e807904de01c2003c00b000e027404b8002800f002c04b800701320004012803d02d2023406f805101f100f6003800b012e47dc012c1152739001e003800b012e02640208001007a00941054007807a082c020800b0132025c02f8001000e0194255807303d2542c841814f028d01ce0058065095600f4045812500ee017c03985830b024fbc01f82bb0436317a032c00700ca0004097875280cb00f4020800b011e01dc02f8141039205ac0e54007807a0104005808f013201dc04b805f000217740328f67000e020c0a081c880cb002c01e809900ee025c02f80010956082c0418c1100e500f603285dd0016023c0008097024a0264107803d1ece4e6403e93b10c7617dc0a5407d8016010404c812529be01e201ec009007a027a032c00b012e000404c8213041e0104092808f00fa083403283a105823b4c1c894d480fb05a4799810c80e70b2ca854041800204240058125011e01cc081808b0132025c017816901f24584087803f1d9a32dc7088d39008233f2005c00103c2002c084807d0012027ea7881688017078400581148137040404d4025804a07c203ec5d902b1010603e80a48017000420b85d900f60314005804102023e2a039c1090bb20982035c697007e0ba201bcf1927e20cba000c5e1008601ac039800100f603dc157811c800301cc226806b000202b41c2803700ba027c038922f00f202a400980f3050606e40df80c9292902a603c80ad050606540dc82cf037d01ce03585e1008605bc88182d480d73d6c02185e100d6081c0dd832d02ee047c0c381a080d705b403580b70bc201cc091800280e7069402280a9036e) (ReplayFast.packedGroup 4 0x1722007c36704960db2005c04522f617fc037804d002214e4025400580060af2000c0030012001c00b8019037200840d98001000602e40028039020e0174231807e8003001c00680190042002400080170bfe02e401c80ad0016003c02e820b01e6144c02a81e501d243140cc80ff094a065200cc279000e005c011815101e6144c00c82730172577c0564019803a00e200bc0070b4e16bc2de80170032008c0a8820501e60efc00181b9036652fc99e8d61023602b200cc0090416077400b88fd01fe09c200bc0070012169c000800b04ba082a005c003017202b4002802302a203cc28995df00ea010408282348003000c00580011bc604fc0f280b3041601ec0a8401181e6045c05682bb00860654040805680130024105826502e500260018007001a05441008005001202cc03d80d4801317c40048f5d2836030a004c1fb040204fa003c063000e042c08280ff005e05a4a78800d0022002400c8025007e07449fa803903fa12bc00b803d1e6203f4013879b04a5009600380ff06450066003810b00bd005e00c800900560a5400b8b69012207d4261812c800f001c03180610b6a12bc2d785a701f2021409f80fb0166009415080030b6a169c646807b009e086402891910e7a1e3a012c003043e03e40428135008e0e84646807b00a6))) (q (ReplayFast.packedGroup 2 0xc15e935d00b10026003800102a6009c8338145003e032c0a140078002001c0138036800f0304000400584be1672000c1e1000200ec082839c8003001c0008117004e00c40028015003606a40728314800b000c0038001022e01148bd80310172009c01a800d001200140b9800b018a003c1c381750226) (q (ReplayFast.packedGroup 1 0x6e2003c26b00010016002816d00010016003800102a600240448005028a050c07782168013001c0a9802d002603cc0038153017e02e405686f10012) (ReplayFast.packedGroup 0 0x5cc13680030002001c0b68027037e00140ca8033014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37481 : (runProg 6 (evenMask 217) (s37481,get4 s37481 0) p37481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h26 h29 h30 h64 h76 h78 h87 h88 h90 h93 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s37481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R (R Z4932 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1950,Z5852,Z1950,Z1950⟩,⟨Z2633,(R Z7456 u30 30),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z201 1),Z4012,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1220 24),(R (R Z5038 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2081,Z6780,Z2081,Z2081⟩,⟨(R u23 Z2807 23),(R Z7739 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z386,Z4324,Z386,Z386⟩,⟨Z1457,(R Z5157 u78 78),Z1457,Z1457⟩,⟨(R u107 Z2239 107),Z7043,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z767,(R (R Z4750 u12 12) u76 76),Z767,Z767⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5375,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7260 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4951 u12 12) u76 76),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u118 Z1988 118),(R Z6199 u30 30),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2668,Z7519,Z2668,Z2668⟩⟩,⟨⟨Z265,(R (R Z4082 u12 12) u76 76),Z265,Z265⟩,⟨(R u26 Z1317 26),(R (R Z5054 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2098,(R (R Z6847 u64 64) u128 128),Z2098,Z2098⟩,⟨(R u24 Z2847 24),(R Z7777 u30 30),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z449 65),Z4570,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R Z5174 u78 78),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R Z2294 u76 76),(R Z7119 u30 30),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4781,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z5484,Z1782,Z1782⟩,⟨(R u49 Z2505 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z4996 u12 12) u76 76),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2041,(R Z6416 u30 30),Z2041,Z2041⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7588 u30 30),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4111 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1388,(R Z5076 u78 78),Z1388,Z1388⟩,⟨Z2197,(R Z6908 u30 30),Z2197,Z2197⟩,⟨Z2949,(R (R Z7822 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u43 Z532 43),Z4636,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5201,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2321 109),(R Z7175 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u23 Z954 23),Z4864,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1859,Z5702,Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3564⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R Z5022 u12 12) u76 76),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨Z2059,(R (R Z6626 u64 64) u128 128),Z2059,Z2059⟩,⟨(R u118 Z2775 118),(R (R Z7626 u64 64) u128 128),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4168 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1411,(R Z5129 u78 78),Z1411,Z1411⟩,⟨(R u43 Z2222 43),Z6990,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2993⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4724,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5271,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 Z2337 45),Z7219,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3211⟩,⟨⟨Z999,(R (R (R Z4913 u12 12) u76 76) u78 78),Z999,Z999⟩,⟨Z1884,Z5782,Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R Z7414 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R (R Z4936 u12 12) u76 76),Z1035,Z1035⟩,⟨(R Z1967 u54 54),Z5859,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2648,Z7466,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z227 65),Z4048,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R (R Z5042 u12 12) u76 76),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2085,(R (R Z6792 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2819,(R (R Z7747 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z394,Z4480,Z394,Z394⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5162 u78 78),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 Z2243 43),(R Z7054 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3067⟩,⟨⟨Z775,(R Z4756 u78 78),Z775,Z775⟩,⟨Z1746,Z5409,Z1746,Z1746⟩,⟨(R Z2457 u16 16),(R (R Z7271 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1107 24),(R (R Z4958 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2006,(R (R Z6258 u16 16) u30 30),Z2006,Z2006⟩,⟨Z2673,(R Z7531 u30 30),Z2673,Z2673⟩⟩,⟨⟨Z270,(R (R Z4092 u12 12) u76 76),Z270,Z270⟩,⟨(R u26 Z1327 26),(R Z5058 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6851 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u118 Z2867 118),(R Z7784 u30 30),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u26 Z478 26),Z4584,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z5178 u78 78),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2307 45),Z7146,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4795,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z5494,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R Z5000 u12 12) u76 76),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2047,Z6493,Z2047,Z2047⟩,⟨(R u113 Z2725 113),(R Z7598 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,(R (R Z4118 u12 12) u76 76),Z309,Z309⟩,⟨Z1392,(R Z5085 u78 78),Z1392,Z1392⟩,⟨Z2203,(R Z6919 u16 16),Z2203,Z2203⟩,⟨(R u26 Z2959 26),(R (R Z7841 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u107 Z557 107),Z4656,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1590 23),Z5217,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2325 109),(R Z7181 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z983 u87 87),Z4879,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,Z5764,Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z7378 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3574⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z5026 u12 12) u76 76),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2063,(R Z6715 u16 16),Z2063,Z2063⟩,⟨(R u118 Z2779 118),Z7692,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z354,(R Z4180 u78 78),Z354,Z354⟩,⟨(R u26 Z1415 26),(R Z5135 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2226 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2997 u90 90)⟩,⟨⟨Z724,(R (R Z4735 u12 12) u76 76),Z724,Z724⟩,⟨Z1652,Z5291,Z1652,Z1652⟩,⟨(R u109 Z2357 109),(R Z7239 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1003,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1003,Z1003⟩,⟨Z1888,Z5788,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R Z7435 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R (R Z4943 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u118 Z1972 118),Z5972,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2660,(R (R Z7487 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4056 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1304 u90 90),(R (R Z5046 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2089,(R Z6809 u30 30),Z2089,Z2089⟩,⟨Z2834,(R (R Z7767 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z403 u88 88),Z4496,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5166 u78 78),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u43 Z2248 43),Z7069,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3076⟩,⟨⟨Z813,(R Z4761 u78 78),Z813,Z813⟩,⟨Z1771,Z5450,Z1771,Z1771⟩,⟨Z2476,Z7281,Z2476,Z2476⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1130 118),(R (R Z4962 u12 12) u76 76),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2021,(R Z6281 u16 16),Z2021,Z2021⟩,⟨Z2677,Z7554,Z2677,Z2677⟩⟩,⟨⟨Z277,(R (R Z4101 u12 12) u76 76),Z277,Z277⟩,⟨Z1362,(R Z5065 u78 78),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4596,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1578,(R Z5185 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2312 45),Z7160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z921,Z4810,Z921,Z921⟩,⟨(R u107 Z1828 107),Z5505,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R Z5014 u12 12) u76 76),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2051,(R Z6578 u30 30),Z2051,Z2051⟩,⟨(R u118 Z2764 118),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z328,(R Z4130 u78 78),Z328,Z328⟩,⟨Z1398,(R Z5093 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2210 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u26 Z2966 26)⟩,⟨⟨(R u45 Z622 45),Z4688,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1605,Z5248,Z1605,Z1605⟩,⟨Z2329,Z7192,Z2329,Z2329⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z988 u87 87),Z4899,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z5770,Z1875,Z1875⟩,⟨(R u113 Z2550 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3885,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1212 24),(R (R Z5030 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2067,(R Z6739 u30 30),Z2067,Z2067⟩,⟨(R u118 Z2783 118),(R Z7702 u30 30),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u24 Z365 24),Z4216,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1422,(R Z5149 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R Z7004 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z749 u16 16),(R (R Z4742 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1672 u88 88),Z5301,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u109 Z2363 109),(R Z7248 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3252⟩,⟨⟨(R u24 Z1007 24),(R (R Z4921 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1918 109),Z5818,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R Z7444 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1078,(R (R Z4947 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1982,(R Z6066 u30 30),Z1982,Z1982⟩,⟨Z2664,(R Z7492 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z256,(R (R Z4064 u12 12) u76 76),Z256,Z256⟩,⟨(R u26 Z1310 26),(R (R Z5050 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2093,Z6813,Z2093,Z2093⟩,⟨(R Z2838 u87 87),(R Z7771 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1560,(R Z5170 u78 78),Z1560,Z1560⟩,⟨(R u107 Z2271 107),Z7097,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3093⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4766 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1778,Z5476,Z1778,Z1778⟩,⟨(R Z2484 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1140 118),(R (R Z4992 u12 12) u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2032,Z6312,Z2032,Z2032⟩,⟨(R u49 Z2693 49),Z7580,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4106 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1382,(R Z5069 u78 78),Z1382,Z1382⟩,⟨Z2176,(R Z6885 u16 16),Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4612,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1582,(R Z5189 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z932,Z4845,Z932,Z932⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R Z7345 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3546⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R u23 Z1164 23),(R (R Z5018 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2055,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2055,Z2055⟩,⟨(R u118 Z2771 118),Z7613,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z335,(R Z4156 u78 78),Z335,Z335⟩,⟨Z1407,(R Z5098 u78 78),Z1407,Z1407⟩,⟨(R u43 Z2216 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2983⟩,⟨⟨(R u109 Z659 109),Z4704,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5253,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2333 45),(R Z7206 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u118 Z3202 118)⟩,⟨⟨Z993,(R (R (R Z4906 u12 12) u76 76) u78 78),Z993,Z993⟩,⟨Z1879,Z5775,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7402 u30 30),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z3980 u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1216 24),(R (R Z5034 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2077,(R (R Z6770 u16 16) u30 30),Z2077,Z2077⟩,⟨Z2787,(R (R Z7711 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z380,Z4276,Z380,Z380⟩,⟨Z1431,(R Z5153 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2235 107),Z7025,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z755,(R (R Z4746 u12 12) u76 76),Z755,Z755⟩,⟨(R (R Z1676 u88 88) u128 128),Z5307,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7256 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1018,(R (R Z4928 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u109 Z1931 109),Z5838,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,(R (R Z4933 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1956,Z5853,Z1956,Z1956⟩,⟨Z2645,(R Z7458 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1221 24),(R (R Z5039 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2082,Z6783,Z2082,Z2082⟩,⟨Z2815,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z388,Z4350,Z388,Z388⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5158 u78 78),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2240 107),(R Z7044 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z772,(R Z4751 u78 78),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5377,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7263 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z4954 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u118 Z1989 118),Z6206,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2669,Z7526,Z2669,Z2669⟩⟩,⟨⟨Z267,(R (R Z4083 u12 12) u76 76),Z267,Z267⟩,⟨(R u26 Z1321 26),(R (R Z5055 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2099,(R Z6848 u30 30),Z2099,Z2099⟩,⟨(R u24 Z2850 24),(R Z7779 u30 30),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5175 u78 78),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2299 45),(R Z7139 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4789,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z5487,Z1784,Z1784⟩,⟨(R u113 Z2506 113),(R Z7302 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R Z4997 u12 12) u76 76),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2043,Z6420,Z2043,Z2043⟩,⟨(R u113 Z2718 113),Z7589,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4112 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1389,(R Z5079 u78 78),Z1389,Z1389⟩,⟨Z2200,Z6909,Z2200,Z2200⟩,⟨(R u26 Z2950 26),(R (R Z7826 u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4640,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5205,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2322 109),(R Z7177 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨Z960,Z4865,Z960,Z960⟩,⟨Z1862,Z5756,Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3569⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3878,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z5023 u12 12) u76 76),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨Z2060,(R (R Z6628 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u118 Z2776 118),(R (R Z7632 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4170 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1412,(R Z5130 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2994 u90 90)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4732,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1625,Z5273,Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z7225,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1885,Z5783,Z1885,Z1885⟩,⟨Z2575,Z7415,Z2575,Z2575⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R (R Z4937 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1968 u54 54),Z5861,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2650,(R (R Z7467 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1296,(R (R Z5043 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2086,Z6796,Z2086,Z2086⟩,⟨Z2821,(R (R Z7758 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z397,Z4482,Z397,Z397⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5163 u78 78),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2244 43),(R Z7055 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z776,(R Z4758 u78 78),Z776,Z776⟩,⟨Z1754,Z5410,Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),Z7272,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,(R (R Z4959 u12 12) u76 76),Z1126,Z1126⟩,⟨Z2017,(R (R Z6260 u16 16) u30 30),Z2017,Z2017⟩,⟨Z2674,(R Z7532 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z272,(R (R Z4096 u12 12) u76 76),Z272,Z272⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5061 u78 78),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u118 Z2869 118),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4586,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u29 Z1575 29),(R Z5179 u78 78),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2309 45),Z7149,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4801,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),Z5496,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R Z7315 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R Z5001 u12 12) u76 76),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2048,(R Z6498 u30 30),Z2048,Z2048⟩,⟨(R u113 Z2726 113),(R Z7599 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4120 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1394,(R Z5086 u78 78),Z1394,Z1394⟩,⟨Z2204,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2204,Z2204⟩,⟨(R u26 Z2961 26),(R (R Z7842 u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u107 Z558 107),Z4674,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1591,Z5218,Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R Z7186 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R (R Z3182 u30 30) u54 54) u64 64)⟩,⟨⟨(R Z984 u87 87),Z4884,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,Z5765,Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R Z5027 u12 12) u76 76),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2064,(R Z6722 u30 30),Z2064,Z2064⟩,⟨(R u118 Z2780 118),Z7695,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4184 u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1417 26),(R Z5136 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2227 107),(R Z7001 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R Z746 u16 16),(R (R Z4736 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,Z5295,Z1654,Z1654⟩,⟨(R u109 Z2358 109),Z7240,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3237⟩,⟨⟨Z1004,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1004,Z1004⟩,⟨Z1889,Z5795,Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z7436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R (R Z4944 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u118 Z1975 118),Z5992,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2661,(R (R Z7488 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4058 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5047 u12 12) u76 76),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2090,Z6810,Z2090,Z2090⟩,⟨(R Z2835 u87 87),(R (R Z7768 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z404 u88 88),Z4502,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5167 u78 78),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u43 Z2250 43),(R Z7073 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z823,(R Z4763 u78 78),Z823,Z823⟩,⟨Z1772,Z5453,Z1772,Z1772⟩,⟨Z2479,(R (R Z7282 u64 64) u128 128),Z2479,Z2479⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1131 118),(R (R Z4963 u12 12) u76 76),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2022,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2022,Z2022⟩,⟨Z2678,(R (R Z7556 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z285,(R (R Z4102 u12 12) u76 76),Z285,Z285⟩,⟨Z1365,(R Z5066 u78 78),Z1365,Z1365⟩,⟨Z2155,(R (R Z6873 u64 64) u128 128),Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4600,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1579,(R Z5186 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2313 109),Z7161,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z922,Z4812,Z922,Z922⟩,⟨Z1833,Z5507,Z1833,Z1833⟩,⟨(R u113 Z2514 113),(R Z7329 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1160 23),(R (R Z5015 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2052,(R Z6582 u30 30),Z2052,Z2052⟩,⟨(R u118 Z2768 118),Z7610,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z330,(R Z4142 u78 78),Z330,Z330⟩,⟨Z1399,(R Z5094 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z6960,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2973⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4692,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1608,Z5249,Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R Z7193 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3191⟩,⟨⟨Z989,Z4900,Z989,Z989⟩,⟨Z1876,Z5771,Z1876,Z1876⟩,⟨(R u113 Z2551 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3593⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3886,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1213 24),(R (R Z5031 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2068,Z6745,Z2068,Z2068⟩,⟨(R u118 Z2784 118),(R Z7703 u30 30),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z366,Z4220,Z366,Z366⟩,⟨(R u26 Z1424 26),(R Z5150 u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2232 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z750,(R (R Z4743 u12 12) u76 76),Z750,Z750⟩,⟨(R (R Z1673 u88 88) u128 128),Z5302,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R Z2381 u78 78),Z7249,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3255⟩,⟨⟨(R u24 Z1008 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1924 109),Z5819,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),Z7445,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4948 u12 12) u76 76),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u118 Z1983 118),(R Z6068 u30 30),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2665,(R (R Z7500 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z261,(R (R Z4074 u12 12) u76 76),Z261,Z261⟩,⟨(R u26 Z1311 26),(R (R Z5051 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2094,Z6815,Z2094,Z2094⟩,⟨(R Z2839 u87 87),(R Z7773 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4558,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5171 u78 78),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u107 Z2273 107),(R Z7098 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3094⟩,⟨⟨(R Z827 u78 78),(R Z4767 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1779,Z5480,Z1779,Z1779⟩,⟨(R Z2485 u128 128),(R Z7293 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1141 118),(R (R Z4993 u12 12) u76 76),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2034,(R Z6316 u30 30),Z2034,Z2034⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7585,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4108 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R Z5070 u78 78),Z1383,Z1383⟩,⟨Z2177,(R Z6892 u30 30),Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z528 43),Z4616,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5190 u78 78),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2317 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z933 u90 90),Z4859,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,Z5669,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u23 Z1167 23),(R (R Z5019 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2056,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2056,Z2056⟩,⟨(R u118 Z2772 118),Z7618,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4158 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1408,(R Z5099 u78 78),Z1408,Z1408⟩,⟨(R u43 Z2217 43),Z6982,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2984⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4708,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1621 u93 93),Z5256,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2334 45),(R (R Z7214 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3203⟩,⟨⟨(R u24 Z994 24),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1880,Z5777,Z1880,Z1880⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7406,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3614⟩⟩,⟨⟨⟨Z194,Z3984,Z194,Z194⟩,⟨(R u24 Z1217 24),(R (R Z5035 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2078,(R Z6774 u16 16),Z2078,Z2078⟩,⟨Z2795,(R (R Z7726 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z381,Z4294,Z381,Z381⟩,⟨Z1444,(R Z5154 u78 78),Z1444,Z1444⟩,⟨(R u107 Z2236 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z756,(R (R Z4747 u12 12) u76 76),Z756,Z756⟩,⟨(R (R Z1677 u88 88) u128 128),Z5310,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7257 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1019,(R (R Z4929 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1939,Z5839,Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z7453 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R (R Z4934 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1964 u54 54),Z5856,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2646,(R Z7459 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1227 24),(R (R Z5040 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2083,(R Z6784 u30 30),Z2083,Z2083⟩,⟨Z2816,Z7741,Z2816,Z2816⟩⟩,⟨⟨Z390,Z4356,Z390,Z390⟩,⟨(R Z1461 u90 90),(R Z5160 u78 78),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2241 107),Z7051,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z773,(R Z4752 u78 78),Z773,Z773⟩,⟨Z1731,Z5378,Z1731,Z1731⟩,⟨Z2435,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2435,Z2435⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1096 24),(R (R Z4956 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1991,(R (R Z6230 u64 64) u128 128),Z1991,Z1991⟩,⟨Z2671,Z7529,Z2671,Z2671⟩⟩,⟨⟨Z268,(R (R Z4084 u12 12) u76 76),Z268,Z268⟩,⟨(R u26 Z1322 26),(R (R Z5056 u12 12) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2100,(R Z6849 u30 30),Z2100,Z2100⟩,⟨(R u24 Z2859 24),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u26 Z476 26),Z4576,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1572,(R Z5176 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z7142 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4790,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),Z5489,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R (R Z4998 u12 12) u76 76),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2044,Z6440,Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z7595,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R (R Z4114 u12 12) u76 76),Z300,Z300⟩,⟨Z1390,(R Z5080 u78 78),Z1390,Z1390⟩,⟨Z2201,(R (R Z6916 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u26 Z2956 26),Z7834,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z554 107),Z4644,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1588 29),Z5210,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2323 109),(R Z7178 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z970,Z4876,Z970,Z970⟩,⟨Z1863,Z5757,Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3570⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3879,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z5024 u12 12) u76 76),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨Z2061,(R (R Z6669 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u118 Z2777 118),(R Z7688 u30 30),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4172 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1413,(R Z5132 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R Z6992 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2995 u90 90)⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u24 Z1630 24),Z5276,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 Z2339 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1886,Z5784,Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1969 u54 54),Z5862,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2651,(R (R Z7478 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5044 u12 12) u76 76),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2087,Z6801,Z2087,Z2087⟩,⟨Z2827,Z7761,Z2827,Z2827⟩⟩,⟨⟨(R Z400 u88 88),Z4484,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u29 Z1477 29),(R Z5164 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2245 43),(R Z7065 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z811,(R Z4759 u78 78),Z811,Z811⟩,⟨Z1768,Z5446,Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),Z7276,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R (R Z4960 u12 12) u76 76),Z1127,Z1127⟩,⟨Z2018,(R Z6270 u16 16),Z2018,Z2018⟩,⟨Z2675,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z273,(R (R Z4098 u12 12) u76 76),Z273,Z273⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5063 u78 78),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6860,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4588,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1576 29),(R Z5182 u78 78),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2310 45),(R (R Z7151 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u26 Z894 26),Z4806,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1819 107),Z5500,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R Z7317 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R Z5012 u12 12) u76 76),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2049,Z6552,Z2049,Z2049⟩,⟨(R u118 Z2762 118),(R Z7600 u30 30),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4124 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1395,(R Z5087 u78 78),Z1395,Z1395⟩,⟨Z2205,Z6935,Z2205,Z2205⟩,⟨(R u26 Z2962 26),(R (R Z7847 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z559 u76 76),Z4676,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u23 Z1592 23),Z5219,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2327 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3183 u30 30) u54 54)⟩,⟨⟨(R Z985 u87 87),Z4885,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,Z5766,Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z7383 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3578⟩⟩,⟨⟨⟨Z180,Z3883,Z180,Z180⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z5028 u12 12) u76 76),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z2065,(R (R Z6730 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u118 Z2781 118),(R (R Z7696 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4188 u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1418,(R Z5137 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2228 107),(R Z7002 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨(R Z747 u16 16),(R (R Z4739 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1657,Z5296,Z1657,Z1657⟩,⟨(R u109 Z2360 109),Z7246,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3248⟩,⟨⟨Z1005,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1005,Z1005⟩,⟨Z1890,Z5802,Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z7442,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z4945 u12 12) u76 76),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u118 Z1979 118),(R Z5994 u30 30),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2662,Z7490,Z2662,Z2662⟩⟩,⟨⟨Z244,(R (R Z4060 u12 12) u76 76),Z244,Z244⟩,⟨(R Z1306 u93 93),(R (R Z5048 u12 12) u76 76),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2091,Z6811,Z2091,Z2091⟩,⟨(R Z2836 u87 87),(R Z7769 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z405 u88 88),Z4504,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5168 u78 78),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u107 Z2269 107),Z7089,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4764 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1774,Z5473,Z1774,Z1774⟩,⟨(R Z2482 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z4964 u12 12) u76 76),Z1138,Z1138⟩,⟨Z2025,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2025,Z2025⟩,⟨Z2679,(R (R Z7560 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z286,(R (R Z4103 u12 12) u76 76),Z286,Z286⟩,⟨Z1371,(R Z5067 u78 78),Z1371,Z1371⟩,⟨Z2173,(R (R Z6877 u64 64) u128 128),Z2173,Z2173⟩,⟨(R u113 Z2924 113),Z7805,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4604,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u23 Z1580 23),(R Z5187 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2314 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z930 u90 90),Z4839,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,Z5663,Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1161 23),(R (R Z5016 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2053,(R Z6594 u30 30),Z2053,Z2053⟩,⟨(R u118 Z2769 118),(R (R Z7611 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z331,(R Z4144 u78 78),Z331,Z331⟩,⟨Z1403,(R Z5095 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2213 43),(R Z6962 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2975⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4696,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1617,Z5250,Z1617,Z1617⟩,⟨(R u45 Z2331 45),Z7200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u24 Z990 24),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1877,Z5773,Z1877,Z1877⟩,⟨(R u113 Z2552 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z3976 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1214 24),(R (R Z5032 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2069,(R (R Z6747 u64 64) u128 128),Z2069,Z2069⟩,⟨(R u118 Z2785 118),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4224,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1426 26),(R Z5151 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2233 107),Z7014,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z752,(R (R Z4744 u12 12) u76 76),Z752,Z752⟩,⟨(R Z1674 u128 128),Z5303,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7252,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1009,(R (R Z4925 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u109 Z1925 109),Z5828,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z7448,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),(R (R Z4949 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u118 Z1985 118),Z6160,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2666,Z7512,Z2666,Z2666⟩⟩,⟨⟨Z262,(R (R Z4076 u12 12) u76 76),Z262,Z262⟩,⟨(R u26 Z1315 26),(R (R Z5052 u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2095,Z6843,Z2095,Z2095⟩,⟨Z2840,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4560,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R Z5172 u78 78),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u107 Z2274 107),Z7101,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3098⟩,⟨⟨(R Z828 u76 76),Z4768,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1780,Z5481,Z1780,Z1780⟩,⟨(R Z2486 u128 128),(R Z7294 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z4994 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,Z6332,Z2035,Z2035⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7586,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z296,(R (R Z4109 u12 12) u76 76),Z296,Z296⟩,⟨Z1385,(R Z5071 u78 78),Z1385,Z1385⟩,⟨Z2178,Z6895,Z2178,Z2178⟩,⟨Z2942,(R (R Z7817 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z530 43),Z4620,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1584 29),(R Z5191 u78 78),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2319 109),(R Z7173 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z934 u90 90),Z4860,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,Z5677,Z1856,Z1856⟩,⟨(R u113 Z2519 113),(R Z7357 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3550⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z5020 u12 12) u76 76),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2057,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2057,Z2057⟩,⟨(R u118 Z2773 118),Z7620,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z348,(R Z4160 u78 78),Z348,Z348⟩,⟨Z1409,(R Z5101 u78 78),Z1409,Z1409⟩,⟨(R u43 Z2218 43),(R Z6983 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2986⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4712,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5257,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 Z2335 45),Z7216,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u118 Z3204 118)⟩,⟨⟨(R u24 Z995 24),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1882,Z5779,Z1882,Z1882⟩,⟨(R u113 Z2556 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1218 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2079,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2079,Z2079⟩,⟨(R u23 Z2796 23),(R (R Z7731 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z383,Z4296,Z383,Z383⟩,⟨Z1446,(R Z5155 u78 78),Z1446,Z1446⟩,⟨(R u107 Z2237 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z758,(R (R Z4748 u12 12) u76 76),Z758,Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5311,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7258 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3263⟩,⟨⟨Z1023,(R (R Z4930 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1943,Z5842,Z1943,Z1943⟩,⟨Z2626,(R Z7454 u30 30),Z2626,Z2626⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z4935 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1965,Z5858,Z1965,Z1965⟩,⟨Z2647,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5041 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2084,Z6788,Z2084,Z2084⟩,⟨Z2818,Z7746,Z2818,Z2818⟩⟩,⟨⟨Z392,Z4366,Z392,Z392⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5161 u78 78),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2242,(R (R Z7052 u64 64) u128 128),Z2242,Z2242⟩,Z3052⟩,⟨⟨Z774,(R Z4753 u78 78),Z774,Z774⟩,⟨Z1742,Z5379,Z1742,Z1742⟩,⟨(R Z2456 u64 64),Z7270,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1098 24),(R (R Z4957 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1996,(R (R Z6232 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2672,(R (R Z7530 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z269,(R (R Z4088 u12 12) u76 76),Z269,Z269⟩,⟨(R u26 Z1323 26),(R Z5057 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2101,(R Z6850 u30 30),Z2101,Z2101⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z7782 u30 30),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z477,Z4580,Z477,Z477⟩,⟨(R u29 Z1573 29),(R Z5177 u78 78),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4792,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),Z5490,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2508 113),(R Z7307 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z4999 u12 12) u76 76),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2046,(R (R Z6446 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4116 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1391,(R Z5083 u78 78),Z1391,Z1391⟩,⟨Z2202,(R Z6917 u16 16),Z2202,Z2202⟩,⟨Z2958,(R (R Z7836 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z556 107),Z4648,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1589 23),Z5213,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2324 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R (R Z3180 u30 30) u54 54) u64 64)⟩,⟨⟨Z971,Z4878,Z971,Z971⟩,⟨Z1864,Z5763,Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R Z7377 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3572⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z5025 u12 12) u76 76),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2062,Z6713,Z2062,Z2062⟩,⟨(R u118 Z2778 118),Z7689,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z353,(R Z4176 u78 78),Z353,Z353⟩,⟨(R u26 Z1414 26),(R Z5133 u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2225 43),Z6993,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4734 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5282,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z7238,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1887,Z5785,Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z7434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),(R (R Z4942 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1970,(R (R Z5950 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2659,(R (R Z7482 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4054 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5045 u12 12) u76 76),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2088,(R (R Z6805 u64 64) u128 128),Z2088,Z2088⟩,⟨Z2830,(R (R Z7762 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z402 u88 88),Z4494,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5165 u78 78),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u43 Z2247 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z812,(R Z4760 u78 78),Z812,Z812⟩,⟨Z1770,Z5449,Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7277 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u118 Z1128 118),(R (R Z4961 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2020,(R Z6272 u16 16),Z2020,Z2020⟩,⟨Z2676,(R (R Z7545 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z276,(R (R Z4100 u12 12) u76 76),Z276,Z276⟩,⟨Z1360,(R Z5064 u78 78),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6861,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u118 Z2878 118),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4592,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u23 Z1577 23),(R Z5184 u78 78),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2311 45),Z7155,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z906,Z4809,Z906,Z906⟩,⟨(R u107 Z1827 107),Z5503,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z5013 u12 12) u76 76),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2050,(R Z6574 u30 30),Z2050,Z2050⟩,⟨(R u118 Z2763 118),(R Z7602 u30 30),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4126 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1397,(R Z5090 u78 78),Z1397,Z1397⟩,⟨Z2206,(R Z6937 u30 30),Z2206,Z2206⟩,⟨(R u26 Z2965 26),(R (R Z7848 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨Z1604,Z5221,Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z7191,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R (R Z3184 u30 30) u54 54) u64 64)⟩,⟨⟨Z986,Z4894,Z986,Z986⟩,⟨Z1874,Z5769,Z1874,Z1874⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3589⟩⟩,⟨⟨⟨Z186,Z3884,Z186,Z186⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z5029 u12 12) u76 76),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2066,(R Z6732 u16 16),Z2066,Z2066⟩,⟨(R u118 Z2782 118),(R Z7697 u30 30),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u24 Z363 24),Z4194,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1420,(R Z5148 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R Z7003 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z748 u16 16),(R (R Z4741 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1663,Z5300,Z1663,Z1663⟩,⟨(R u109 Z2361 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3250⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z1892 45),Z5816,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z4946 u12 12) u76 76),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u118 Z1981 118),Z6012,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2663,Z7491,Z2663,Z2663⟩⟩,⟨⟨Z247,(R (R Z4062 u12 12) u76 76),Z247,Z247⟩,⟨(R u26 Z1309 26),(R (R Z5049 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2092,Z6812,Z2092,Z2092⟩,⟨(R Z2837 u87 87),(R Z7770 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z406,Z4554,Z406,Z406⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5169 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u107 Z2270 107),Z7092,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3080⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4765 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1775,Z5474,Z1775,Z1775⟩,⟨Z2483,(R (R Z7291 u64 64) u128 128),Z2483,Z2483⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 Z1139 118),(R (R Z4965 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2029,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2029,Z2029⟩,⟨Z2680,Z7578,Z2680,Z2680⟩⟩,⟨⟨Z289,(R (R Z4104 u12 12) u76 76),Z289,Z289⟩,⟨Z1381,(R Z5068 u78 78),Z1381,Z1381⟩,⟨Z2175,(R (R Z6882 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨(R u23 Z1581 23),(R Z5188 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2315 109),Z7164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z931 u90 90),Z4844,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1849,Z5665,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1163 23),(R (R Z5017 u12 12) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2054,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2054,Z2054⟩,⟨(R u118 Z2770 118),Z7612,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z333,(R Z4152 u78 78),Z333,Z333⟩,⟨Z1404,(R Z5096 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2214 43),Z6969,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2978⟩,⟨⟨(R u109 Z657 109),Z4700,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5251,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u118 Z3201 118)⟩,⟨⟨Z992,(R (R (R Z4905 u12 12) u76 76) u78 78),Z992,Z992⟩,⟨Z1878,Z5774,Z1878,Z1878⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7401,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3596⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z3978 u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1215 24),(R (R Z5033 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2076,(R Z6769 u16 16),Z2076,Z2076⟩,⟨(R u118 Z2786 118),Z7710,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u24 Z372 24),Z4274,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1428 26),(R Z5152 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2234 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z753,(R (R Z4745 u12 12) u76 76),Z753,Z753⟩,⟨(R (R Z1675 u88 88) u128 128),Z5306,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7255,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1017,(R (R Z4927 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u109 Z1930 109),Z5830,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z7451,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1093 u93 93),(R (R Z4950 u12 12) u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u118 Z1986 118),(R Z6198 u30 30),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2667,Z7514,Z2667,Z2667⟩⟩,⟨⟨Z263,(R (R Z4081 u12 12) u76 76),Z263,Z263⟩,⟨(R u26 Z1316 26),(R (R Z5053 u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2096,Z6846,Z2096,Z2096⟩,⟨Z2846,(R Z7776 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5173 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u107 Z2276 107),Z7104,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4774,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1781,Z5483,Z1781,Z1781⟩,⟨(R u49 Z2490 49),(R Z7297 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R Z4995 u12 12) u76 76),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2038,Z6372,Z2038,Z2038⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7587 u64 64) u128 128),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4110 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1387,(R Z5072 u78 78),Z1387,Z1387⟩,⟨Z2180,(R (R Z6900 u64 64) u128 128),Z2180,Z2180⟩,⟨Z2946,Z7821,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z531 43),Z4624,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1585 29),(R Z5192 u78 78),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2320 109),(R Z7174 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u23 Z941 23),Z4861,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3563⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R Z5021 u12 12) u76 76),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2058,Z6620,Z2058,Z2058⟩,⟨(R u118 Z2774 118),(R (R Z7622 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4166 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1410,(R Z5128 u78 78),Z1410,Z1410⟩,⟨(R u43 Z2221 43),Z6984,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2989⟩,⟨⟨(R Z693 u16 16),Z4716,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1623 u87 87),Z5270,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2336 45),Z7217,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u24 Z996 24),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1883,Z5780,Z1883,Z1883⟩,⟨(R u113 Z2557 113),Z7412,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4004,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1219 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2080,Z6779,Z2080,Z2080⟩,⟨(R u23 Z2797 23),(R (R Z7732 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z384,Z4322,Z384,Z384⟩,⟨Z1448,(R Z5156 u78 78),Z1448,Z1448⟩,⟨(R u107 Z2238 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z762,(R (R Z4749 u12 12) u76 76),Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5374,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7259 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3317⟩,⟨⟨Z1024,(R (R Z4931 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1947,Z5843,Z1947,Z1947⟩,⟨Z2628,(R Z7455 u30 30),Z2628,Z2628⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37481 ok37481)
