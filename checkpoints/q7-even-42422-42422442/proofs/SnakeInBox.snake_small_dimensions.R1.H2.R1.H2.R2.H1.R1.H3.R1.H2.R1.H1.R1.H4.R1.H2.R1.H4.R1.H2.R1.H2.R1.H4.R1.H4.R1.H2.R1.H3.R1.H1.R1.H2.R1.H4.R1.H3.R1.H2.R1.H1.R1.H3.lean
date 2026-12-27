import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s24021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086916684) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 9150666026733141884986) (lf 130303739125901) (lf 130303739125901)) (node (lf 942163) (lf 1153029267752779812) (lf 942163) (lf 942163)) (lf 1711436586065690684)) (node (node (lf 9740205143286557491204) (lf 102266124582942) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107957927) (lf 936845488643506184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 936853188714676284) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 1237015) (lf 900819992575541302) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465914) (lf 1071944681774759950) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7449976939) (lf 3539297)) (node (node (lf 160535408844834) (lf 13825065036) (lf 160535408844834) (lf 160535408844834)) (node (lf 1630279) (lf 114361021759536) (lf 1630279) (lf 1630279)) (lf 141303419314385) (lf 13087637534))) (node (node (node (lf 1597575) (lf 83569326407704) (lf 1597575) (lf 1597575)) (node (lf 7583834161) (lf 6443139148) (lf 7583834161) (lf 7583834161)) (node (lf 1777815) (lf 140751448358950) (lf 1777815) (lf 1777815)) (lf 3187075)) (node (node (lf 93468018966667) (lf 16643981342) (lf 93468018966667) (lf 93468018966667)) (node (lf 66524816023607) (lf 140751448113160) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778560549) (lf 1062963874020294718) (lf 6778560549) (lf 6778560549)) (lf 3211577)) (node (node (lf 31337759285257) (lf 109962706190408) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148511) (lf 8707718964792682594318) (lf 34638576148511) (lf 34638576148511)) (lf 13429734148749317144652) (lf 3342701)) (node (node (lf 12282290311) (lf 16643981408) (lf 12282290311) (lf 12282290311)) (node (lf 12101532535098123534344) (lf 855787294031331388) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 66528306159701) (lf 13087244318))) (node (node (node (lf 4630814725) (lf 113259898847256) (lf 4630814725) (lf 4630814725)) (node (lf 16308986035) (lf 114360215822372) (lf 16308986035) (lf 16308986035)) (node (lf 16711885001) (lf 936846590839504944) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 13825597574) (lf 1116994970222805022) (lf 13825597574) (lf 13825597574)) (node (lf 1581241) (lf 7010501415318493364236) (lf 1581241) (lf 1581241)) (node (lf 7449927719) (lf 1153052362060709992) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 7969822186296669536392) (lf 109963377180726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691421857) (lf 936838892378947604) (lf 106115691421857) (lf 106115691421857)) (lf 1648378493627318350) (lf 3228021)) (node (node (lf 12416491657) (lf 100061195894838) (lf 12416491657) (lf 12416491657)) (node (lf 8560262142083443769480) (lf 130855843659886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8121147447) (lf 12483584058))) (node (node (node (lf 2617434119) (lf 864774696976515096) (lf 2617434119) (lf 2617434119)) (node (lf 16443220133) (lf 747685508200841224) (lf 16443220133) (lf 16443220133)) (node (lf 23623114846) (lf 8707718984583891894322) (lf 23623114846) (lf 23623114846)) (lf 3522841)) (node (node (lf 12013707411) (lf 8322187294) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232299) (lf 936856484028383244) (lf 67624059232299) (lf 67624059232299)) (lf 13282196226605860044900) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 12483264570) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 114360350670886) (lf 614467) (lf 614467)) (lf 1657386792527921200) (lf 3506557)) (node (node (lf 10994736881380117200906) (lf 927843783054819386) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322848423038629232654) (lf 936845490522554404) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 141303956283625) (lf 107214598307894)))) (node (node (node (node (lf 548871) (lf 10939531348) (lf 548871) (lf 548871)) (node (lf 103915728511117) (lf 9150485886046581620800) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544182333624451366932) (lf 1153051257985663012) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17248936127)) (node (node (lf 110511187370117) (lf 11543511070) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015642841239) (lf 936849886690082824) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990819) (lf 8707746011679214305340) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 2080563219) (lf 100067101638710) (lf 2080563219) (lf 2080563219)) (node (lf 106115557187757) (lf 936838891976294414) (lf 106115557187757) (lf 106115557187757)) (lf 16040960235) (lf 3260771)) (node (node (lf 1417381) (lf 16643981388) (lf 1417381) (lf 1417381)) (node (lf 98531217785703672605851654) (lf 140749300826160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9445818464107210014896) (lf 102258473984030))) (node (node (node (lf 1597587) (lf 819749700382408728) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 113258019848270) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254427353238) (lf 1153019372550635562) (lf 135254427353238) (lf 135254427353238)) (lf 3252619)) (node (node (lf 1207006482449645572) (lf 900819985864507422) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1405189058732695606) (lf 720654015100207116) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15638241445) (lf 1044949475913433156) (lf 15638241445) (lf 15638241445)) (lf 3178813)) (node (node (lf 84628054252196339615170568) (lf 11543511116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575607) (lf 1062963870799069198) (lf 12953575607) (lf 12953575607)) (lf 131957302051044) (lf 3342703)) (node (node (lf 12416508069) (lf 16644014200) (lf 12416508069) (lf 12416508069)) (node (lf 128107132035271) (lf 1062952876890751036) (lf 128107132035271) (lf 128107132035271)) (lf 66528306045013) (lf 100067101294627))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (node (lf 12416606357) (lf 114361960652862) (lf 12416606357) (lf 12416606357)) (node (lf 1007699) (lf 8707709976285125509168) (lf 1007699) (lf 1007699)) (lf 3490065)) (node (node (lf 3288457225) (lf 927847081589604382) (lf 3288457225) (lf 3288457225)) (node (lf 2039993) (lf 7010510422517748121612) (lf 2039993) (lf 2039993)) (lf 15638257863) (lf 3211591)) (node (node (lf 2080595979) (lf 12214599734) (lf 2080595979) (lf 2080595979)) (node (lf 141300197744817) (lf 1153024868632461332) (lf 141300197744817) (lf 141300197744817)) (lf 16040943823) (lf 3375481)) (node (node (lf 15637881009) (lf 927841587118587958) (lf 15637881009) (lf 15637881009)) (node (lf 5167996939) (lf 1099005863165591656) (lf 5167996939) (lf 5167996939)) (lf 16577880247) (lf 1597516))) (node (node (node (lf 11208302727) (lf 83568521478168) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675520901268) (lf 114359947821064) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 942183) (lf 7010609525898806263864) (lf 942183) (lf 942183)) (lf 3473695)) (node (node (lf 46730922074131) (lf 136347764326430) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124557991190806554) (lf 1153049057351761932) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16712016103) (lf 3408215)) (node (node (lf 86441664369572064459407374) (lf 12885590080) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 792727003643379754) (lf 46734412161093) (lf 46734412161093)) (lf 132507192107185) (lf 94568939978776)) (node (node (lf 837764100167843978) (lf 1116994970222952506) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858267791) (lf 8781451909986754379812) (lf 114912858267791) (lf 114912858267791)) (lf 9445854497302812229816) (lf 102259682205754)))) (node (node (node (node (lf 1106053) (lf 13087244384) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1116998268757901376) (lf 130304812884133) (lf 130304812884133)) (node (lf 729111) (lf 936845490656772134) (lf 729111) (lf 729111)) (lf 140753999085758)) (node (node (lf 1138699) (lf 12214255646) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 936853185225015304) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852597349) (lf 140751448539196) (lf 7852597349) (lf 7852597349)) (lf 3162419)) (node (node (lf 10268893319) (lf 900822191598796858) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 1153018271159943182) (lf 12953559213) (lf 12953559213)) (lf 1941613) (lf 3211625)) (node (node (lf 11611185285) (lf 131955220676686) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 140749435043890) (lf 15503843527) (lf 15503843527)) (lf 7852679219) (lf 105557613084702))) (node (node (node (lf 1409359877) (lf 94568201322520) (lf 1409359877) (lf 1409359877)) (node (lf 11289668611578869858322) (lf 8322285652) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901717) (lf 1153024870108856362) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 1171471) (lf 1080963973643681822) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 738678309214519308) (lf 12416639129) (lf 12416639129)) (node (lf 16443547845) (lf 1062977069367787624) (lf 16443547845) (lf 16443547845)) (lf 3244351)) (node (node (lf 88520954929289) (lf 131952938975316) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356260921) (lf 1153051256509267982) (lf 35738356260921) (lf 35738356260921)) (lf 130307833233580) (lf 3482023)) (node (node (lf 11879637129) (lf 8855274924974350483510) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 1062953976402378814) (lf 114912455598217) (lf 114912455598217)) (lf 13724936101522781798484) (lf 107214867365946))) (node (node (node (lf 13221798021) (lf 819738701508034584) (lf 13221798021) (lf 13221798021)) (node (lf 12013838485) (lf 720652915320127496) (lf 12013838485) (lf 12013838485)) (node (lf 1007643) (lf 1044949474571255856) (lf 1007643) (lf 1007643)) (lf 3195157)) (node (node (lf 149536802717708) (lf 105561438289950) (lf 149536802717708) (lf 149536802717708)) (node (lf 16711622809) (lf 1153019370537369612) (lf 16711622809) (lf 16711622809)) (lf 15503777959) (lf 3424585)) (node (node (lf 10805747853) (lf 105565599039546) (lf 10805747853) (lf 10805747853)) (node (lf 141300197630113) (lf 792723705108496420) (lf 141300197630113) (lf 141300197630113)) (lf 62129856946281) (lf 3506553)) (node (node (lf 1044936280432230564) (lf 1080963973644025910) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 42336231399437) (lf 1099009161700474990) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 16644595832))) (node (node (node (lf 13355835527) (lf 927825091759816728) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930803) (lf 1098966279136378888) (lf 34638441930803) (lf 34638441930803)) (node (lf 1892581) (lf 9002866893062316474424) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 1243039678052057092) (lf 13423181896) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855787295844221098) (lf 738678309348737038) (lf 855787295844221098) (lf 855787295844221098)) (lf 16712016101) (lf 3539291)) (node (node (lf 319523) (lf 12885917760) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 855777398426681386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141303419363505) (lf 819738698689306648)) (node (node (lf 1053944578863022218) (lf 927843786141843514) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855844044942) (lf 8707709969688055742500) (lf 130855844044942) (lf 130855844044942)) (lf 8389615731) (lf 102265521143866)))) (node (node (node (node (lf 1597573) (lf 837753097467183128) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 109957605851208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 974871) (lf 936853187238281254) (lf 974871) (lf 974871)) (lf 17248952513)) (node (node (lf 5033517067) (lf 622622) (lf 5033517067) (lf 5033517067)) (node (lf 9076626847213796245654) (lf 1044949471886901256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315693637) (lf 1153051259596275772) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 819738705199775878) (lf 102266124894266) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 8707709957593427836942) (lf 1564735) (lf 1564735)) (lf 68727060930661) (lf 3178861)) (node (node (lf 1324114369164140578) (lf 16107044948) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57729259987013) (lf 114361558630456) (lf 57729259987013) (lf 57729259987013)) (lf 16577880243) (lf 13086916638))) (node (node (node (lf 2483134469) (lf 102264782405656) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 136347764326496) (lf 12550856883) (lf 12550856883)) (node (lf 6510288921) (lf 936856486041649194) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 9597698182) (lf 102259682131998) (lf 9597698182) (lf 9597698182)) (node (lf 136902151184567) (lf 855771899526365196) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 1099008065410072684) (lf 7449944167) (lf 7449944167)) (lf 3440961)) (node (node (lf 119309428072601) (lf 1117024660526923888) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047702584) (lf 792721505279934484) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13503521126143666995278) (lf 3424627)) (node (node (lf 15637733513) (lf 864791189650931766) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 1098986071956291652) (lf 128107132035209) (lf 128107132035209)) (lf 136355885498596) (lf 13087637600))) (node (node (node (lf 2617319431) (lf 837753100017549336) (lf 2617319431) (lf 2617319431)) (node (lf 12416491669) (lf 936826796945555464) (lf 12416491669) (lf 12416491669)) (node (lf 778271) (lf 140751448440880) (lf 778271) (lf 778271)) (lf 3375385)) (node (node (lf 1543675923) (lf 8322121758) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 1153024868095590412) (lf 33539064487979) (lf 33539064487979)) (lf 62129454243913) (lf 3391821)) (node (node (lf 1548449) (lf 12482936890) (lf 1548449) (lf 1548449)) (node (lf 9445602263833815416992) (lf 1062939682751217700) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1657386792662171752) (lf 3375485)) (node (node (lf 1044936280432214152) (lf 7379562422871689527354) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1495254455082893324) (lf 7010528450110397169700) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 13872496543863466033208) (lf 878304194132918326))) (node (node (node (lf 1122313) (lf 1116976278525345816) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 8707601867903835865096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 1153049060304551992) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 1220755) (lf 16107536496) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 855771899660582926) (lf 1548349) (lf 1548349)) (lf 16175145161) (lf 3440993)) (node (node (lf 1368227) (lf 13422559304) (lf 1368227) (lf 1368227)) (node (lf 109964384813188) (lf 828759099197292592) (lf 109964384813188) (lf 109964384813188)) (lf 132507057856689) (lf 107212584943640)) (node (node (lf 130304007577771) (lf 102262903570490) (lf 130304007577771) (lf 130304007577771)) (node (lf 16107839694) (lf 8707718976887310499876) (lf 16107839694) (lf 16107839694)) (lf 8255266875) (lf 105561438289955))))) (node (node (node (node (node (lf 90117) (lf 13087014988) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 1080966173472718906) (lf 103915728511141) (lf 103915728511141)) (node (lf 679955) (lf 1062963872275464228) (lf 679955) (lf 679955)) (lf 1711436585663037500)) (node (node (lf 10268778631) (lf 109962706092062) (lf 10268778631) (lf 10268778631)) (node (lf 105015777091735) (lf 1153018270757289992) (lf 105015777091735) (lf 105015777091735)) (node (lf 1925315) (lf 8707718990081450033212) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 1677910035) (lf 100067101474870) (lf 1677910035) (lf 1677910035)) (node (lf 173731159187514) (lf 1098966279539032078) (lf 173731159187514) (lf 173731159187514)) (lf 7315742795) (lf 3162467)) (node (node (lf 1315106069256880132) (lf 688204) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302198343) (lf 1062946279820984368) (lf 5302198343) (lf 5302198343)) (lf 141303419314353) (lf 1597470))) (node (node (node (lf 1204363) (lf 1080947480969068568) (lf 1204363) (lf 1204363)) (node (lf 167133284139057) (lf 131948912214092) (lf 167133284139057) (lf 167133284139057)) (node (lf 2023623) (lf 936845490925207594) (lf 2023623) (lf 2023623)) (lf 3195139)) (node (node (lf 1155085) (lf 1015838) (lf 1155085) (lf 1155085)) (node (lf 66524279136281) (lf 1153049057083326472) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906709733) (lf 1153049060707205182) (lf 15906709733) (lf 15906709733)) (lf 3277113)) (node (node (lf 10330428896601853558792) (lf 109962706288712) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1432179870104240182) (lf 1153025967741452302) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 13429788191944845590604) (lf 3162479)) (node (node (lf 15503646887) (lf 1015904) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123517960) (lf 882808891795603516) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 68727329415253) (lf 1409059))) (node (node (node (lf 9463472261) (lf 10201235480) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273685835922) (lf 114361021128752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564270233) (lf 9002839867066505691184) (lf 14564270233) (lf 14564270233)) (lf 3375377)) (node (node (lf 113259295359110) (lf 102262903357470) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953526425) (lf 7231862344203410636812) (lf 12953526425) (lf 12953526425)) (node (lf 6912794663) (lf 1153055660595642472) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 7969822190145161576584) (lf 12214435894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691389089) (lf 936842190913880084) (lf 106115691389089) (lf 106115691389089)) (lf 16175194347) (lf 3277173)) (node (node (lf 15637880997) (lf 100062001201206) (lf 15637880997) (lf 15637880997)) (node (lf 8560262142083443753096) (lf 134154378543220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2040055) (lf 13087752250))) (node (node (node (lf 4765048839) (lf 900803493995544600) (lf 4765048839) (lf 4765048839)) (node (lf 16443023509) (lf 792721504474628104) (lf 16443023509) (lf 16443023509)) (node (lf 843877) (lf 1153025970157371442) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 12013723795) (lf 131948912312350) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 1044949472155336716) (lf 34638576115755) (lf 34638576115755)) (lf 13282160193960349040712) (lf 3490133)) (node (node (lf 10551960982613777399830) (lf 109964048269376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 1062940782262845478) (lf 1614019) (lf 1614019)) (lf 132507192107241) (lf 3539325)) (node (node (lf 102815948431499) (lf 102260219150394) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339945998) (lf 9002803831672416895012) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141303956283577) (lf 107214598537270)))) (node (node (node (node (lf 155659) (lf 13087014996) (lf 155659) (lf 155659)) (node (lf 130304812916909) (lf 105559559340096) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308436063486623764) (lf 9003083054849314373668) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17181884654)) (node (node (lf 13490004101) (lf 131952938975262) (lf 13490004101) (lf 13490004101)) (node (lf 135802505322675) (lf 936852085713371144) (lf 135802505322675) (lf 135802505322675)) (node (lf 8929278100447367282850) (lf 1153029269363392572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801)) (node (node (lf 2080563207) (lf 1080963977670688822) (lf 2080563207) (lf 2080563207)) (node (lf 12953559227) (lf 1153011674090078222) (lf 12953559227) (lf 12953559227)) (lf 15906726059) (lf 3309923)) (node (node (lf 15369347237) (lf 1015884) (lf 15369347237) (lf 15369347237)) (node (lf 13893181639) (lf 846774597218435122) (lf 13893181639) (lf 13893181639)) (lf 8892402629997261095088) (lf 102259078152222))) (node (node (node (lf 7158066364012550996100) (lf 837764098891923480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817457) (lf 1080977167783559246) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 1153022671085568042) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 11610988683) (lf 100060658843678) (lf 11610988683) (lf 11610988683)) (node (lf 1405189058262908952) (lf 1152999579327774732) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16443613413) (lf 1062963874422947908) (lf 16443613413) (lf 16443613413)) (lf 3244349)) (node (node (lf 10330573028832560988168) (lf 136350985551948) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325111) (lf 1071971070053826574) (lf 12819325111) (lf 12819325111)) (lf 1080994218402152620) (lf 3375473)) (node (node (lf 11208532105) (lf 837769591349788726) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 1071960076145508412) (lf 114912455614601) (lf 114912455614601)) (lf 68727329300565) (lf 102266124582947))) (node (node (node (lf 11074117765) (lf 10201563160) (lf 11074117765) (lf 11074117765)) (node (lf 16443187379) (lf 129756331606099) (lf 16443187379) (lf 16443187379)) (node (lf 679963) (lf 1153024870511509552) (lf 679963) (lf 679963)) (lf 3522833)) (node (node (lf 3288440841) (lf 105558753935390) (lf 3288440841) (lf 3288440841)) (node (lf 16711622809) (lf 1153012773467504652) (lf 16711622809) (lf 16711622809)) (lf 15638257831) (lf 3293511)) (node (node (lf 3959676955) (lf 131953610063926) (lf 3959676955) (lf 3959676955)) (node (lf 141300197744801) (lf 936856484565254164) (lf 141300197744801) (lf 141300197744801)) (lf 16040911055) (lf 3408249)) (node (node (lf 15637815433) (lf 100062001266742) (lf 15637815433) (lf 15637815433)) (node (lf 7181295691) (lf 140753058922600) (lf 7181295691) (lf 7181295691)) (lf 2023655) (lf 13826023502))) (node (node (node (lf 13355786375) (lf 83569326784536) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675118133396) (lf 1044923083607834632) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 942187) (lf 936852088934596664) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 46730922074117) (lf 12215222326) (lf 46730922074117) (lf 46730922074117)) (node (lf 105016045559979) (lf 9003074034455920082956) (lf 105016045559979) (lf 105016045559979)) (lf 15638257865) (lf 3424599)) (node (node (lf 12953329817) (lf 12885688384) (lf 12953329817) (lf 12953329817)) (node (lf 42336097181701) (lf 801734202898137130) (lf 42336097181701) (lf 42336097181701)) (lf 132507192074449) (lf 94568201084952)) (node (node (lf 1053944578930204834) (lf 102262903504954) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405666967695) (lf 1153019372147982372) (lf 131405666967695) (lf 131405666967695)) (lf 9187586568371679461560) (lf 102260219002915)))) (node (node (node (node (lf 1138821) (lf 94568200781848) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 105561438453824) (lf 130303739076749) (lf 130303739076749)) (node (lf 679959) (lf 936852087726637094) (lf 679959) (lf 679959)) (lf 16510730430)) (node (node (lf 1006739467) (lf 12482723870) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 1153025967338799112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 8707908141265799938108) (lf 7047258181) (lf 7047258181)) (lf 3195187)) (node (node (lf 12282175639) (lf 102266124730426) (lf 12282175639) (lf 12282175639)) (node (lf 1581245) (lf 1153019370671587342) (lf 1581245) (lf 1581245)) (lf 68727060930667) (lf 3228009)) (node (node (lf 15369347237) (lf 136353267253326) (lf 15369347237) (lf 15369347237)) (node (lf 13893165191) (lf 846777895753318456) (lf 13893165191) (lf 13893165191)) (lf 111830139851395719213236274) (lf 107215269134366))) (node (node (node (lf 2483101701) (lf 1116987275789402136) (lf 2483101701) (lf 2483101701)) (node (lf 11289920815357227327522) (lf 131949717749844) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5973385241) (lf 936853187506716714) (lf 5973385241) (lf 5973385241)) (lf 3326211)) (node (node (lf 2080497675) (lf 1116992771199516702) (lf 2080497675) (lf 2080497675)) (node (lf 16711622839) (lf 747685508469276684) (lf 16711622839) (lf 16711622839)) (node (lf 16443547813) (lf 1071984268622545000) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 101715631349911) (lf 131952938975328) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356260913) (lf 1153052356020912142) (lf 35738356260913) (lf 35738356260913)) (lf 131957302001836) (lf 3506545)) (node (node (lf 15637815463) (lf 9150422830154240180278) (lf 15637815463) (lf 15637815463)) (node (lf 128107668906181) (lf 140750240350270) (lf 128107668906181) (lf 128107668906181)) (lf 13724936103172250566740) (lf 11543511075))) (node (node (node (lf 7231862348606289805445) (lf 819738703387082776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16443138213) (lf 936825697433911304) (lf 16443138213) (lf 16443138213)) (node (lf 12765696389844098957338) (lf 1062963873080770608) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3227925)) (node (node (lf 149536802717704) (lf 109957605818398) (lf 149536802717704) (lf 149536802717704)) (node (lf 1531963) (lf 1153022669072302092) (lf 1531963) (lf 1531963)) (lf 9076870068535266164902) (lf 3490121)) (node (node (lf 1319061) (lf 109963645616186) (lf 1319061) (lf 1319061)) (node (lf 7121298999747529801888) (lf 846766900637040676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856946225) (lf 3539321)) (node (node (lf 1044931881714614408) (lf 1116992771199860790) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 59928551661581) (lf 140753461575790) (lf 59928551661581) (lf 59928551661581)) (lf 66528306077753) (lf 1335420))) (node (node (node (lf 11208417415) (lf 927825094444171288) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 140748226887688) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 936856486981173304) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 1243039678253408260) (lf 1409100) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 104466222637234) (lf 792721504877281294) (lf 104466222637234) (lf 104466222637234)) (lf 15638241481) (lf 3318163)) (node (node (lf 352291) (lf 13422395464) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 114360619106346) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507191877809) (lf 878301993096364056)) (node (node (lf 97318390292645) (lf 102261024522298) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855776862350) (lf 8781496945983028166692) (lf 130855776862350) (lf 130855776862350)) (lf 8389615723) (lf 927847081589604387)))) (node (node (node (node (lf 1138823) (lf 864774695634059288) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 109957605916744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038938879508502) (lf 936856485773213734) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956250817)) (node (node (lf 9597722763) (lf 688158) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 1062963870396416008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693605) (lf 1153052359107919932) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 1253401) (lf 1080966176693944378) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 1153024868229808142) (lf 35738356244535) (lf 35738356244535)) (lf 62129722662989) (lf 3195245)) (node (node (lf 1324114368157466630) (lf 16643981396) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 1062950677867495480) (lf 57729259970569) (lf 57729259970569)) (lf 135256306770098) (lf 13087014942))) (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 103364831109180) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 1044949474168602666) (lf 8120901705) (lf 8120901705)) (lf 3178765)) (node (node (lf 113259295359110) (lf 102260219002910) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639129) (lf 114359947853836) (lf 12416639129) (lf 12416639129)) (node (lf 7047274567) (lf 140753327751276) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 6789122479188201341064) (lf 131952939073648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047702576) (lf 114359947919380) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1648379043718709350) (lf 3506547)) (node (node (lf 12416589989) (lf 9150449851752004452406) (lf 12416589989) (lf 12416589989)) (node (lf 7969930299079227113608) (lf 140750643003460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023543) (lf 131952938975267))) (node (node (node (lf 4764803079) (lf 8855274908481676066840) (lf 4764803079) (lf 4764803079)) (node (lf 16443187365) (lf 1152999579059339272) (lf 16443187365) (lf 16443187365)) (node (lf 193520556818520) (lf 1153051258790969392) (lf 193520556818520) (lf 193520556818520)) (lf 3408153)) (node (node (lf 3422724115) (lf 113258019799070) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487963) (lf 936853185493450764) (lf 33539064487963) (lf 33539064487963)) (lf 66528037642341) (lf 3490125)) (node (node (lf 12684796045) (lf 12483035194) (lf 12684796045) (lf 12684796045)) (node (lf 1597507) (lf 1098968479770247204) (lf 1597507) (lf 1597507)) (lf 13577312605488510992432) (lf 3391869)) (node (node (lf 1342104577679573002) (lf 8855301948771138011194) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1495254455082844172) (lf 936842191987621924) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 113643491687329514818043960) (lf 878307492667850806))) (node (node (node (lf 1677795335) (lf 1116976278525444120) (lf 1677795335) (lf 1677795335)) (node (lf 93696104703966975552176150) (lf 1153011673687425032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1925351) (lf 1153051259327840312) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 10268876933) (lf 16644407416) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 114359947870222) (lf 68723839311931) (lf 68723839311931)) (lf 16712016073) (lf 3473761)) (node (node (lf 1400995) (lf 131954818023496) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 846773497706807344) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 141303419347153) (lf 107212585041944)) (node (node (lf 103915460059301) (lf 1080966172667281466) (lf 103915460059301) (lf 103915460059301)) (node (lf 131955422773448) (lf 8781505953182282924068) (lf 131955422773448) (lf 131955422773448)) (lf 68727329366077) (lf 105561438314560))))) (node (node (node (node (node (lf 90119) (lf 136352529055820) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 1116994970491748410) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 140751448342564) (lf 64327135043605) (lf 64327135043605)) (lf 17249001711)) (node (node (lf 13490004103) (lf 113261241024542) (lf 13490004103) (lf 13490004103)) (node (lf 135802505339063) (lf 936846588155150344) (lf 135802505339063) (lf 135802505339063)) (node (lf 1925283) (lf 1153025970828460092) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 2080579607) (lf 927841590339813430) (lf 2080579607) (lf 2080579607)) (node (lf 173731159212093) (lf 140748226936846) (lf 173731159212093) (lf 173731159212093)) (lf 7315742763) (lf 3195235)) (node (node (lf 1315106069256880132) (lf 786508) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6912860231) (lf 1071953479075741744) (lf 6912860231) (lf 6912860231)) (lf 132506789224625) (lf 100066497314846))) (node (node (node (lf 1335435) (lf 83571205455896) (lf 1335435) (lf 1335435)) (node (lf 12953460909) (lf 131948912312396) (lf 12953460909) (lf 12953460909)) (node (lf 1630359) (lf 936846590436851754) (lf 1630359) (lf 1630359)) (lf 3219847)) (node (node (lf 5167489035) (lf 837769590141796382) (lf 5167489035) (lf 5167489035)) (node (lf 66524816023577) (lf 1153051256106614792) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443580645) (lf 1153051259730493502) (lf 16443580645) (lf 16443580645)) (lf 3326265)) (node (node (lf 10330573011789929414664) (lf 1080973873275338824) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405495) (lf 936856484162600974) (lf 106115691405495) (lf 106115691405495)) (lf 132507057873069) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 136355548954736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 114361827065916) (lf 114912455614661) (lf 114912455614661)) (lf 68727597867109) (lf 1409091))) (node (node (node (lf 10000343173) (lf 10201333784) (lf 10000343173) (lf 10000343173)) (node (lf 12685090995) (lf 140750105501756) (lf 12685090995) (lf 12685090995)) (node (lf 16711884953) (lf 1153022671488221232) (lf 16711884953) (lf 16711884953)) (lf 3408145)) (node (node (lf 1006739465) (lf 900825483422728222) (lf 1006739465) (lf 1006739465)) (node (lf 16711688377) (lf 936838891842076684) (lf 16711688377) (lf 16711688377)) (node (lf 16040927463) (lf 1153055660864077932) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 7969822190145161560200) (lf 113261912113206) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197744825) (lf 936845489448812564) (lf 141300197744825) (lf 141300197744825)) (lf 16175194343) (lf 3309941)) (node (node (lf 15637717129) (lf 1080963973643862070) (lf 15637717129) (lf 15637717129)) (node (lf 5302231115) (lf 17181573280) (lf 5302231115) (lf 5302231115)) (lf 16712130743) (lf 13087801408))) (node (node (node (lf 9597689991) (lf 900803496679899160) (lf 9597689991) (lf 9597689991)) (node (lf 846777896962130068) (lf 846764700003172360) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 876645) (lf 140751448457266) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 97866602414227) (lf 136347495694366) (lf 97866602414227) (lf 97866602414227)) (node (lf 94905178124558541550665754) (lf 1062963870664851468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13282196222757368004680) (lf 3539285)) (node (node (lf 10551960982613777399822) (lf 12885524544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1098969579281874982) (lf 1630403) (lf 1630403)) (lf 141303419363565) (lf 3383707)) (node (node (lf 129205167038635) (lf 102261024456762) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339913230) (lf 1153018272636338212) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9445854497302812360920) (lf 900822190994817082)))) (node (node (node (node (lf 548875) (lf 131954482479200) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 1116998268757835840) (lf 130304007577741) (lf 130304007577741)) (node (lf 729159) (lf 1153052357497307172) (lf 729159) (lf 729159)) (lf 17181884606)) (node (node (lf 13490135177) (lf 136350985551902) (lf 13490135177) (lf 13490135177)) (node (lf 100617327796375) (lf 8707709954294892953608) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 1044949475376562236) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 3691241495) (lf 1116992774689718326) (lf 3691241495) (lf 3691241495)) (node (lf 12685107373) (lf 7010510423617259749390) (lf 12685107373) (lf 12685107373)) (lf 16040943787) (lf 3342691)) (node (node (lf 1351813) (lf 13825114190) (lf 1351813) (lf 1351813)) (node (lf 15503794375) (lf 855781796473192498) (lf 15503794375) (lf 15503794375)) (lf 9445818463007429755056) (lf 107214866432030))) (node (node (node (lf 1089541) (lf 900814493675225112) (lf 1089541) (lf 1089541)) (node (lf 131954281685164) (lf 131948912312404) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510288981) (lf 936852087995072554) (lf 6510288981) (lf 6510288981)) (lf 3285391)) (node (node (lf 11610988677) (lf 100061195714590) (lf 11610988677) (lf 11610988677)) (node (lf 12953526455) (lf 6051198665889813790732) (lf 12953526455) (lf 12953526455)) (node (lf 15906676933) (lf 140751448604740) (lf 15906676933) (lf 15906676933)) (lf 3277117)) (node (node (lf 10330573028832560971784) (lf 1117005968829251662) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565935583414) (lf 140751448162318) (lf 105565935583414) (lf 105565935583414)) (lf 1080994218402152620) (lf 3408241)) (node (node (lf 15637733541) (lf 837769591886659638) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013061) (lf 140750106132540) (lf 119311039013061) (lf 119311039013061)) (lf 13724936103172250681444) (lf 102266125443130))) (node (node (node (lf 13221601413) (lf 819738700165857304) (lf 13221601413) (lf 13221601413)) (node (lf 12685041829) (lf 17181573203) (lf 12685041829) (lf 12685041829)) (node (lf 1007691) (lf 936856486444302384) (lf 1007691) (lf 1007691)) (lf 3522835)) (node (node (lf 149534520999944) (lf 105559559241758) (lf 149534520999944) (lf 149534520999944)) (node (lf 16711688377) (lf 936845488911941644) (lf 16711688377) (lf 16711688377)) (lf 16040911047) (lf 3342663)) (node (node (lf 3959644179) (lf 136351656640566) (lf 3959644179) (lf 3959644179)) (node (lf 141300197728433) (lf 1062963871201722388) (lf 141300197728433) (lf 141300197728433)) (lf 1080995317913796814) (lf 3424633)) (node (node (lf 15637880969) (lf 1080963973643927606) (lf 15637880969) (lf 15637880969)) (node (lf 99740291179273090748661770) (lf 1099008062188847212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023607) (lf 1597536))) (node (node (node (lf 10134610055) (lf 1080947480969445400) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675520786580) (lf 1062937482117349384) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 942147) (lf 8707709980683172020280) (lf 942147) (lf 942147)) (lf 3522847)) (node (node (lf 1243006692703223812) (lf 12483657786) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916399648939) (lf 1153051256375050252) (lf 103916399648939) (lf 103916399648939)) (lf 136905372803301) (lf 3359067)) (node (node (lf 12886220952) (lf 131954281152576) (lf 12886220952) (lf 12886220952)) (node (lf 55531042086981) (lf 828755800662409258) (lf 55531042086981) (lf 55531042086981)) (lf 132507192074417) (lf 107213927677976)) (node (node (lf 1053936882281627786) (lf 927843783457488954) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130855844044998) (lf 7010609514903689986084) (lf 130855844044998) (lf 130855844044998)) (lf 9445854497302006923448) (lf 107214866645050)))) (node (node (node (node (lf 1204357) (lf 10200793112) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1116998268757999680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 974919) (lf 8707709970787567370278) (lf 974919) (lf 974919)) (lf 17249018097)) (node (node (lf 2885787659) (lf 12885426206) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 936856483759947784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 1153049060572987452) (lf 7047258149) (lf 7047258149)) (lf 3227955)) (node (node (lf 12282159251) (lf 927843789363068986) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 1153022669206519822) (lf 12953559213) (lf 12953559213)) (lf 62129722712141) (lf 3309929)) (node (node (lf 1368103) (lf 13825441870) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 855785095008075832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577896691) (lf 109964249595934))) (node (node (node (lf 4630585349) (lf 94568201551896) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158002606098) (lf 136347764326484) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288969) (lf 8707718980185845383210) (lf 6510288969) (lf 6510288969)) (lf 3350935)) (node (node (lf 2080497671) (lf 100063880069150) (lf 2080497671) (lf 2080497671)) (node (lf 12953526455) (lf 792721504743063564) (lf 12953526455) (lf 12953526455)) (node (lf 15369543845) (lf 140753059315816) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 88520954912905) (lf 136350985551968) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356228145) (lf 1153055654555844622) (lf 35738356228145) (lf 35738356228145)) (lf 1957999) (lf 3539313)) (node (node (lf 12416508041) (lf 837769594571014198) (lf 12416508041) (lf 12416508041)) (node (lf 128106595131529) (lf 114362363936836) (lf 128106595131529) (lf 128106595131529)) (lf 16712114419) (lf 11544060000))) (node (node (node (lf 1105927) (lf 837753098675372056) (lf 1105927) (lf 1105927)) (node (lf 16443138197) (lf 1152998479547695112) (lf 16443138197) (lf 16443138197)) (node (lf 794719) (lf 1071971072335527984) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 149536802701320) (lf 1080973869248479262) (lf 149536802701320) (lf 149536802701320)) (node (lf 34638710399027) (lf 936852085981806604) (lf 34638710399027) (lf 34638710399027)) (lf 1908841) (lf 3293515)) (node (node (lf 12684894349) (lf 12482871354) (lf 12684894349) (lf 12684894349)) (node (lf 9445602264933595545776) (lf 882795697656070180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856913457) (lf 3187075)) (node (node (lf 1044936279761125512) (lf 100063880413238) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1495254455082893380) (lf 140753864228980) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 13872496543863466164312) (lf 1597564))) (node (node (node (lf 13356032135) (lf 83569326850072) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508531) (lf 7010501413119470108680) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990885) (lf 1153029269094957112) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 10268876947) (lf 1409108) (lf 10268876947) (lf 10268876947)) (node (lf 104466222637226) (lf 828750301896310798) (lf 104466222637226) (lf 104466222637226)) (lf 136905372803273) (lf 3375457)) (node (node (lf 417827) (lf 113263120072776) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 1062942981286101034) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141303419347177) (lf 837753097467224088)) (node (node (lf 103915728511147) (lf 1080966172667183162) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178595529) (lf 1153024869706203172) (lf 132505178595529) (lf 132505178595529)) (lf 8389615675) (lf 105564055797824)))) (node (node (node (node (lf 1204359) (lf 83567984230424) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 109959485063240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777863) (lf 1153029267886997542) (lf 1777863) (lf 1777863)) (lf 141303889133760)) (node (node (lf 11476770955) (lf 786462) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 1071971069651173384) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 1153055657642852412) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 13745439023113) (lf 1116994973712973882) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244511) (lf 936853185627668494) (lf 35738356244511) (lf 35738356244511)) (lf 68727060930637) (lf 3244397)) (node (node (lf 10847144912192639614982) (lf 1015892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098123534404) (lf 1098979474886524984) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2007157) (lf 131952334995486))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 17181179987) (lf 16308953267) (lf 16308953267)) (node (lf 5973286937) (lf 140751448391722) (lf 5973286937) (lf 5973286937)) (lf 3244301)) (node (node (lf 113259295359110) (lf 102261024309278) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 1071944681640542220) (lf 16711622839) (lf 16711622839)) (node (lf 7047274535) (lf 140753461969006) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 1062937482922655764) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1648379043718709326) (lf 3178869)) (node (node (lf 11879620745) (lf 900819986669961270) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 127557308776552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147507) (lf 131952938975299))) (node (node (node (lf 2617368583) (lf 9150422813661565763608) (lf 2617368583) (lf 2617368583)) (node (lf 16443187349) (lf 936830095480487944) (lf 16443187349) (lf 16443187349)) (node (lf 193520556818520) (lf 8707709977384637136946) (lf 193520556818520) (lf 193520556818520)) (lf 3424537)) (node (node (lf 82814444134824463330082835) (lf 6443139102) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 67624059232307) (lf 8560145011103226118156) (lf 67624059232307) (lf 67624059232307)) (lf 62129454227529) (lf 3359055)) (node (node (lf 1220749) (lf 131953878499386) (lf 1220749) (lf 1220749)) (node (lf 565315) (lf 140748495519780) (lf 565315) (lf 565315)) (lf 1657386792662171696) (lf 3416479)) (node (node (lf 1342130966965346338) (lf 9150449853951027707962) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1695823) (lf 1153014974101405732) (lf 1695823) (lf 1695823)) (lf 13872496543862660726840) (lf 107214598144054))) (node (node (node (lf 1677795333) (lf 1409054) (lf 1677795333) (lf 1677795333)) (node (lf 93696104730989123407757334) (lf 936839991085285384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 9003083065844430651448) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 1253525) (lf 1409148) (lf 1253525) (lf 1253525)) (node (lf 173727132655674) (lf 1044923084010487822) (lf 173727132655674) (lf 173727132655674)) (lf 9150666052579048063176) (lf 3490145)) (node (node (lf 1466531) (lf 136352864600136) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 855780696961564720) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 141303419347121) (lf 107212585271320)) (node (node (lf 95119232770189) (lf 1116994970223116346) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107839688) (lf 1153025969217847332) (lf 16107839688) (lf 16107839688)) (lf 1711436586065756268) (lf 109964249792584))))) (node (node (node (node (node (lf 155655) (lf 13087244364) (lf 155655) (lf 155655)) (node (lf 130304007577765) (lf 900825485033406528) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486623812) (lf 1153049058962374692) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249001663)) (node (node (lf 10268778629) (lf 11543412766) (lf 10268778629) (lf 10268778629)) (node (lf 105015642841255) (lf 1153019370268934152) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990851) (lf 936856487249608764) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 3691192343) (lf 100067101540406) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 7010501416418004992014) (lf 12953559227) (lf 12953559227)) (lf 7449960491) (lf 3228003)) (node (node (lf 1315106069256880132) (lf 16107044940) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302181895) (lf 1098975076840013872) (lf 5302181895) (lf 5302181895)) (lf 141303419117745) (lf 107214597963806))) (node (node (node (lf 1597579) (lf 11543969816) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 8322285644) (lf 16174686381) (lf 16174686381)) (node (lf 2023575) (lf 8707664936990316838954) (lf 2023575) (lf 2023575)) (lf 3227907)) (node (node (lf 5167489029) (lf 864791188308672542) (lf 5167489029) (lf 5167489029)) (node (lf 1405158271937331224) (lf 1153055654153191432) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15638241477) (lf 1153052359242137662) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 10330573028832560988180) (lf 11543412812) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575611) (lf 1044949472289554446) (lf 12953575611) (lf 12953575611)) (lf 132507057823917) (lf 3309935)) (node (node (lf 11879637157) (lf 16107143280) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 1044938478381236284) (lf 128106595147973) (lf 128106595147973)) (lf 68727597867093) (lf 1597612))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (node (lf 12416606373) (lf 140750105600060) (lf 12416606373) (lf 12416606373)) (node (lf 136354006106264) (lf 936852088397725744) (lf 136354006106264) (lf 136354006106264)) (lf 3457297)) (node (node (lf 3288457229) (lf 105558217064478) (lf 3288457229) (lf 3288457229)) (node (lf 1515673) (lf 1153011673955860492) (lf 1515673) (lf 1515673)) (node (lf 16577798375) (lf 1153055660998295662) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 2080595987) (lf 12214501430) (lf 2080595987) (lf 2080595987)) (node (lf 106115691323553) (lf 8707709960891962720276) (lf 106115691323553) (lf 106115691323553)) (lf 16175194319) (lf 3252619)) (node (node (lf 12416589961) (lf 100063880249398) (lf 12416589961) (lf 12416589961)) (node (lf 7181279307) (lf 1062977066146562152) (lf 7181279307) (lf 7181279307)) (lf 2023667) (lf 1335372))) (node (node (node (lf 10134560903) (lf 927825091357147160) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675520901284) (lf 855771899257929736) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 876647) (lf 1153055656971763762) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 1220629) (lf 8322285598) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 140751448145932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136905372803303) (lf 3359063)) (node (node (lf 10551960982613777367054) (lf 113262583201856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 140748629737510) (lf 1613893) (lf 1613893)) (lf 132507192107217) (lf 107212584501272)) (node (node (lf 129204227498123) (lf 1080966172667117626) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967751) (lf 7010564478907416199204) (lf 131405666967751) (lf 131405666967751)) (lf 9445854497302812360888) (lf 102259682132003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 927847084676726848) (lf 103915460010125) (lf 103915460010125)) (node (lf 974937) (lf 9002776811174164250662) (lf 974937) (lf 974937)) (lf 17181819070)) (node (node (lf 900803497552822404) (lf 11543740446) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135801968418983) (lf 1153024867827154952) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 1062963873886076988) (lf 7315726437) (lf 7315726437)) (lf 3244337)) (node (node (lf 10268893331) (lf 100067101868086) (lf 10268893331) (lf 10268893331)) (node (lf 1548475) (lf 936845489046159374) (lf 1548475) (lf 1548475)) (lf 130857723322538) (lf 3178857)) (node (node (lf 1876133) (lf 13825212494) (lf 1876133) (lf 1876133)) (node (lf 13490512007) (lf 114361155977266) (lf 13490512007) (lf 13490512007)) (lf 1990771) (lf 105557411520542))) (node (node (node (lf 872488965) (lf 94568201224216) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 136347495694420) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 8707709972986590625834) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 94567463469188) (lf 100062001020958) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515703) (lf 7231790286609372577804) (lf 1515703) (lf 1515703)) (node (lf 15906676901) (lf 1153051260133146692) (lf 15906676901) (lf 15906676901)) (lf 3162431)) (node (node (lf 84122774184073) (lf 11543511124) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1153049057485979662) (lf 1581121) (lf 1581121)) (lf 131957302050988) (lf 3457393)) (node (node (lf 12416589991) (lf 837769592691966006) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 114361961283646) (lf 128107132035269) (lf 128107132035269)) (lf 13724918087124272316500) (lf 102266124656698))) (node (node (node (lf 13221666949) (lf 819738700702728216) (lf 13221666949) (lf 13221666949)) (node (lf 16443220147) (lf 17181573215) (lf 16443220147) (lf 16443220147)) (node (lf 614427) (lf 1153029268558086192) (lf 614427) (lf 614427)) (lf 3178773)) (node (node (lf 1225005487863463944) (lf 1116998268757737502) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 136902151184537) (lf 1153018271025725452) (lf 136902151184537) (lf 136902151184537)) (lf 16040911015) (lf 3408201)) (node (node (lf 3959644171) (lf 12214829110) (lf 3959644171) (lf 3959644171)) (node (lf 141300197695649) (lf 1153051256911921172) (lf 141300197695649) (lf 141300197695649)) (lf 1974385) (lf 3449251)) (node (node (lf 828759099600830600) (lf 100063880314934) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 59928551710789) (lf 140753327358060) (lf 59928551710789) (lf 59928551710789)) (lf 16577781943) (lf 16107724912))) (node (node (node (lf 11208351879) (lf 83571205832728) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 1071944681372106760) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1153024871048380472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 10182981044251920580612) (lf 12886310976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276715) (lf 1153055654421626892) (lf 105015911276715) (lf 105015911276715)) (lf 16175145189) (lf 3391835)) (node (node (lf 303139) (lf 136352327729216) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 846770199171924010) (lf 46734412128261) (lf 46734412128261)) (lf 141303419363537) (lf 13087473688)) (node (node (lf 8633913990596238000266) (lf 8855364999165921312826) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114363102445710) (lf 936852087592419364) (lf 114363102445710) (lf 114363102445710)) (lf 9445854496202495295672) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 819738698689265688) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 105561438552128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 581655) (lf 1153024869840420902) (lf 581655) (lf 581655)) (lf 17249018049)) (node (node (lf 2885804043) (lf 13422362654) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925142) (lf 1153029265873731592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 8781713131959281877052) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 12282159239) (lf 102266124795962) (lf 12282159239) (lf 12282159239)) (node (lf 1548461) (lf 936852086116024334) (lf 1548461) (lf 1548461)) (lf 68726792478797) (lf 3342697)) (node (node (lf 1324087979878400006) (lf 786516) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1646665) (lf 882806692772347960) (lf 1646665) (lf 1646665)) (lf 16443662515) (lf 13086851102))) (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 1117024657037197408) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120967257) (lf 1153025969620500522) (lf 8120967257) (lf 8120967257)) (lf 3547567)) (node (node (lf 5301854223) (lf 864793387331960862) (lf 5301854223) (lf 5301854223)) (node (lf 106115288719513) (lf 846764700271607820) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892455) (lf 1071986467645800556) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 119307817394313) (lf 11543740512) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738222010417) (lf 738678309751390228) (lf 35738222010417) (lf 35738222010417)) (lf 62129856929871) (lf 3359091)) (node (node (lf 15637880999) (lf 864791189114060854) (lf 15637880999) (lf 15637880999)) (node (lf 128107668971721) (lf 1062957274937262148) (lf 128107668971721) (lf 128107668971721)) (lf 16712114405) (lf 11543511107))) (node (node (node (lf 1006706695) (lf 837753099212242968) (lf 1006706695) (lf 1006706695)) (node (lf 12685090981) (lf 720654014831771656) (lf 12685090981) (lf 12685090981)) (node (lf 778319) (lf 1098992670099800112) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 1204243) (lf 6443073566) (lf 1204243) (lf 1204243)) (node (lf 34638710399019) (lf 8707709956493916209164) (lf 34638710399019) (lf 34638710399019)) (lf 66528037642343) (lf 3342667)) (node (node (lf 1319053) (lf 113262180548666) (lf 1319053) (lf 1319053)) (node (lf 9445602264933595545760) (lf 114360216453156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 62129722695729) (lf 3219847)) (node (node (lf 1044936280432230536) (lf 1116992771468492854) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495237412451287052) (lf 6272640672762163413028) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13872496543863466164280) (lf 837769597188259894))) (node (node (node (lf 7305658333200028598407) (lf 1080947480969510936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930791) (lf 936838891573641224) (lf 34638441930791) (lf 34638441930791)) (node (lf 1876163) (lf 1062963873617641528) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 10268876947) (lf 1409120) (lf 10268876947) (lf 10268876947)) (node (lf 103366643826858) (lf 846764700405825550) (lf 103366643826858) (lf 103366643826858)) (lf 16712081641) (lf 3408225)) (node (node (lf 1351843) (lf 13422461000) (lf 1351843) (lf 1351843)) (node (lf 125357748953282) (lf 140748898172970) (lf 125357748953282) (lf 125357748953282)) (lf 132507057856721) (lf 837753098071392280)) (node (node (lf 97318390292621) (lf 1116994970223018042) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440328) (lf 936853187104063524) (lf 14027440328) (lf 14027440328)) (lf 8255332411) (lf 107215269396544)))) (node (node (node (node (lf 1335431) (lf 83568521101336) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 1080977167783411788) (lf 1450033) (lf 1450033)) (node (lf 2023641) (lf 1062963872409681958) (lf 2023641) (lf 2023641)) (lf 3162371)) (node (node (lf 11476787339) (lf 16107044894) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558553) (lf 1098992667415445512) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 936856487383826494) (lf 7852564517) (lf 7852564517)) (lf 3178809)) (node (node (lf 31337759301653) (lf 102266125123642) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356211743) (lf 8560145012202737745934) (lf 35738356211743) (lf 35738356211743)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 10847144912192639614982) (lf 16107044960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460469257547055112) (lf 140749837697080) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 68727597867123) (lf 131954482479134))) (node (node (node (lf 4630683653) (lf 10201169944) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 17181179999) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 1153051258388316202) (lf 8120901657) (lf 8120901657)) (lf 3293453)) (node (node (lf 13825597578) (lf 1080966172666970142) (lf 13825597578) (lf 13825597578)) (node (lf 136901614297241) (lf 140748226920460) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449927751) (lf 1153051262549065832) (lf 7449927751) (lf 7449927751)) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 105565330604086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187618913452080) (lf 7231862348601457147924) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1648379043718676558) (lf 3195253)) (node (node (lf 15637815461) (lf 8855337975369133785142) (lf 15637815461) (lf 15637815461)) (node (lf 8560262138234951729288) (lf 129756332032108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121147495) (lf 136350985551907))) (node (node (node (lf 4764852231) (lf 837753101896597528) (lf 4764852231) (lf 4764852231)) (node (lf 12684927125) (lf 738678308946083848) (lf 12684927125) (lf 12684927125)) (node (lf 193520556818520) (lf 1153024870645727282) (lf 193520556818520) (lf 193520556818520)) (lf 3490073)) (node (node (lf 10134659219) (lf 131948912214046) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 1153025967607234572) (lf 33539064422427) (lf 33539064422427)) (lf 66528037642313) (lf 3457359)) (node (node (lf 103364831641740) (lf 136351925076026) (lf 103364831641740) (lf 103364831641740)) (node (lf 581699) (lf 792724804620124198) (lf 581699) (lf 581699)) (lf 1657386792662138928) (lf 3473789)) (node (node (lf 1342130965958639626) (lf 9150485882748046737466) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12322920488879339946054) (lf 7010555471708161441828) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 13872496542763149099064) (lf 100062001127478))) (node (node (node (lf 4899151881) (lf 100067101294622) (lf 4899151881) (lf 4899151881)) (node (lf 105015777091763) (lf 936842190108573704) (lf 105015777091763) (lf 105015777091763)) (node (lf 1892547) (lf 1153052358839484472) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 1220741) (lf 837769597792239670) (lf 1220741) (lf 1220741)) (node (lf 1423205656265465914) (lf 1062937482520002574) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1925227) (lf 3514795)) (node (node (lf 160531180961796) (lf 13422788680) (lf 160531180961796) (lf 160531180961796)) (node (lf 125357547602052) (lf 882802294725836848) (lf 125357547602052) (lf 125357547602052)) (lf 132507057660081) (lf 11544059934)) (node (node (lf 130303739125925) (lf 102262903668794) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 936856485638996004) (lf 696403) (lf 696403)) (lf 1711436586065756220) (lf 1117002671837872200))))))
set_option maxRecDepth 524288 in
private def p24021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95c1238a8b17ae2a120fdc1fb151206445408325066a2a4419b8a8b05d606240bb8d3b03d10c960c88a811a760c9453e81ad031206440bb8d4f03da142c286858b11f10c963848a91031207ec5448177064a09cc54282ef03d21c2454881fb15120c941398a8505de09bc0c481770046339c121432583222a0469d8709152206240bb81e911de0c944754709831207ec54481770e12188433d8d4514fa05c413b8199032e130402e8d009a8b35146a5818911f2353e0d68a990312064454081770aae0dd454d4d4583222a0469d87090c4219ec6a281fb15120644285850d153a162c0d68a7d02e209dc6a6c4c103311c260c88a810d161c242a782228e131c246a5c191150234ee04e809f1a751c26345819115021c246a2850d199a088a6a2c1891a8934ee52c8719818e294a384c18f0312142c295469782e209cc11941fb8d2e14340fd4697835229f40b881c3153206445408a9d0aaa062412b825b048e2a2c54f8a85092216440fd850b1536162c2fd87bd0e3107ee0fd818905a605dc0f541fb9a7607ec31646918e8e1aaa316c1a914fa05c412d8259153e29742c880db046d07ee0fd825b153d07ee0d48a7d0d26189433e817103862a6425e819b00ba296404f80090d2e18b438486910c421aa40bb84910b2211bc27f81ed03f607fc5458d499536351e2fd83029a8b05dc0f64d438972155427045338a562a842a785650aea2a7454c85d30a6535060aa8a689a7f18ec54a4d3d84c22a7a330c7550d2118de09586370cc134ee1238a848e8b16c407886310e8934e634a87470d0d1c6628084b90a3e11bc38c87550e0534ce52984af15162a7c07381bb05ae2a445508a691a6615d42944d3394a6297401b84831a6634de2028d3586fe2a52699c34b01e634c608d816c896b2a8428384b49a5f1c943a14d2d8eae1a32390c33705f918d631a87209a571d5433d4cfd812a0f4c67e81e09a531594550467f8c5219fa386cd270a0a1a2423786350e19349e28281dc9a4b18245504d238446348633d87550d15347e08b829a9a2b34540ee8a530a0a084c54d4d15812a076a311c67d0eae1a120c8c1a70321125e16b82e30cae2a12236c6a905f90dd628581ec8377025417e81db1a2e1aa20c8c375153e0984545819114fe29f40b8849714ba06ec54481bf04a62a6454284bd01b609cc16c8d1483230dd454f8a7d02e2125c52e819103762a240bb81bf04a62a6454280db04e6347c048809f013a2964529805d006e0f0c33e86250c461a4c007846d0469347e52e8a8501b612f40b881e905a6345611886930c4a19f40cc473f8afa2a8234fc6910b671d5434f437594fa0dd42d981bf153116ce0c88d15150a06ec54482771522093454585b30bf62a6c55083491a3d16ce68a8a85049a06ec54485d30922125c52e84bd0e7e13941cb837d0b661d0431486ab09c206440dd8a8904ee2a446918d211535348e2a88d1d954212d63048a9c86fb101454a805186c6014425a837c8e7f06ec54485d30922125c52e87110c4a1cfc68e85b29a432a2c182832f1542347e2be822c86eb125c52e83751a3b101454a8d1b86c6014425a837e86eb29f40df8a99097a06ec54485d30922125c52e8375152a0d8c02884b51a3613941cb837c9a3705c438787110c42189433d86510786000468d4375837e2a6425e81bb1512174c2488171092e297401f83750a9e138438787110c42189433d86510786346e00380f086eb125c52e803f037e2a6425e819103762a242e9817106ea188468cc67b0331195e1268a8a86eb0d7424886c10e1e1cf41ba84e10b6614742978a9a8c6318c432b4d178eaa1a0a68ac19103762a2413981710b22125c52e80db046a1a44310870f0d3e06fc54c84910ba612f415484e1065e153c1164497832206ec5448497153612bc0d381bf04be09441318a7d15322a2c5428a9f02e212f41398591154215f4295850b14fe0b640cc82331a2719f43ab8692892f06ec544825f04a2098c5458a85153e17ec0ba8591092e069c0df8a7d153209cc2e985ad0e7a188433d86910786080e00382348323080c54a84b5032218ea31fc6f30c7d18ee1b1837e8407081452981f314fe02541038a9b0a0a05cc1018a8b09320f4c01d8d13150a0b640f0863b0d05344e01d835d04a2094c52e8a9f080a02a41ba8d118c7a1b0e3a386c28c77188431d4d0f845a34361a38a689a171c74684c7470ce5341e03780b89a0b126c01e81868c7718ec0544d038c521c1c2374d0194b22a7404f8cff8a1a07b267ec5210d061d5438c453389721382297c52f08e614ca67dc17300ba066a67cc64301831d9433140bf817e006c0604cc7998e330a67bc4df196133d602c84bd0335331e6628551198d33ce27e81bf0946086a678c597094a16e2677c09f0a1607c2676c33d0e9a1d3c35c4bd785b223b21d9c17102de05cc5eb43a787660e9c2144ceb8a1a1532674c2ef048612040f84ce7890207aa1e1c4bd03390ef61e1841d077933961b18ce389620dfa670c4430281337e37b8cdd8eba1b8266dc75d0ded0f5e1e283d699b305dc0bc81d4828b14340f8413b828a108409d4cd7831613cc0e84cd5811a0efa669c43f05461762667c31f199d334622a842d08bd333e0868162999b2a7454d85531501332e22a845b8872116a53cc041006a29e2664c16f0305) (q (ReplayFast.packedGroup 6 0x1c0be81c9035e0abc54c8a7d0486005401480d7001203c21bec47306fd00262028a95097a000453b816f093e00f40c386710eae1c441bf8379095a0e5c54d84e509c617ec2d0800915410aa60008a7702de092c54f849f0492297401e81870ce61d1c38e82451516001c23a8481090e163c0e481af153229f4550824d055214a454d42a9800229dc0b7849f007a061c25e86750e4a1d0c33887570e2217ec2d88405152a0aa40048a53009a0dfa17fc1f703dd00260008a7702de00f40c386730e8e1c7412f8a9d097a1aac31e866f0eaa1c0c33d8303060a0bfc004800508de145405442ff800229dc0b783c3063614ca154c4e3072e0dda12fc551055109360008a77093e153c2b8857d153a2a6c2fd82a8836f1a1c3a38673030d001e540800706fa0b4c140817d000229dc12681a5036e133c54c8a9d092a155412f8a7f05da0bbc545852b1521097e0008a7702de141c0ee86870e8e19cc0c0424d85a6000453b806f14b2091454582ff0cde19cc3aa87470d061aac12f8a7f012e09321bec00705022a040be800114ee05bc1be856303e229fc2d5847d0b2e069454f806f093e296412282c1012e0604545866f0eaa1a0c12682d7065a2a422d5c37d02fa0a042b181f114fe090c00e81a505fe06dc25b84cf0cde2a6454e87550aaa141c391853a8ac705f423d8481034a0074121452b85fe0ccc24bc6711a5a088a1bec281064b05f400d8023034a11f41214007800e1d5433782fe82b700f401c8a5d02b6294a17fc00114ee09c41258a9e805b12ac0008a77005a010469f427182de127c0c0400794fa05f40008a7702de0924122824b14ba2a2c54f8271000e29fc13082d715222a843048a9d05d713042838656800f000453b816f151600f40bf86730e8e1c7424f82ff0a1a142c00382ea85ff2a0417f8a53018e296404f81f085ff02740f842eb95362a7466682a98a02147a138c00114ee05bc5408a5d007a05fc33987470d5629f4169826104be29fa130c6830cf607740ed8467000a066a12fc2d305de2a4412bc33305f9094633987470d560bf2126c16f03b5083e2a7852883f719bc0008a77037700e40d6c16f02fd06a601c819182de12540c3400d809e3392000c18903f629fc0008505153612bc2838a9d09fe34a42954001800206b454c800d09722a740c88a8b03760c920c8c00103522a240d68a9904c22a7c2e9824d150a003425c8a9d03222a4447d86090387179c20f85ee832300040d48a8903f629fc0b9819115020cd424b827103ba0aa42d98682801b070c545824d150a00040d68a9903f629fc0b9825f04c2297454f85910922083c31086830e06077c006846e841f00040d48a89035a2a642e984910e1e1cf427285af072e0df20e1c001035a2a640d48a8903222a0419b81c304a62a7c24885d303762a446928a9d0aaa088c270868f04071d1c38941bb83f629fc24b81ba838707ec53f8a8505b206ee0c78191150200040d48a89066e06b454c81fb14fe05cc0ee86830c421a2c111854f0aaa155c54e8a9b0a1214aa0c6c06f034900060008247150a06240c686870c521a5400082eb05a618b20c6ca7d0002070c54c84bd03f629fc0c681bb05a60baa0ddc17303ba076c23580050016066c6898236800307ec53e8a7f02e62a241018001150a09cc0cc867d0c4a1a1434981bb15160b6434b846b03b906ee0fd8a7f02e6097c52e80db046a164469e418d83f629fc0b98d1503760b6404a8a8b041e294a000c19115122a0412b820303f629f453f824d1516094c54f8001153614142fd82ff0cad00060c881d7095200042848563031214aa000c189040606440eb8a89000207ec53e8a7f02e62a0454e85070b56093432b86210c9e1a2c1118ccd031a09441298a5d015e34ca32bc1730cf61a0c0cd800503bd16ae0c88a8104af0cdc32b4211866e088a101c18908d207ec53e8a7f02e6095c1088a8b049a097c5428a5d0406036c0028ce68423095c0c88467151207ec53f817315020cdc10881dd092e2a44477832911d508460c88a8904ae075c2548a7d09822a74233846303f629fc0b986850c4a19f40cb800504062a141298a9f0e120842299c60915210bfe31086a90609096668e8a9084af2a2453e84c1153a09dc192421183222a0419b81fb14fe05cc0ee86830c421aa438782ff000e1424299420383f629f453f817308ce11a425e81df15321a1434381c30c4a18a4544867d0d2a09cc1018196837707ec53f81731a2a077c16c85051516084454d40018312024401381fb032229f453f8173150205dc0c785ab05a6076c34186870c4218a43548695000211a425b84c1097a2a7454c81c315121a5c542824d04a609045458a9f09160cdc28482ff000f17ec54d4001812207ec53f81730b560b4c0ed86850c4a19f453e8199033633ec000800714b2026c12c8a5d03762a2c12b824d0e0d096612882590e0f2a141398a888377294c0fd8a7f02e6076c34186210c9e06ec19780ed1a6229a22d5c1fb03221e94048802314fa29fc0b98a8102ee0bac5448bd7153a141c26081df0d061a1434386210c4a18a432786a90cfa1c1c0cc819b04de09cc0008007150a09441268253048629745458a9f0b1e0cdc23783050b5603c2673c2351a26065a30fc61f001d2f5e0fd8a7f11da1c2624b83259a4a2a42175c1fb14fe) (ReplayFast.packedGroup 6 0x19bc3aa867b0012066453f84c1153a14340f54209869a2a820fdca6906a22a820fac445036f170c2f54187800229dc0b7818703ea082c1048a7f1536294c24d8505007202540db4187800229dc0b78a8b03f629fc0fc81f71536294c24d8039030e19cc3a3871d0d560bac54e8501049a2a7c2fd825f0a462a641e98aa1152a09641698305000e2a2419783311522181c154828906590aa62538363074e0dda12cc00114ee07ec53f81f91536126c0b78a8b03ee294c01c81870ce61d1c1268a9f0d560aa2126c597000229dc0b7800715122a2c0fd8a7f03f22a6c24d81f714a600e40c386750e4a1954126811b02fa1a2c32b833115220bbc12c468b8b2e000453b816f03f629fc0fc8a9b093607dc5298039030e19d43928655049a046c0be82d304b3095452e825901da035c121465783f629fc0008a7702de2a2c0fc8a9b093607dc529803904a2061a175c1fb14fe14340038a89000229dc0b78a8b03f22a6c24d81f714a600e40c386730e8e1aac550860915220cc41758a9f0bf60c12175ca8b03f629fc0fc8a9b03ee294c0008a7702de126c01c81870ce61d1c35582eb08cb0b4c17e42eb8b2e07ec53f817d03e2008c121825504b107ee0fd8a7d005a19bc3aa82eb153a2a840038a8903f629f4304868a83f7000453b816f005a19bc3aa868303f6133c3478a9d14b209fe283862483f7093408d8a8b005a19c43ab86a104fe19bc3aa8683044a05f40d2806f14b207ec5488097000229dc0b781db05a60cb20fdc097063207ea13fc007151209bc14382a706622a42126c17d049a29fc2328a7d0cae01bc112827f0d271a3c0d2427f88ca29f41268a7f000e2a241438a9104fe2a2c19882d704722542347c06f005a19bc3aa868308fa068c2678a9d0a0e1a3c01180b88d1f05f40008a7702de090c16981e10d0b024405c465794b2093453f809708ca29f40008a7702de195c54581fb050e00b433787550d06076c1698225065900b60008a7702de00b20fdc00114ee05bc54882d703b61a1c34187470eaa19cc0fd818114a6126c1068a9a8caf093453f800114ee05bc10582091536294c24d8505007206de0db81de88cb093453f80071512195c345446380ba05bc232819b08c6119c0c085330c4911960b7867b0cfa1d543ab866f0d0a060423286248d17000453b816f152209dc13f8a8b00121d54337802d830209c40bf849b153e00b454d427f800229dc0b7820b04122a6c13f8a528caf34340b68a688c5b01b421446298e4a1ab2312c09703bd188626086568bcf09dc0cf45b389fe000453b816f03c20b5c54885b1850e158a2c7c6550e4a19d21e1c5c5051f110427d85ea849b001c0be800114ee05bc0fa81f903ee2a2c54d8a53093600e40c386730e8e1c742d9824d14ba0a3c12c824300460054014826d03e2051423984ff153a0f0c29085510b722a842f08a9887870f4c69a428f800229dc0b7849b0072061c33a87250e8605f423a8481090e163c2cb81f1153e004c2fd8d370b6109660fb8a5303ea000453b816f03f22a6c24d8039000e061c33987470c7a09640098027012202a413683d319c62a5212cc26f03ee294c0008a7702de07e454d849b0072061c33787550cf605f40a28a9d0786096453e828f0c2509662608258878709bc0008a7702de0a1c6a68a7c849b000453b816f03f22a6c24d81f714a600e40fa8a8b030e19bc3aa867b0b6619d439287430ce61d1c38e817d01c2095454f85fb0bce1884548801b14fa0934137823d078607c40a28483153a00ac260805503390f0e0008a7702de07e454d849b03ee294c01c81870ce61d1c38e866f0eaa19ec0be802703ce0f0c25b8467097a122c2918a9907a6129c54a424d81c205f4121858f0b5a1744550824d0692187200dc17d050e090c674847d00360692310c5fb000229dc0b7849b0072001c54481870ce61d1c3558331060917be0b781988bcf000453b849b0026013c54a83d30a4613fc0f845b3800229dc0b7849b0072001c54481870ce61d1c35582d305de2a442d7c33105f916ae04f81ec855307e46a440098cf61a0c0cf4007800229dc15480071536000453b824b153e127c00482d302de061c33987470d5616ac53f82ed1a8e2a2a2d5c66f0eaa1a0c0038a9b000229dc00482d302de349a299cd170cdd12d600880b886ff1bcc362400780120b4c003800114ee05bc299820b03f2083417a8a7f14a602541bf84b503c10dfe0008a77007205bc34387470ce6092c1bf4533800e1cfc297452b9a5619ba1bfca9f093e061a154c03d04922972140c6730e8e1aac181427f8a0a02540fd8d1703bd09660008a7702de3462122c4bd09c900260008a7704962a7c24f824914ba00f41228a8b000e05f40b781870cde1d5433d86830552002412c824304de09fc1408a9114fa067c53f837d83ee0bfe04e81e8833f0b5c0ee81db08ce00140cf4259800229dc0b7849f007a061c33a87250caa05f406b80f1005200540118405152a0bfc12c8a7e85ff0df417f4259880a2a540008a7702de127c01e81870ce61d1c355871d06fe129c2568a99153617ec181825f05ae09621bfc405152a00a400a837e8013002452943c382fa000453b816f03e2008c04f824314b209bc02e819c8013092452e824515160aa40008a7702de092c54f849f007a061c33a87250caa))) (q (ReplayFast.packedGroup 6 0x1bac20d46cb8dd2106a1e6c6d507991b2636b83cc87131b2c1c4464d8d920e22319c6cd0711037632680dc801f18cc007462b8c56003a313c627001d34d625e819d82e2067222ec45508b934ce086816388b2058a669c5c119a5333e22c8cce8a470afc291427f82e609fa2d5c17b0b550f0e15e83c299df05ec6774a85899e33aa0a2c17b02890dde1b18376834b05e40d2437986c60de21bdc36306f50e561b2839483e305ec0f841eb82f607aa0f7c17b03dd07b60bd81ec80030004542424382fa090a698c5c70b3534b601580f5021e04f2694c0130175349630a85ec9a3b0da41cf4d1982c2113c1f04d15878a0f52687c43908b7115422d812a9a1b10e431b8cd08cbb1154091845b8cba1d3c37c845a8c6f18dc3804d0189ea179267fc10704f9339e1c584288db71bfc36d4ce38dba1d8266dc5e90bda16d40c6445f88aa117a666c459020a058a368c74f0da11a563a3869497af17341964b7d8b821772204c3ff08112a7e2e185e88c5f003c379862e82ab0cac0aa469788b21a5a54ec17b19fd2a66082812695230ffc073840a8dc70e2c33546dd8dfe1b8a325c6bf0c950dd63b286dc825b05ec1ba4123825a1044091433f8e021af419f472f8e621cba0aac23902a92a262e1860c82ab0ac40aa417f863a041419c817f05d91ade17f86b6852b10fc14a47438e86176214ac12700121762149c293084e0a52540c61906ad1c4e26f87130ba929f61ff85a7081529de17d833880370cac00d470982260ac43844a5d87d602fa3d2c239056209a23adc5510bf91d0e66e874a8413115421b82088e830ffc1b484068d331d9434c473f8e961762373c7650dce106a331c5c70b96122a07dc31f0d26198c17d80fa8d7b1afc35e46df8e621b7a39ec07f02551c66161813a8e2710541d0470981fa04fa383c5c50bd11bf603f812488bb10d422e46838d6a1aec3b286ff0cc61bf434181628cdb1afc336469b8e9e1a6a370c1270d9f1be4362c74f0cb91ab635d86ff0dfa117a350c3030b5a1aac3a387408d2f04140b1856908b519ae2a383ec8ad315a433144b58cd612d419d4693821a0bb2348c4550dea1182347cb95066e2df2345c6ff0df913b608282ec831b13b40c646838822117a33dc5b50b6e122a339c6630eca1bd4665465f84720bc232bc5f505f617fa310c23905e517be2a18545091516ce222813e8ad31d9437a4523888a061a12cc43307fe0962273ccd106721bf425ac6ff0d750e9e22084f50bd903ee3b286b5067103d607d80f500550d360f485fe85ff1d743ad42ed88b20c740a5816285d71b843ae86ce85530ffc216840b04c3337c66842598816049c370875d0cb509362e1861704170c9c30642098bfe117c0f4ccdb0eb506362e184e70916150c3054187822604fa0c1c6fd0dfe1d420bfc6630eca1ad20aac1130b9a0a5a03ac041030500b6152843f0255006e2e6860c80131d44003c6ff0cbd00060008009000e073c00d802d0cde1d543418009000e05f40008a7702de01d454882870ac60c940bf81f114b229fc13f8d1c80eb001c0008009150205f40aa826f00ea294c0638a5902ff05fc0ec4075841201d453f800902aa09bc016866f0eaa1a0c003817d000229dc0b782d703b6076404b817f14b105560c38009150201d453f800715120cd4016866f0eaa1abc19182d7151629a40c6806f02a906360048a810172055652c80c702aa294a0c3c00900ea29fc003800114ee006c016866f0eaa1a0c0be816f004e024419281df09fe14142838a9b153a133c0ec84a3047a122a03ac007151200245408335030e296403a809d0e3101d600d8009150205f40a281f10a1601d20c3c01b00122a040be809f19de051403acccd092e00b200dc0071512002454082d300362a4419a807514fe0bb454582510059061613b84c10bdd05fe265818c80eb0b4c0008a7702de00b433787550d0609840ed8a7d0122025c6838a5880370b4c0008a7702de0bbc53f802d0cde1d543418d25153a141c0ee4009800229dc03a8a53007200240c3816f00360b4c1778a7f02fe025433787550d06078428285071536093454e401b805a19bc3aa867b003629fc0c28aa0803700240c3817d000229dc0b781e903d6008c04f84810486006c52c826f14fa01740cb418580120d24016866f0eaa06142b88a9d0a0e188453e8287065906160048349030901d60be818704160bfc53f807504133504545407584122a6c016866f0eaa00240be807504b22a74283862114fa0a1c037869284b300240c3824d8ad2343a03ac2091536082c016866f0eaa1a0c004817d000229dc0b78a59012e118c53e82870b6609fc54e84cf0ad206942a6807507dd0826016866f0eaa1a0c0008a7702de1414104809103bd08260c382090a0a00b433787550d06000453b816f0c49082e00482ef14fe000453b82d3005a19bc3aa8683030e05bc0ed8091012e082652c84b5015d07ee3488672801307ec004818704722a4447788eb02b70c7c43e40099522061c0038a8900122a2c19881fb11dd002654880090412001c5448a99049e2a7c2e9800114ee12540ad86710eae1c440c28aa1000229dc24a854f0ae2138425c8a9c830b061c116415b800229dc0b7815b030900260d98a7d00122a2c55081870b060d34116400982fa061c0038a8904ee000453b816f005a) (q (ReplayFast.packedGroup 6 0x153c08283130a3224a212cc87d19a21bdc17f8cdd0db21bd40608dc1020a373412c840708161ece1ae803f01d21e8e47987a312091ea605b8d7f07c509662d388fa823f23bc6e082c1023e1ea43d987b71212041c44487bf1aaa096449a492b89f617b23dfc59d0b4e2a7c49a47a9823e23bc1608cd10df21bac3d4887f0e9a355444647a999a21bdc17f8cdd0db21bd4060811f11de370416081051aaa24ac203840b06ba00fc07487a919a21bdc66e840b01d2101c01f835d020a1be437582ff0db21bd4060874d0f7d24ae189810519a21be4362854f0b3a169c494c929125a0494073840504da14bc4958d1b0a3a32ba496ccd10dea03041ba892d020a1bdc66e8d8509aa36fa494c59d19a21be4362812701ce10141368d1b18e914662ce8d56823f3704477811f0f661edc48481071112185c49a85a704b30a8c6a8825919a601f407487490e96030436c82ff120a24a208fc8ef1b820b0466886f50dee03046e38519023e21fc15186171119047e66e840b023e03a4203803f06ba0bfc36c8dcd18e21ea63d48905120531c666e840b023e03a4203803f06ba0bfc36c82a30f7f1efc49589058a3a180c2fe8451089a17d40b083d905fa024c05a8d688a33334437c86eb11de0d2c1a88dcd0a3221fc3a6888c8a33334437b8cdd080e0d9c37c86c50dd61bd41ba80c1020a04ac03c8519121a177c2ec84d5082a0efc6b0838b1209146666886f90d8a041409580790dee337420383670df61cbc37586f506ea03041cb874d125a0efc26a84f30a3216e42ca86130a6a156428e892a8a33310c63880c90642058422885189b9b185c4774dc79b8e23ba6dfccd10dea030437d872f0dee1b64495851d1b7e15826c2c07902423612496c381071635844964dcb816e03326e4c0b702c1371e2d3861711f5371637c86c50dea1a6408381270256039c03c826903ae08bc0ca827a9b870ca4306451985fe3374203840b0bfe17f401f82fd0a3a146435586c306e137066e0882f087224ba6e0c433085a20c26dfc0cb019235fc1ec4dbd99921b1c33c4dbb89ee070a6dcc54b0a92122a6dbc7590bf934fe05b8d3e9b6b17d43644d879b0e05826a9cd530cc936ce345845e9b630b1c09d4daf8c961d8a6d6c0b715f536ae1c583ec9b5311341ec4d6d8a3a35b41ea4da78ec2369634584609b47020c0888d8c9b43151c3054d9f809a0de26cec427027d366e22284f705a217b26ccc42d06d2349a6cbc06f03491c5e1c187169b2b1114165871b8b861c6a6c9c5c30c15364620e84250281003e359800e9b1f13c42454d8d888a0b440a04d8b84ca33c41364d859b0a10226c4c6df0df5361e20b83e09b0b0d9c1df4d838642052c6994d2d822234b26c0c3e507c6105c6bfc44f02c135f61c583f89af701a40e84d4b80fe352a6bcc7430815338e67185fc9aef1b441d14d4589ee35126bac2c91a4935161648d449ae70b240db4d718a3a35be1ec8d6d889a17f26b5c2af173d35a6314862a9acf105c0954d658a2216226b1c065011d35860828717816e1c5a6afc60d0c160c6429a816707c6357636f8668952316745484d5b859217aa6acc4190bb1355e27d81c29aab13ec2e185ec8b93172411e859a8e071c0c3884d5399ba101a004cd4100122df2682c47d0b710bae1d182eb080d045608a8d049aa335040048cd29a9f174c0954d4d882e0e7a6a5c43909be0e8c1d08417082a049420285d496fb0a8c5be4d4986d234ea692c5c31a49351e0d281d09a8b18540e14d41820e0a8c0954d3f87060f8236bc6d70e2134f602483788e47045c3914d3b8b4e337e6688cdf080d34de0ca81d29a4f102466e86f708bd347e28e855c9a3313542f54d058476039239fc4330b4e102c12c8cdd08321cfa67ec3c507c133a622783e099b7169c22f8cdf08151d9616e86c88ebb34240d6462f8c5e1ba23abc4a706f51d560d08d1e8e9f187c327474d8b4e334a3a3c1610e77030437a845e8e730f141ef473789aa0762398c5c50bd51ca62ce85fc8e4b01ac2144723822a00aa38dc61519b51c5e22b8d188e1b05cc386470b893233f2356c4550d591a0e22a8682833f05c40cf45e782e6179a0c6c61503191c160be8ce88dc70fd43714075894201d212fc48f04bd18960b886248dff05cc69346bf82de34120b2c45902c9065e0b88196846b05d411a423382ea08ca11bc175046d08c60ba8230833705c40cd419982e206620efc17303bd076e0b981da83c305cc0f041dd82e607721b8c35d06e10dce1ae8372830305bc0c043e188ae0f82205c3ff0815101e1ff840688c31154230416988b205a20b0c45902c1059e22c816687cb115c1f243df88ae0f7a1f1c45707c5037635f80dc8c931bfc32446d38dfe1b4a313c7470c4d194e3a386528daf1d5c36b46518eae1942338c7570ce11c0e3ab871a8c8f1cc432345938e9e164a20dc74f08351bae3a7874c8d9b1d7436646d98eba1b6236ac7650dd51b263b286d48d4f1d9435346b38d661b22319c6b30c651bce35987288de31acc38b46c78d661b1a1e6c6f307990e2637983888c731bcc31c46a38e4a1a8a32ac7250ca911be3aa846e8c3f1d5430f46ef8eaa1c8a357c7550d5d164e39c85928ddb1cec2c946eb8e6e164a237c70308dd1ba6385846e8daf1c1423744538de2114a36ac6ed08a51b3637784528837) (ReplayFast.packedGroup 6 0xf141828cd09c6f11141b285c51c6b044c214452d83f214b2719c189044a0762718c2a514ad38be186818904cd38b630a8d929c5737443054ce399c6102a6c7c4e91b1d336e21b8cda9c531cec0b34e27816e059a712c4510d2d388e0268e21895a18ea70fc07901a9387605b898e9c3705f40bd82f6825b02740964e198b36122a67ac17119e91d162c887449c2f1ab419e4e1583620a6a2c7c58f01d9384e31c8cc89c230cfc6684e0f8a0e0772706c591046d382e29581969c13052c666469581da163c0dd46398c7219da119c6ab0d2a08ca703c50503bd381633c86350a3d1efe28387be92cf02dc4b34e038a021482700c52b1bdd1d9616d87649bff03f40b64dfd80b237aa6fdc09703bd37e602c819c9bef14ac0c04df58a0e077a6f9c5551be312e42714def80ba37aa6f6c67f033537ae260819a9bd3153c6e84de780ba379625e819a9bc7027c0a245338a66077a6f0c4450bd9377e09784c89bbb00cc66445ab8a1607e42d54ddb893637646858520927312e424a89391bb300e46644dd782d6057a6eac0b70e7605926e9c4270c16183426782910349374628485289b9f0ff41f645e5894612ac2f24dcd881a105c22f856902c5371e0f581f1013a08726e0c4f10bd50ed602484a7076a0dea6dfc72f0df5365e1cb84fc9b0b09b46bfc0e10485080621b8200955f00f40208039155d35e61608d69844a0d5261bc2d9186d359632587009abb031c3a34d5785c62dda6aac50d03d5352e041802a9a6f133c6cb4d33886e117a677c0c916091c5621c807f08be1b3c6a0458d8e2a138a2c4c58d07d61622657c6d709c531c623f84830a992aa6239854c889706942e584cf0c25106e0188ccd02ce112c0a4814700ae106c078835f0e9d2a7e0b8817504f50c1618286f694af10fc0934009887e002249dc5f50bfd24e627189358de219e2499c421084a0efa383c7071a6524c626a8d36925b1254664852b033524a625883be924b02b4015492187d60fe248fc3c507c52476112852e8e87169c3a149158a3a17d4300490f86d21d0e3a184068cb7196c0b4490d81922c0a482c5c11069221e10a8cef0439132606f8118876f10dc1db404f809e18ea1dbc431087e21d21d4c3b7075210a2263c4c9098e10a243cc879087228ba182c6d907b107ee0c081fb06091b863708cca910b041c093440986d21022100c5d90307060c22f412d840204b2441c225043920d621885a71af120ce5548a5701962bca417c38b07ea0f02416c31f0d5a0ce23dfcd1703bd1ef637c8cd08f77169c2ec44cb899606923dcc09f00551d4626a821f0ac11ace36b84e48cb735741f245198b3a1bac66941ed813a07b208fc4b30b71003e35988ef1b82047c28c882711de23dc47a887d11fa1734194800f0c3218322edc2b50f7d003e08283ff08aa0ca43dd87bd1272169c69d8cd10dea1bdc0608cdd05fe102c07580e90626188448d814b0bea058436485fd016602dc05a8503079e003a28cc8270a322224443888f111a1edc43f400787fe0a8c2e0807f0b4e04ac32c865b000e1b9c66e8751080e0e642ed45199b8223dc28c8907126220b422389168a331ee44168519123e111c48745198c320b04082845f0dea1be406086eb0a321d3447f814b062608ac0b1831906a920b630c830b064e0b043dfc22b06a91ee649d890b12721ede3a6818319a11ed6380864b01a51e8e30d83a68d6723bc3d188ef0c2e170c08f87b10d661dfc3c0888b059a13dc0e185b50b6e17bc30546b391de0934359892f1242241c3db89168d6723ac477824d0f7e093416286170d66360c33280c105fe1bd466887b90f6a24dc2fa822b09ee070c2ce85b50b6e17f42f78d648d67246466886f501821aca3dfc91b126624943dbcd8301821bd422e47b18882185c2e1876b858a24aa383c56919a1144e16283a6888f1cec6c1411f823e23da153c5a71aa1047e08f82a7088e107c4778707105e204c66886f501821dac28988288ed7360c126882a8e0f23bc08f82a7088e1c1c20f85128e0f23bc08f82a7088e1c1c443890719961bd40608d83049a245a383c8ef023e0a9c38384468e2f0bf4300470799a21bd4060824d10fa1ace47586a59b0623b2289c6171b850a9e22a811f1b8223bc38387b10ed620b441788351026352426f83ff19a2169c37a86f70df203041ba82ff0dd6177c2ea84190b821c5c41487b31056052c2fa82a702c217f436486a50166144c35947b386520c2c31047b191ea047c66886f90dd61b443628d4b11e1002603f84df00111c1e477811f1b821c1c41788131066334437a80c10c2e170c126882b1b06370c414470791de1c1c47d87a38652173430b860c8e0f23bc47d8ccb0dea1be406083750da2170c30b82cd0bd217b426a87070efe1e04441807f074213a41c1867b110a15243054707820a1c1c0a58163064223aa383c105094a09342e1861712221ec43d687170b6a24546dc860a823f23dc6e0811f104e110447a88fb10fa334437b82ff0db21bd4060810511fa169c69d87b319b51466446890d123a052c1908ccc89d713ac279848a823f23d447e8827023e23da12cc0070255047e08f88ef1b82096428c887d19a21bdc66e840b01d2101c01f835d05fe1b6437a80c1020a1e8a28cc2c10b3a169c28c8707111914662d3859d19a21be43628dc10582)))) (q (q (ReplayFast.packedGroup 6 0x3264740858d135e17346e1458d994a0b5c61f83110b1a31fa740c319065226bc2fa85fd0eb203047048d8310a126be42c82a3135d36de2fa8db51b6d31fe740883098f3311463f855518f13a161ac815f179e08342974e838312085a740c2a3121139fe23a84810a5139f61fe8bbe9cf70cbc2a7820a9b6b11646da4e79886210ec50d4e7799960a8c3678a569c9702740574b1583c60bd22c6c5cd1aaa1842105c20b113a163410581691c9621144d182a306161864193864d05e6151c05f8997131e169c05b8b3504962c5273ac4ab0b7139a615185c10dd61a6c66982790b3a08bc1344e4b908a256c151843f021a23dc6c186670dd61b145be812b1c2b13546bec0791af10d0e1a18bac8b1b082c0b489d11291016e25d805b07121632105c20b02d235f47254d9d88ea090a6becd7d062610dc70a884b1b3a169c4214e4b9afa2052326c3270c1d0dbe1ff840b080e1b9c06d836f00c6130c07686510c99385622f86f5018236866c188389b3b10dc193845f0b821be437585d9053a39426becccb0df21bac5be8cd3086e170418982a309aa167411582c11b8927364e681d899af18646d045ef84520ca42f74a8189f20624132828703a1082e105816893a30ca41158313055a17ba292c525091527366bd808e8417082c1568313139a0ca454049cd855a0c4c194861906aa08a4007420b939a16ec21b845f0dea0304189820b19ad273621b845f0dea03044e6831313a2335a4fdc2c106a5274630c843708be1be437586f506ea030418989fb0b4e176414e8357064e27424e6c313086e117c37a80c1139a335c2dd820b886e117c37a83750182082c4fdc9fb1af9082e30c820b13a11b5e2f986d6939b10dc22f86f501820c4c4e68cd7909e22b4160822b1ca2237c66f49cd8626273466b843708be1bd40608d7d8626214c45a8cdf0582394266fc3191c1224f266bc313139a10dc22f86f506ea03044fd4a2b84a6317a4fdc619064e183c42988b50a6a151c08287a9139127364e689d1927a39d444849cd886e117c37c86eb0b4e176414e800f121708a446fc619064e0d5246ac04b031202ba3cec3bf1afa0ef20cac2bb028105a64b689a7032a05a43ce88e28e3305ac07e87188f3b10dc0b588df0b4e22c463088d4856f17341948113056e05ac365813a82d305ac07e8313058604ec6ce816902260ca4365ce1506a505a607e816b08b239b43ce89d113f61704086814b0bea0c8451683ff086222fc33286cb02d20e040588e4b07fa02dc1f78a2a917f0bfc66e84310b4e101c66b85de91630da466f479d886e39b422f86f5018239a44d88e751399065648588231cee22c447189a7087e117c37b8621117e17d42e683290f3e1e7446f82ff19ba169c53e85fd01ce144411d81949cef238c41189a70f6e237a485c90b133d26fe25589259ba2184a485c90b134e10dc22f86f719ba26fc0738a7d133108ee1568313044a06243aa8265042e220c11d809d124939d621b845f07fe34ec2d38e70937f266421b845f07fe34ec2d38e71055a0c4c2e883290c4226fc48d8e73844a0d4a738c6f705fe1bd422c814b0bea1b2466bc3cf0bf926fe156800f044a0624727826d08e612ac71d490b934e10dc22f86f90d8a242c0738cdb10ee27341518a9892170b044cc83131a92211c2e887b7137e242c11281891c9e362c2388cd71af239be03481a49cdb0c9c18582f502d603f41618dd71b3a0d4c04e861303ee2a72735c17704c939a66c1895c9ccf2a64732c6cf1995398e17d817e8d6f1adc19d4e618022004c05c4753863e04141528d5119a61d243a980c10d7a059c064833c8253062408385c10dd61a6c0948cd304f2039c2ce822f04d5397e65c8b4d080a32aa72ec51d0c05396e21f82a50bb9223e5ca8b9305ae2db20cac195111d1d460e7875103a9318607e8e4a98bb02b418b80ff02bd30d61578189039d309e6138c3518c20b646414c2798ba30bc16a8c2698bb0b8c16b8c5c9cb30d942144d2d884234b2072c23f021e03926cec41f1b390a660be81790531395e253863a98cb30f463282d91921177e1ff86cc8baf175c20785de9b6b052c6da4ce38862338a3c3c26d04ca165c12147858f0a1e1c0154e4b811a36c2719c2ff0db2169c66d80e71c95065628e888a8253041c2e0843f0dd61b1434d8b7d025209f426a8079032a06240e94d51887e35426a4c4351a91075e16681d68a5b142c2964d79858238ca188c3111af1350624a818090f30edc43c4d3b885a34ea5bec43f16f91b5621f8d4081bb100c06e440188021b52376c4010dd9164e2008592879b0d841e6463386be18ca326c35f0c990e261af83889ba701cc6e94ddf80ce377a310c32b0c4101d60b7807486fb05ec1be4d27885a349a698c2411a61395625a81649ca71cbc2b04e51845617be30c83548b8f171c2f7860e87bf0e0c1ef4413818211642fa82ed0296104c3644621861e1882727c26d04ca165c2dc4e4d86ca11145bcc5c30851245617d89148d1f1a3c198833316f1392e2fe8603089a0be41ec8e498146057a723c30b064e0bca291c0fd0a4539162d38cc49c870c441ac4e41859e170c30b8de099c7169c6714e3f81fa057a659ccb118a2154c65941d7845613dc0eb4e3d84560d6271dcdc7042d0d8e221836306ca13e466a4e3986ca38d62e68e34860b) (q (ReplayFast.packedGroup 6 0x2a7c02f464f8c9e03b20c3c2b1030d361605f8b049af7213c07d88569adf12846644d599ad60a9441f44b5896a058a07dc2a101f5351e11080b71ca934fe35d868b08b91a762e0810d04f236cc34e418383061d4a67bc5350a8e0f7c4ab4cc58036331430e4cf1863e253a677c4111ab10f9e1f38428988734e40ef4b11820a058250dc601089a0f52491c14b063a3752487c31f19dd20be21b82a110591b961b48cf08b1b192c372436f858e1632011c023132d05d616382688047248c50d8023023605d44cb831f05421704218890f06dd05d64a48997162220bc50d843112b625e40ba89a2905f20bc50d8c4305422522678c431080d0dbe08685c108b210c42ec87490e96030434c8cdd06de059a417c82f132e248e2d389a2905f265c62180230886286c218892319e21b4c2ec82210e9225244cf80c1011a043427c882f1c3a059a678c5c11291310e621802296230554011498f933e151c4c74a83959e2a0c0628b108f4b03f418787a499df0434713436f84fa09e405b836e9253110c04682c703123644727826d1b1624a2676c31711dd33162b78c7d8b9a0cac3094c4381fa1b6a3b1c32d0c191b6e089808d057633820cac113032910ee0868836873b10ec1b484070ba60e72369cced0bb10f2605a861e82eb05d432b436b847238ba0bac17505f60c740a587590ec21d8c06084130da61af41768165079e0cec20b836181920e7a0bac5f505f60c740a586010eb21d843b180c10d4e104c36d86bd02c605940ba82e706c20f1c1e4833b0212042c06381df07b61a1c1b58626987f0f1469f4c278db20bfc6b74b9583c60862540c0a31b5127ce0558722939b33e406849378b9a182a48cc6cd0cc9017e02f8147029218ae315865501d91d4e2e082a10bb11a6e25184fc8047008c4224659854a1bac362869b16fa334c718802d04f209f42c880db046e344c67a40239436008c4d1847b9292265c2d3875282ff09b42558e4e8047188450d82a50046174423d865902fe05b41578b9f172a187448c818918ba089c54089cd0b022e6248cc9371cc624620bfc2f902fe309a32cc10501ce295c32c80c11c1227fc39f89f2984f0c5c48c4a1b804625aa491c31f129111ee4b5831d12b50bae1528e62809711c423d4023809605ac16180fd0626008c1ac8dd70e32310c2e881bd1cda0adc61f40238626012c0b5832f0ba2008c07e82c30e32375c03c8e6d0c320adc0b48c7d06a61824175826d042631840e28a1d07fa137c65942eb946216746308431143a0da426f82ea88eb0fcc2b783ee815f026c5b1402380960b0c189804b065e174407e87191bae18640b48e6d056e31f4491826904da084c613851d008607140578023048611d431d808d07fa33dc72f8a1a9247174407e87191bae31f461385d118fe147402180fd015e008c61f81c5011a0ff467b892298fb310c0de8c3e9887010c0118225015d30fe7278d9d04c9309e04181891c9e362c2388d46917f11640a585f5117d2dd60fc852e96c7019405c485985822162174c36910ad05d60b9817505d1012e02589a29397361413349af813602e248ec9cd010a076246ace530ebd220e19383528097012c2d389968eaf0ebc3ab4349886229f20f5c1891105012e02581530096235428e854f01ce07ac1a48b6305820edc18a822506a60ca41938609135e310c63e85550bae1d2c66e82ff14fa17f42fa89f286930b041898359123a33120f5c2c10096235428e854f01ce174463f8481062609540f58329064e26bc63d83491d0d07ae1a982f3044a07ac6138918935f26bc5ba85f519c6272a5bac9af054617d4671887496c714bc5e64b4f808212846de837295d7142c294447b88f614a254ec50b03e124be5398cef17112356197820a90b308941ac48318bf632fa3d9c41f08420a5a1f0c0b707c1084e109852e890311cc24085b886a323547278d8b04ca074423a82870485012e16083510f66012a404c2070a5d1ece189832f0f3b09b436ec189001d16360c4826c86a30b042e883131cf631fc2ce804b065e082c28e8351169e326436e83470b1a0b4c17982531c9e3024246803d04a233222c6c5d118fe16742c646dd98f60c4c1aa8e810f6630fa1a8c5d1062639ec63f804b065e0d2c1a8800f0dba0bcc17a817d04a633c411f81e31c9e087423b80ad005635ec6bc46dd865e39ec02585d106260d440078c7f0312393c0cfc19f042d08ee0e88e6f03b1067e2398dc680970b04197820b0a3a39ec02583131d09012e0cf823b06160c9c0af82f506a602740fb80af009609b211dce7b065e082c28e819f0f3a0edc11d887510b20ffc2d385f51b6e17f43b086dd080e0f4457588091d0e20c4102826c90130c54418423b979a169c404880b17360a8c4e5892f0652173411d479d8a5e0c540af821304d9067e2e88e7b065e082c28e831302be31fc73a819f064e0bcc17a835319e207dc04e8e4b153a010c309841f0f3a39f20cfc5d118fe16747438349033e0894418419f9cea174463f851d1cfa2e6c1518b3d176e048401f8a6d03622efc1dc8bc709b625245b18bb117520a4c1298e4f16b208942398cc903d619bc5ba8d2b1a2e067a743c51d06a63a045cd4e758962370e026863a98ff39fc73a428b820a3722144c28b051210a23aec75d0d5530fe63d8845054625222c6c51d18f6) (ReplayFast.packedGroup 6 0xc642fa835f056a17f428e89430f921f1c0f588f2856b02c42d38983056a14d4309842307e50ad628e8d1f0ab203246a7411581f2045202fc16b00be20e20f5c315056a17343aa81eb137e11b202fc16b0646017c4b0446d856a17343aa8315031207ac136892501ce128c1c2cd7d02490c8e197838480bf10dc22f86f90dd61bdc17f832f00be334c4aa851d0bfa180c71283230d5e11b20f5c1eb02a202ac056811500550e1e227851d070e0f5435586c306e50e1e228851d0e2d0d7e0b5832f086e0d7c0a583870416287c43680b7020a1d1a1c3c14b02d610dc22f86f501820e1c29b887310ee21ba29bc14b020a12040b04387886e117c37a80c10df21bac37b82ff06ea052c0b585f5070e14dc2fe851d10ce02dc0b0841708321d6c1f24537886e169c438887710d10e1e0a5810502c202dc4c088bf13190d7e197835f070b082c4f3435f9072258421b845f0df21b1437586f705fe1bd41ba80c1065e255c05b810502c211441af85fd0a3a27846b087a9082a1d6a1afc10502c2051c0a481670b4e167c2d289ed1ac21ea41af8387070a14dc3f586b08e2701fc3894917862a07aa358cd030c5e1ac403e86d506451d6e3ad85d49227360c4a543e38c16183429a83190e760594227845f1b120f8a43bc45f0dea03041ba887692231734194861090ef0f1405b8d8690eb35545bb45c78b8e183242dc03309363322429c49b0301214615082a510a101de0d08076909b1a0c19d48358706117439cc6f506ea1ce2174c2e910a9039607b80e48fdb043418f81668f7b0c7c49e47bb9b7e157a19ac331066a2dea3a4c0c105d91c365e28609175d1a763478ba08cb305f40bd82f08c5b0c8434b462b81fa0c4c6eb45d7886e082c28e845f184e1bda2dec0710c5914be2c1861c883726ac3db89e282c710c43dd4007800e268c20d852f000e33c40b182a1129d058e21b8007129e20bc34e818301fa0be40b1452f886e001c297873b063a052c6678e0910a514be003884b129e14bc3de899c8837106c07e80070b7a0c740a582b1030e04ec20e844300f2267466886f50df2030436882ed02ca105c058843712fe02dc4ca83a107e6137c2a389a68b7f33e406945bd82aa2582240c0b71329106e310841a88f727340b2441b800e25844258351863a10dc39d8e0885d7169c32b4007800e04a60118984800f001c09482eb02eb03ec21b845f0df21bac37a869901821704150817485d7251c4a18d4918c225020bac31f021a1a740c18ccf04fa17740b3859f028e017425e82371a26066a07dc0fb05d5058e117859d02e904a60038155000e04a420d81130562173414c826f05d610dc22f87010c961af437b82ff0dea0dd42e880fd0e12045462e83170276110c0af8079014602ac23d85a702c60cdc06a4163865e2eb42ff861d089a058c19d8ba1043e0d4220dc26f05d623b20b1c3190c2633dc4a941298252106c17c85d1065e0ac45cf861d0226173414c826f05d610dc22f86f90dd61bdc17f86f5018203f4384811502be317409d844301560de45cb835d08f6169c67785d90bae2e742df85bd092612040f88b6d0c560c640b184510e1a17f2315c68f0ae2184a23dc7ed1a95106e1588317172504a613782eb122e169c07e8917086e061c22189111162244a02fc5a712b1001e20d800708f6214402f8874800f001c20d883700be210a003c41b000e10dc22f86f90dea030434c862b086e041436282a502562a6422c85c1063e1edc094462b854a10dc22f86f90dd61bd41ba80c1128e250c2d38d490bb2250420a86e31ac22512297c1050b820c7c32c441b800e106c310852f0b9a10fc08282a508be1be4362812b00f22a6407387010d7a398c08a862b05f2057c4768c5d01561f0c3e0802b044e068461a462b86720c64309860d0ade2e9418b88ec8a5f18841528e6312b5106e310826f108a20e4175c43708be1bdc17f86f50d4e03040a5831d05f61d22118c03f0c5504a654f841a800f1744197861d025210c42d38bd518fe2f3c003823105d614bc1528e6313ca060c4d542eb8b4e10c451e851d0046117c69d81831ce226c2118cd590b4e10c451e851d0046117c69d8e71106a216a003c5d1065e187409485a717aa31fc5e7843108b20b4c1758877061e213415281050e7e2e7c07380eb01d2096c125815f16ba2e4473a81ad09362eec33786770cc20dfc118800706e1213602f884c90ef0bac2e8832f0c3a04a42d38bd518fe2f3c218851d0046060c4a542eb8ba20cbc30e801a825304a443b82eb0a5e0a9473189e28a5f213407d885485d71744197861d05d614745e7852f1cfe35ec1528105087e008c22f81890df2343c5ae86c5006606b452b86750caa03c406b80db04862e4243bc5d1065e18746ac81290ba20cbc30e82eb0a3a2f3c2978317175a0bec41a885685d727d41758876906b0a946b541298ba20cbc30e801b106a0c3c1db886914422704152845f063e249c37c86ad02520cf241ac5d1065e18744cc851d179e14bc1868023086e117c37b86f9178a1b643628843054a041452b80e702be06241fe80a316ba0e5c5a783da8253087c09447498bea195c20982ed05ce059417286010b3e140c0848097188608d23a1c6bd0675017e2d3843107fe11642e082a1063e04343a98743106a1d241ae803f01821a643738ccf02ce))) (q (ReplayFast.packedGroup 6 0x300c24c8bfe9267128424d8caa8fd736cc3b046ad88721ab43f5492985a20a3a493c0fd124b0b2c2d9491d81f6001a478c561110b36cc39946b7820e0a8c093469d8d6e2452347c5b70946070a19ac69d0d1e0cd45c948778b86184243ac5051bf521ce4378ba105aa0b8c5b74871894e370a437c2d505b22dc2436c50503c121a66858cc890cf3804664484f893633243378d170a0a18922ccc5950b3209aa421c591046920be0cd800503bd1fae14f833e8fbb0a7c44247d38a8e198c305473d887a1cf23e3cbb31aae2e423dec44107f91ea61e98dda8f4711846b280d08f3b19c46644771813e07c21d0c411082e0e823aac8fb041221f22ecc43f054a17623a7c50b05e91d1e1f683f1072602e22f4c4450bd100de5578037155a00fc5614037806e00ec59f474396b62cdc2028b5481df1d3c077440d8b9a184a15ac2b50d210f9623683e50dea1032017c02f091e0f4c1cd83708e770bbc0a24727859a38f219fc31b14ed09a6110833f08c108261348209104d09a647e88f501f610dc2d38c6111e222c44794209841223b447a862111fa1edc47542098296082431688ea841323f407d814b000e23bc393882704121a5a08fc11f04d11c9e08d8827056f0c4c15b42098412169c47a42b781fa0ada104c5f511ee21f40038ccb11de1bdc10482ff0c3217f447c851d11e5082618c85f505a60c8447582090b9a0b5c43a86108e2f052c18e81648e27044c2e282bf05311b7e18e85d6881b059c208845e856b0dd406082b487cb19a439d86df081a0f92385c06d0991158e2168406886310dc73c4409885e1022192c28705de0c942b181f0854f10c415346e982e61c2a36ec2c50f450f2605983c88d870b446f046b1853a0cf2357c31f0c051a0604f8d068cb702dc2eb846106321bd430980c106ea14d46c043e38c1a0c6405b83e3082210346af844f0cb519462e186151b3518ce3a187008c630ed4024837b096217aa2ebc5d708c1180e66885d788da1bd22cfc2bd0bd515a62b484608b271b3c09245598c2a006a2a0c439053e20b229bc021004e0d9405c83ee88db0dd406080b702ce059420b8ce8880704140b34389811a0e2214dc425053505861638160873b110c71c4389888624cc0a04361818a2a4a07dc05f1bfe03ea0bac2af03b103ee02f816d073a03ec0ba84371316117c37a86f70df21c040608cdd0da21af41c4896102960c740b28dcd0db626741b0897e871318840baccf1086e253c150882f0712117a07dc39d080605d407d895512b23524236417581f605d449e44038c420e7418781750ba2250c4a388eb1a9224a44a0439d92e210dc22f86f501821bdc1ce89650a6e25a445f8d49080514de4a88d83127d137e1178592873b0c3c4b288ef0ba225a46a4892912c50d861ce836906c20cf226dc2a1063e0cf226bc22112b911b636d895288931884476411f823e099221dc0a31c3d106e0be8e6a88071b6c4ec43898b82043437a86f901821a643758d8302ce09f42ee830300ba12f46f686aa870f110c66a435f8bea117c0f4860086470624132422b863a1ef2105c405139d05860468ce080bf05840b5832f00be153c105883e83d702dc1ba80c108a211346c34161862605840b5832f00be153c10581eb04560b0446f841b13d507ae0a586970642250a0b0c9d100bd01f603f845a80bf05ac03e832300fa07ac02f862106be10dc22f86f90dd61bdc17f8cdd0dea0c9c0b583870a6a184c2dd85d50eb6137c26b84db08a217cc2f883890892213c0868160871310dc1ff8a7d1a760d7401f81610212043407687710c621ba20b0c0c108b21b9c1c48160870f05ac41f843b070d0d7e03e81eb0b4e05ac421407d886e117c37c86eb00be05ac197807d19a60d7c105862113890e1e21b845f0df61cbc37b82ff065e14742eb8d1f0bfa11446ae435f80be0c2c19382f30c4210dc03e81eb08be1be437586d10e26100c66981050dee0bfc36c816b065e17442368387137a270428e85d71ada1b741af85fd04aa11445a78d5d17c511b6197846c88070a741a785d90b7618321c3c1eb086e117c37b8cdd14fa039c1c34389816e02d42a083890e4d0e1e03e843703d6117c37c86eb00be334c185832705e608fc31082f51c3605ac19785d1001e078c1c3818902fe08721c3c32f0ba2028c05681fd0bae362c3ee891d005501f60f5816b065e169c03e820b144501f602f830b064e0bcc11781eb00fa0b4c0b58621070d01f62d38105086e117c37c86c50dd61bd434c80c108b21c542e082a316fa1b5413d8e6719ea135c03d807d0cfa1a0432880f10806051c3738161016e18ca1c3c5a50b4e167421b845f0df21b1408286fb0e5e1bdc17f86d90dea030419789c10a3a1b74160826d01ce1b8409285d300fe01f42b08387019205820f5c16b03d6212a15ac0b71b0107ae66586f90dd607ac15a8cd3129d11b6112800e86bf1b746c581d903a2021422542b58582017c0f58ccb0df21b1421b82b50546253a15ac59d061605ac1978a9901ce1e720f5c62100bf05ac02f81eb109610dc22f82b50ded0c8e197820b10d90ad641f88bf108507ae02f8437056a19cc6c18e090632332c37c86c5129e04143ea87d303d623f215ac16b065e0ad41058986856b017c0a58105086e117c37a80c102c21be436286f705fe1bec39786970642) (q (ReplayFast.packedGroup 6 0xa401380210f321d34310878483df09e4121879f0ba2120c24384770f3214a40f787a10b72391213cc7cb0f361e7c12180310f1a174413c879919a21bdc36c879703de1e8430e83c507b2336c18580a301ce375a13cc0310f1a1e6c1218767056e00640148027004231f43c287a10b820a8c13c42b78f961e6c12180310f1a174400c8029004e008429a86090f2e1e8430e82b704f20c2c15182f304721e12121c2430f990ade20784150e72117a121c7d10f96090c08f8e2d0a6a1f2c2e186150c1a0c641f28797123e362423042758e02192c066424387f2008401380bb0f96120c23b85290b86047c59482430cb61e7a121c65b03df1e5c28e87a0827711041df411f816e1e0a018c27500620a5c3c140318f0603ec21b811f02760b4c0148487048600c424180270c322e4415b831905aa1f1c5d6831503dd0ade0a58dd50f9504ee3c1811f0062186407d82d30906009c19481f117662ddc16b83131759047e3e787cb0f9a1e0c21b811f029634cc37a86f70df2030417f86eb02760ad40f58dc908321df43ad85a70ef104ee69986f501820b3a08fc03102760b4c2438029056e090c08f4279886e117c37c86eb03af058c3cc403185b6075c018839d04f100c616d803104ea1f143e5833f101a02dc38b80c10d6a052c18e8d4704420bec26d87e2867f1e6c16dc03104ea1f143e580190052009c010843705b6117c37a87010d7a0d4419f879f0f0a0884150833c86a30c74236433f803200a4013802106361e1216dc1d7073a1f143e5835104ea10dc3e2845f0dea030427687828063075c1b2803106821f2c3e282db067e0d4636f8766867f1f1413a82db06a20b6c3e28275086e117c37b82ff0f420bac3cc42db870600c413cc7c50ef609d415287cb004e00843cd816d017602dc1578af4806309d40eb87c500620d8c3f088511022170419f86b90dd6058c405403184ea075c3e287cb003200a40138021086e0e0c018877308be1bd406084ed0f0900c62a7839706360a842e0843708ae0d6c22f86f50df21c0406086990dd61b1435e8d830ea6177419f833909221d9c08386d50fba2a7c13e8279006212f416e82db0e8a16841ff83cb0d910e0e1b181d68683110c71a42cd86361d2a14bc023100509d609d87d0849f0a7c39e41d78f8a04ec3e581d70ffe1ff43ca84371245075e0eb824f0f961f1409d843508be1bd41ba86f705fe0f141c187d50bea0bec2ff87d10faa169c1f08798849f075c3e2813b08ba1bdc17f88070bea0bec2ff88050b4e20020ebc8030276203c011879a827709d43e282d3027615a42f685c30032008404786170906121c014802708fe07c41278243034a075c1fd854d0c2231941a08bc4849f0b3430b85c30652244414b8c710bb6093c6dd45ed8276170c30b86dd0ed610842f6848308fe13dc2a6476b8276008401482b9023115a630b85c30276110472c85690dbb00a40108911023115a62e186dd18e112d6220876a87bf10b4458433b974221bc5c642cf82960a2a09dc3df06260f7c19d84b501fa05ac16782d30052121c13782430276071413244b59c820f7e19d82750f961e4c3fb83210bad0cee222827506ca0cec71a87da867711141b283df1c6a0c643e580190052009c010833b0fc10f7e3e586cb0fc20064014802700421e1415a85350c2e21da19dc5d70f0909d65b882750ef60cec328880c867709d45b8877b067638dc3f0810d02960c7440882fb044212d219dc79b04eb1f2c3b782750f420c742eb87ca84eb39340808365088a38d42e182fb0bea115c00c8029004e00842b487850636118437a86f70e021a9c1ba82ff0d7a180432b833b0672167414e85e90c2a24a43cf87990f2a154c1ff842d07060f7c373844f04ea0b922b4c56905d91dbe3b78b718f96115c3ea85f50f060c74276814b0cca1a5c40583ff0d9a0f14401474b82961c1a29fc1630b4e1d2c17f8656823f0c4c24382c301fa047a29ec5010936147c6858ddc88cf14f4233853e8a4b149c2924b6f818e2c6a5b6c0c714a12d560088d288997041c73b41cf839e132c0ec4b3f88220bb2365c3130d952cde2958cf48b4316a42d08cae8dfb10f437e417982f205dc0e8450f8a86143a599c4ed1b0620a2367c6cf0fb9187e271870f1a5633d20b9c173012e015c30f45398dde14e2561c3b106f12ad606d8e0c955f2f54556cbcb0ba62e7a549c397011d1d1606d874494ff01bc05e4143888a0b440a14a7d9a7e0cf219fc2a1067d276e18f832113b529de2fd83da94af0e5c1b48abb1b3e2ed2225c1890895288e03f80d49443052c34b44698882339a11acd2d028506760be81790525002e005800504e608d4234819c905f1304283882e943f287c601820515c9287e1068207158918966958d1719f6119c31249eb965a15cc59949e3964e29641cd8b2493b330e41cd8a7e93a303ec0114925894614a207bc10f01ee24924e6c2c91b751b2e0b586ca938b0c7c18e89b2938303f46d849bd956a0314531422b845622444d8c31b1125263668880a8927f254444a8321127d1c26089832c8d97044c16187090e32107c36548319062330a4c3cc9d0ba632524c0cdbd06e1112e1128d7903a201a4225492b962a00aa34fc44505a224aa09cc2ab0d3e210a099c139026610a24abc0331bf2251e2958cc8928b126c6ec49339266) (ReplayFast.packedGroup 6 0x17aa24fc5c30c2512460b58bac890f088431940e381c60462218c23f05e510be1b483da884f023427d81d8883b11c468243fb864e0c241f6c22513f504fe09f810f0f0d0cee3da8cca850f0cec439828705ae2daa1dbc5c11cb50ece120859a873b369c48a427584ea33421adc6c506b6039c1ce4391938a22cc18d88c08673052c18e868306710e2622085c30c2a34021a8c43d0da21b146b3839e85c701941f582e2868f1544701433f893200ec1b842e3813e02f215dcb8114d2032c55d42b782f61cec70c4283850610a2121c24315750a3e43c83b7085a10cc43d428790e62e2a13ccc8518be0b8c6184247829618b20f4c1e90bf908b621b842d1469084e18e831f1369080628e88d51229059e110888a82cb126c434852082b30b246e0410d893e3322085c2730982066204dc5071bea155425c86890de614ea048c54f042501c60248e20806f026c6834025804a121c7308347017e087c18c80b102ae05640a9816d006e01c411685cd0c3a09e436d8195037a0aec143832b0bd618c403c839504361674288828f0122261408588d3117a2374466836905f6321a085c5bf02ca11442fe87610c92034a048c9ff1462239c50b8a27143a10bc38b83691aa501c601b8347004a02fc10f80b10b0e15c41f68dab0c2a107418c8071134214bc4d0816d130a054c048810b0b1a034a085c9d1023e1412048c079032901c60b6815300e210d422f87010c96034c03c82b11b2101c60b6815302cd00de1a3816d02a605640ab802507f6121c73080bf043e0c64058832d0c0e182470d828707da1d1c6d5841d084a0e440388091013e0de40d282f7006e15f4716810b021a059e19f828f08c201e43808d910d7a1ac2086c43508be1c04325821f01a601e46c8829d14fa23bc123821a821705b40a9821f130a042c03c8d91053a043445788e5023e1704100410d93a2124450a410b843e034c3218227018223bc48487ed111100de117821f045a187416885eb1b1a167412980790cf600dc10d83b309fe1444147898512f2034c3228cdd021613cc516410b8c961cd432282ff0db2158426c84dd0216239c46e83691ad9042e32180c10c92059c0b284190216042408684510dda1f7c317428f8f6a1182143c15307d2161c09983fd0c3a0e24672828e804b0fec73080bf068e0a1c52e82b70a6e0cb4169860b084e10c405c80250136027c0b6815902a605841bc83fd0a9e15fc28787d30a9a0b1c1a888ef11fa0a844818909120e3524480454d8326086a218c347050e29743058427083e01940b681530a9a0502100c43104021b4c4c289d111991536163816c8a6f0a1c52e89368a5f234c4e88a188a0b274437288dc856f0a1c52e860b017e0a1c1f48a5d068e087c18c80b1083e109c2e185cd02a605b428282b7053a0504446808d044e373a282c96f1342118437a80c10fda2532279c42f0e81124619e86b50d76030434587ed08c2274a15bc8cf056e239219fca07141203ec4624287890e0d1c05f816d058e0cfc143830f1c36188407e84f30a8e08b40c4826505de34dc24844f38c16108c1f6449184da152c2a4867b02fe0754057821a850f03f41968bd70e12124415885470a9615246f18299045a062418b826d04ca0a1c11e81d5091602bc255821a89b732b465d83d315cd0d466158c7518f60d445694491926e0cb2243c0bf090e15b42c283ed0846160c3054487868e08b418b8153090e0d1c0e481cb02da36440df822d017e13c427d8da30172026c04f83fd043637441f64487868e05b40df81c9039608b424384f319c2109c03680b90136027c10d852f1c55121e0e481bf04ca12441a3822d05de136c262848689b70d1c1fe816d0392072c6c883ed017d12461a381c9039605b46c880bf1b9e0d1c11684c51bc6121e0ab8cf2890700cc0d68639010111fe260895688ef19c4236c03303590f962808dda86cb0f4c14b40278a0e02546fe862303bd008600c83e506ca009c01080b90a8e0fca22bc5a70dc9103e1cd8a9a87cb11dc3e7801906ca009c01080b907e61f243ea8dd10a3a0f921fdc027004202e21f2c0190a6a0fec37d872f0f4e1bdc17f85470aba087c1f2840f049a1f4418483270f920b041a989d10f05103e01381450f8617d430087a705f23a0a1fdc4610f990f963e282210f9d0f8604d83eb14fd097e24784b904be1c0c27143d98ae624821e5c22b127d082610488f680fb10f403e429780820a5a1cec43f0d6d0e5604f8b6287070c7c4d843638c361c9a1adc1071cd10d5621c86e086a31414374433f8a6e0062185c43915310c1e110884c85b7052c17d884c8587088415bc33d1b4a1aea14bc4a1130109e6222861c84872efc1e98bb4844700f443341ef844634840cc41d7872e0e5208fc8dd11ce169c47240c391a2232c2d388ce8177141c16c81dc80bf06246c54031996a32ec2a88cbc803300c412180190186017c010802701761f2c05b8dad160a18641fc40318062030e00c8297048500c61218019123a1f12014c5c1020e1b9a00cc7a10f961e6c0f7827900621e3401480190042009c15b8785048610dc22f86f90dd6075c3c980c3023d075e2e082a103ad047e30c83270c9a14d4161830706aa047c4f542b784f200c43c682430f4a174424384770b7109e612180310f1a1e6c3b387a1086e117c37c86eb0032))))) (q (q (q (ReplayFast.packedGroup 6 0xfa656783e918b50c361868a5487ef2a5c52a83d315490fa61e98c4e87cb0c5c43e43dd862e23da175c57d0eb1096621f82a505d614fc3b0841904b10f660628ae487330c4c676437b8b82058a1b8c5c119fd0a1636c82ff14350a0e142828286cb3234545839b190d0d1e0b6815e8407080c532422b8ad608aa085c10b16f50cfe1cb83fc85c7320c0128ba8845713141a54203956e031457b41718aa605c2033c0670e4907fe6918de683db12044514137826e04c4214410b82162bda0e0cd17105d05c66918dfc8217032453240ef872e0dea05bc9351be5026e290871d1a120602049c041012501862868060812734246b7406183ee07b2017c02f02ae2eb201dc5511be100be017803b1916026c01d8c8b1a362b645478061016e2fd456c8093151d018601d8c8b005e018404dc3b11921018664c803b19162b640178d1b151e02dc5fa8a8f072e32441d78c95018a2c6c1ec8c9b0aa224e201dc02f00c203bc0858ad9189600ec64c8c910772325406c8c31012a031c58d81710136326a06cc4af0a1607fc298403b872e179424c833f06fe00ec063871f1922025458d80d91861042e07781bd00c103be0308ad9005e0e5c5fa84a101de32640858c4b19220ee464a81a90cf21bc40638df31636326c0b8c5671241042e56c802f00c203bc64c8bf5192215fc5ba8c310216326c03a866f1a56345c41781b1182d042e1ec81b11636305c028c6250cde01d201dc03b00a103be5fa84a100760e5c6de833e81b30ee41718c95068e326a030cad9151e018405bc0cb1895018603080b7192215fc40440b780c22b6401d802f072e32641e9833f0d8e19040548095186207cc4794061951e2b64017839717ea018464c80939922024c05b8c950c2219bc68b80c516360f642d58c9b1bea30c205bc57f094614b461880c507f22c6c1f581b30a8d01861b28bf4805f0dc41158371005e312c56c83e50c92130c2a78c910aee159c64a8c9b0926018431e82030cfe325425c81c1035631bc2708c17021628ac4c34061808e031c58d8d6307ee06ac1ee83e9182e046c01d80c71636019424980b7148a291c5d68135026e04c45a484290b7613bc05284610dea01846f9870f0dde119a030c17106ba10d41cc83690dce018406c80ee89df031c58d86850151130e32483e515b20dc40178c4b098619bc33b8d170c7e32442b38c9b018e2c6c29c80a51bea13ba29cc03b018e2c6c054809509df0e5461844c397ea128401d8cc887cb2b641b8802f192219241f28c4b07ee2dbc0e2858887cb192456c802f17ea32641e98c4b0a9e32441fb80c716360fac1f28c9a86e300bc625863315b100be32484c3005d01464c68370805f19242a7802f193232442b98c9b0a0206f45fa8051045734f464540518f522b62017cad90c9213bc2a78c910b0a15cc64d802f07ba0fda017c501192a12e4547802f191601445fa885b0a7219ba017c501097200bc29c86c081270254049822b186117961e98c910762322a2a3cc9b004e305a289c2771a6913be64c84c38afe32421a1c39707ed018e26180630335086671685450a8619ec6988525043108ae2d58b1a816f08ac44e80b71636398405f86e306f20d0c64540b78a9e261401180b71c5a26821a5c3eb19d508ae115834b113a13bc4c28023134232442e1869f07f90d2e44e824d06810d0e4c2897906d2265a115c22b06860d2a248c96711290d2e2f2865109dd0d0e1158343069612441fb8c908923170c66b434b8b86144a1a1c22b092222741a5864d0a8e0d0c4d045478a9e24442a380bf016e2c6a1a1c023068519364f2802313f90d2e1a5886a86830d044c245e5913a2eb44d084b593a226121a0c023134108ae1158491096908ae25a85e5119a32441fe83f907160d04196822b1909179625a89850046267c2f2864d1932196c51c89fd04420c7434e465b888a1412326c51d1345179650b85e5142912d644e84b509dd179628e85e4896b19345138023096a28e2326c32f0c9a28940b48a37096b170c25a86488bcb179464c464d930a008c28e8c99134217962e18e2b0bca1ef464843438686270a324c3fd19210d0e19082a30685191624a89468c730c744ae463381962a3a318c14b123113be0b68bac869f21ac410834b804621ea1a2c07f087a1b4436284ee86870d2c1a7834506850d2e5c98c6f069631a21a7c34f190913be6a686fc8317062c277462d9a1235022eec5c1054217722d0c2390b4102de05b898e8c47088447c43a9875213f2241c0590905186e6e981d485b70c7416d425f8aa2097a0acc5b702b10d1e24783468c2300cc0c8433f87a60cfa2ffc04d0ead00662a285430a8e0064245444b8582112a014c43f005117b641989bd01922db2186c0c714b50ade38f852084330c3410e82190326078c0f282b685870a7c18f82c28bb7151c716459f8b8a167a1b5c2af06d5166e2cd82668b430c342d045bf857a36ea2d0c1891c5e166e54882648b1b34642b0458383460742277c47109de08ea1a6c7131c6e36520c6c2b30c2a070c2e4818c803f0d3422f4017803e005c0478cd88afb10443a4456d91860c6c45a45698b3a39722a6c70d17810c8e18683228a6f05fc10b452f979e083455f450f8aae2ef2282c5c30bca38aa1abc00f06ad121e2438460896708a4721434f869e2e82254c4a90966) (q (ReplayFast.packedGroup 6 0xc2647b824d0ea90be61a2845c85d7005c5d6418f831e13820f4c42d03d10b0600b815e82270afc222811301fa3634160859d0cae23f2160c26d038a167a0b5c6150986273209fc24d058a185c00b80fd02d61c642228359037a04fa14ace4901a90a3e47780170c2e0d5a123cb350bf62cc2120c2fb067108a616482f8844b16742fd858c831b01fc0c6845c830f087c0c38cb2839f082447d419f98a211f462941878aaa32da0b4cd55081904a60c38b950e450026004812902d222820c3c0ad13e505a60048169025226820b4c1690013061c0044169825205a44d441878652185c188416980120c54160832902d2185c6b44169801205a4094832919961be436286210dee0bfc36c8439020a0c540cf89a5044a06244c4851d08360fec71d80e7124a0e120b4c009065204a43658848825305a44d1812902d203ec45141698ba2002418a832f033e061c0b481cf11ae1474310859b0bea0b0419485d111ba338c07382250312106c298817f1b8d073e09484b5030f002418a819f025203ec0e781870bea10dc22f86f705fe08a42fe85a7113508a61948511044a062420d8e3a830f04a407d832f086e117c37b82ff0db2174445c8599030e14740a883fa839f1884004419f858217ba0c3c4370252117c37b8cdd01f605ac2e882c10b6a22ec2d3840b0312245c073817e82d305a45124129862a002419483ec803b03ac0748626802b13cc2088d988013002412682c1062a185c09487b110b208940c4801502a60eca00ac01d002a023c0e74129862a0b040b584450c5603f47218205027d047e541830d0192032c55540098452268411489490452067c08f82c10012164c0c386670251047e15185c1020e0b0408f82951aa2039c03c83dc825338244ad4009858210ec18a8e4706120c9c17a824103ca04a43cd811f11c63544004807911a613ac6bc419f8452067c422422985d626a417588a105d625340cf82eb051e117c42486f705fe337436c83150582091c18b83250452237c4af432585820c944fb8a0113d2062428e831307f605446bf8e7f122d0fee0c482c104da05fc2ce8917150217f21eec05f1af10c9618a82c1064e0bd40f2844b00be24940a88916862f0c54160895f044a220a175c19f051e0b041ee80fb05d622d441288e119a2089418b42eb87ba03ec0cf828f062a0b0422f86f70df21b6417f86eb0d8a0bac19288ad19b6039c1fd894b0452237c0c98189061d0fee19288ad19b6039c2d382c1031205fc48b80a31ae222aa192cb7d1c2a1b52175c3dd033e0a3c22f86fb0e5e1c0432586f90dd61bdc17f8cdd0db203ec18a82c1065e205c40f85c119b6169c07385d509aa08940c481d102fe0c4c48b821701460c9440e8e5102d214746d482ea87bb067c14783dd1146253c22383fb12c10f760cf828f062a117c37a86f901820f7428c84b31121146618a82c1096608941a985bb19bd12ce1608187063239ca1eec45f0df61cbc380864b0df21bac37b82ff0dea03041ee8315058212cc40b881f104617041fd85a7103208942fa818905d512ce41b83fb1b410f7616086190965067e0b582c1062a39b411283590c32062463083dd033d07a628e81e908bd13f622c86311c11067e11d84fd0d36067a175c75b0baa17f42ab82ea862f170437c8519062d0c2618485c88b27164c4ad45c98582242a2ddc2c10612220a2dac85d01f620622cdc9fd0b3622f22d5c8e70046289a2cdc02313c916660b489e68b272524190889c8b1330dc631440b8866102a2bec8e7144e008c51c456795da17ec577430b9cca0c2a2a3ca6514e217ec53645418cb224aa22dc439020a116a29fc439020a164c6654345868a1be229cc59d003d14de3dd845e8a63005c29b4431802e10c2296c04504d914860be8177062513b61b685a90ac513862db826c88fb154462a443b82fa11e40bb84890b72099a1eec47d083a0f72215c18904d5109e164826c8327005c23981930a4e38ea20dc40d0a1a142410b44118b3a039c13643178df21bac1518b7d09aa0c5a1f2c04915850f7600b89ca8767005c3c3437185a2109a08bc2a306e100ee247803a80ef045c03b436f802e0dba1ccc0170cbd0d6e00b859884d7005c135426d802e09b2133c01704cd099600b8264869b005c20d4317802e37120c3c01706b504fe0c3813e80bf005c02f4313802e166a0bfc01702fd0c3e00b8e4e85f30ecc6c785ea85d7157c2ae84d50a22076421d821c831b0d4437c401787ba0e642708317062623f430a830f062e170c19782f9031a005c1a68762802f2204415832f0236150400b87d90fae365430a85c3002e1d8a0c6c615062e170c17c818d07ca0ce414e842b0bd2167432b82eb08cd0f9618b82f9031a1dfc40987811b29063621c86ad08be119c37a859d018213b43bf8781031a21fa189c31711fa0c4c18b830f11d90c4e1cc831308220b6c1f24411862e13bc17c841102cd13be21c845f0dea0304276887c88571da43b6842a88230ce40a5831d0bea1a4406086a705da1a4c09cc2e50822042409c8466802f13dc00b442b8c2a0b244e6871b0b3a10aa270c313062e23ea215c42b08cd13162f08a88874f10145bf4017855e173430a89cd074e005c261c5b50b6e00646c944818b6a1722233c7eb12750c4e18983dc80a7021c029431386260c5c477891d10f9) (ReplayFast.packedGroup 6 0x5c1fe8ad717e20e5464981b303923054171867d0ce206ea171c01718da023c1718bf0872b005c1ca8a8d17e218443378d2b002e0ff409f8395151a023c3408cf518290ff600b8395151a13ac0478bf107ca07dc3378c2f038200dc60a4395802e072c649801717e2125404781810cde06c460a81c1072a30ba0d6c017035a2fc2171c18505c5023e00b8b1909d2312404780c915190f9600b8518811f005c2778bf109d6023c02a8069182a37ac33e867100ea32242ff8d411925023e00b84eb07ca13bc02184e918922fc42698c930a4a0ff40474525802e14921fec017088e010c5f88217013a00ac06b811b01ea2d1c01e8191007a163a1f2c017191e005c2748c4917e20ff40dc8c93092a0f9464480750cf21bc419f8df287fb005c58c8bf1182a01746f5867d0ce2005c03a8c8907620ff2292c397076212546f98c890e2201043ce44e9802e13bc58c8525151a07dc617827f0d0e19fc00b81b109d1149603c8017163213bc5f88a8d191e07dc617827f0d0e342428cc611192617fc03a8c8889df005c58c8ad709de005c10e81cb002e2b5c2778017043a06c400b8bf119262b5c01c8c150c8a37ba277c0c5151913ae00b8c8e89d337bc60a44e18c123262269c0170b023262261c017174d0506088806702810bce00b82f2896b2a541e98a9a84cf089c0ec401980320b14542423d85660ab411e8266896711e42428529088d12a600b8ba4891733344494231857e08c223ec01715b111c60c4805f03b1112e2f1861c889316741a2440d863210341e54081806602021a6c0fd0699111e0bb817b042d10ee0198866885705445ae441b81aa191c37d84608643106c1c888cf064226ea20dc39113b9104e0a584551b6a17d437a86cd08be199459f441183120052205c0830055101e055802a8537173c14d84d282ff03f40bf43fb8b0a15dc10e42db85b610a21f6c4390d9e332a1eec3c90c9d084e109856c8317089c0c543859b8e085a188c4e90621063e164818e86df05f42cb8292868f0abc1a3436b951e2a9c2fd8aa486c70da453b84f281ff2e0457d80c914d103e607f80f90055073e07c80ff039d0d7e21b85d311e108c62e2823086b3051449b4311857a160a173c2d104610b9630a8310851f2e0455d80c715f504ce099816c849b0a3c4c1419f849a184a093c615151102662fa814b063a10b466882cd06be119c37a80c10d4e104c17682e505ce02640848126830f067c0c38557196509861308562805f005c5d44021802e00ba007c021001d062e0c5800e86af221c0074353962a003a18ac315001d0d26215800e8327064c00742198432003a1a3c5a1001d0d161b7800e86470c8c007433986d6003a197c52f001d017e02f800e861b0c340074329943e003a103c207001d07f60fe800e840b0814007420d841a003a056c0ad001d07ce0f9800e83f307e400741f783ee003a0f2c1e5001d079e0f3800e815702ac00741898312003a113c227001d087610e800e864f149c0074215842a003a0f1c1e3001d0c960be817701fa0b2c1324317897a187a0e0cd2b038104a609080819c260202010c02102510c56010854084530084114421980420862188c0210b8d0c360108524846b008411a4309804234b216dc0210e450b160108db8857300846ca42ad804219ea07ac02101e90a56010866285270084245402b804200aa147c8dd004628ba0d1c1a30525093630785c30c3908c622285ea842f085c007421b88e22aa20e7c02102f61ee20e1c8851a3d060e00b834682d30c6430685cd0795059e00b8e3e80130024007413f8436003e00b800e824f381c69c8842822710dc0c1400f90fa073c00788f70226049c47a8cd10dea030409f816710262ccc415416791ee23d466886f5018223f42e184450596059c0b486511226246a0b4c8f719a21bec39786f719ba1bd4060842d04420b6c47f87ab0f5e0c7c66787ed090e05240a380b5044a0aa4118840682cf0b2c07e834d11ee23f443f87811102365418d82fb090e222a09fc1270226003c70d813f10f9056e2db84a904d904fe41382cb088a23dc47a8cd10df61cbc37a80c111fa170c475802111e60c7c6678d9508a223e43118487044a07a2093c113001e23bc12688f7027e0b1447a8813051e20ac41483190e95044e159811311de04fc194828e8227003c22488f711ea334437b82ff0226209a007c00f0c42049a007c16711da23dc21c812702b623bc47e845f0e02192c37b8cdd0652046c47a800f055a0a3c1a9888d043e05a41a4888f01ce048414a4167824e056c47783290236073c30b82b906ad056e47684ef11ed04ae082867305d9049e09388eb0256056a0afc0c91c51056e0e188fc825723ac09388ef02b623f447b843908be049c47588ef0df21b1447a87b7020e0a7c09587010d7a1bd406082d302be0cf447d816701921fb20b3c16b02cd08263678cd0838723bc47b86ad11d9057e0be817b05ee1eb2093c15f0412049a0afc12711ee21fc47a87b711f9049e184887f11ee23d466887010c960c24186812701ce057c051888d0c2e0b145cf83590242087c06a412791ee334437d872f0df21b140838309061a10e41548127024a0a74446859d11fa01e430b8363175a0d640e1888b0bf606fc0d9875086130c2447588f511ee334437a80c10d490c3608d832f001d))) (q (ReplayFast.packedGroup 6 0xeca0cec45d0dea1bdc0608cdd0d260674072899900a603da0cec45d0dee33744fa8189002a279a063c99f033a269c4cc858f12b9002630e80c7133e002415fc0e5133203dc66886f719ba014a063c99f113e0afc0ce895d0482269a004c0091296227c16689f509ce031c4f342cd84820b3451940c788c21c0435e86f719ba1b6437a80c1113e252c00486930fda0cf450189f5018e087c1b1818906e202621b0cadf06c22c8a2f1c67f018a2c845838b0d163e178c42d467f95822b2456e86110bc724d412245638ac62e122e5c5cb0851158e53780cb157915262b18a66877b17842f1439b996a0e6c656439995c2294c57182ad877a15220d1c2b3033b0cac0ce85cd003631f411c83990c3a143415981a30f660ab233ecb5114be0324578455394e224345c3444388860262001cb8117822ef45b9800316ad09965df8bc10aa62e0211fc23f04c9103e2078caa82770ef44f18098811f04ec04c4087810e023a2f4c5e90215178e2f181d48bd314bc06284e8877f0efc04c45a3843a12ac18a42c5858a0fca131c5eb0b6e098c18a44bd897a24b200bc3bd002e02622b1caf9018a2ae22a5c28100e915261cd8098862b0874575821480a70b2c19280fd1b4606241918345080e16742b1836700a60c5401582ef042a009405040f7864a249c0b380f7022304442034085810a0262021c043058113962f885a303d112be2e882c9031209b42ce856307be0db427242199c5a14d410c84ae82eb06240ba438b87160262234c469013113162e182cb0d8613142f442e38b8615242a582ad855a08a2004c00905c51036004840c86430024190444b8012112a0cfc009033d04ce004813282d300240b441838012060a248c0090921030e00480c2879700241e5467b80122f5a339c0091989199e00487f28cc700243fd465f80121fe232dc0090f211966004878e8c9f00243fa416d801205b2326c009118d19260048a0c8c8b00244db46418012282a31ec009119118ce00488608c6300244dc462b8012284230ec0090c39189e0048a0e8c4b00245094623801225c230fc00912a1186600489648c2f00244b4460d801225aa2ffc00912d917be004883a8bcb002446645d58012229a2e9c0091195173e00488b68b93002444a45c7801223422ddc009103516d60048a148b4317ec5e743c3878602622c9c5470af629a22c6c189055e09b22acc3bd013102360468098895f20d404c43e383120762161c00912dd04e625785288133225c09c897b07c60b0c04c82c307c615644bc812b10c90f8e2ac89790ca224744be42c392f20b0c3f28559123a05ac4ef40998ab20c744bc82fb1442026443142c3827225ec2ac859312fa0f8c2ac4139912e25e42ac8139063e0b0c4bf883d01fa0d144bb859d12e61634383413982722502161c559027225e41618940827315642c981388b3714740174139912e25fc137855912f2166c18e814b05f617d41208a210d220304353813905d9166e3108952886710cc1a34599831208722acc00912c50f8e2ac83e312f1099e27b82c90312099a1f1c3e3112e0c7c2eb85db12e90f8e45485c31c5a18542ed853507c625d22c9c897123a25e2203c0ad080d1516004861d0041150e2e186090a92152c15685e8884f10e414f8e16849f041c12743a7970e0e9c59c40478086011c10e4003892a350c38787111a2e19c46fa800303210e260c4842684330e242a285430559049e2e18219024d163e17d80988b1b11440f4432d80120cb22c2c25505e50d965768b31018a2a9200bc01706c912ce00b84b2888f005c22343fb802e0fea1b5c01706d5160e00b8e1a801f005c00742f5802e0bd21abc01706ad151e00b854686a7005c1a94315802e0c52101c017040509e600b8278850f005c1434577802e1d3a10ec01704390cd600b83348adb005c32c4385802e0e1210ac0170429150600b8ba28a63005c643452f802e2c5a295c0171755149e00b8bf28a4b005c5f6413f802e04fa28cc01716a5085e00b82168a27005c64044ef802e28ea275c017188d13a600b8ad489c3005c5f744d3802e2dea267c01718d50bde00b82f685e3005c1784477802e30b2205c01715ed0ff600b8c9487cb005c64e4395936603ec452434b93b230ea171c89f13b6252a122c495048908ce11982fc835b005c64641a7802e304a0ccc0171921042e00b8a8a8137126c04d408f81ca102a030c017021500de00b8227043900be00b802f189200dc58c80c705c500de00b803700c2325a017c017006e325c0178b1900c32974647402f802e00bc56b808f182a01740628a8d037a005c01b8c9715ae2fc401c81cb038e324c63681ad0cde34ac28984e1190500be00b802f03322a341a58017011e30546368059006e325c0308c2f040a2fc40d38c93072a2c640128c8304ee065c1f0c4770cf90e5600b8051191217fc647434b8392005c0cc8a8d040a2fc40478c151926069e59b86108333005c0178037192e0184617808f182a08145f881cb038e324c25e84950332320c01284631631066600b8c6d17e209dc6fb8198811f005c01b8c9703622a342758573034e023c58c80c505c72b5c0ab8ba8811f005c26783e1069604fa01bc189002e00dc60a82e3043a023c0578395151900de00b808f05c600dc10e4395802e0b8c10e84eb17e237f429583e485c7) (q (ReplayFast.packedGroup 6 0x2f3c2fd8bd482b7061c2c58008828f0a1c08ac2f1002b00544aa4083857a17141cb8421053205aa00ac61f002a256c0a3811502b605841c382bd0e62135c004859d010610e422f86fb0e5e1bd4060896112b2347c0f4853508a210342454115822a056a0a3c14712790056041861f087a256c0c18015001208840e1807f0836029c19d833f0326137408d816702da29a40d881bd16c2219c5ab416782da2e0200ac95b044e064c26a8083087a051c0ad845f0dee3374164818902f200540b34183828e056c0c18009044e26d43f881a08307187c110854f010601fc4ad833f067602c40c1819506d227e20cac083087a117c37c86d10dee1b6403f8d15073e0e041f789f08307020c4ad822100fe106c051811b07a60be407381828327020c03f843d0c3e064c110819512b6117c20d86f907a635da0cac221010610f4478895a8327256c004822702b613dc041807f087a051c22f86f90da20e8c1d083691a1e0a740bc8167834226b20a3c1470c3d057e1c583cd0cd5056e30f889312b624744af41318b9a0b6a08ac38707660acc69240838106256a044c32d017e0f2c58e40839072187c0988083022a02240ad4115907204c40418079011a255422e86f90da2256421a83df06d216741d184d50461020e0af82b10106064c66886f719ba023420881948107057c0eb811502ce020c20341d785620d320afc61f028e075c4d94131907204c40af41d7923a22920afc61f028e057c1ca89c0832b27a407d88b8832727dc07d88ba82bf187c0af89f7123a22ea0afc15f0c3e257c48e88b882bf03f466886f719ba06541588411088504c641c81310c3d044607e8194821f043c088415b8b9e051c4524089859604c40448523032504c607e8445028e065449e4089859604c40c9815f059603f419284450b8a04540ad8209090210a40a081d701120e34015829303ce02fc05041d78b8a1114214895b08ba075c37b84c7099a134466e82310536167418c85d713c213cc4f6420980ce101a0c9c14712b626ac4d684610dee33740c480150119057e03c895b088a051c0af89ab135a118421686f90da22de41c08d1d0715057e22285c500f2256c2148381071610d422e86f90da20e7c4ac836912a9051e4b0819302be046c4ad82090bf6099c13d87e90fce260c45c8cd10552098418f86f5007e1c1c060814707ba1fb213dc15f0a3a09a6328800884cf256c0c982090bf6044c4af42098412057c07e895b130622e4668831f0dee1c1c17f84510e520d12104c95b02be118437a86f70df6030436c82ff0e5e08242e882670bfa114422685f10be6333c1ea88bb0f161e241b4836d085a194400482210386158425c86b284cf057c11ec0fd089108260af80fd0892256c23086f705fe1bd406081130bfa114466788c082bf256c11e815f10ba247440c415f841208f43bb877512b6215c2168cd10dee1bec66e872f0b86099c004822105920624189885509ca070c28e815f0ac2167412a84b904c207a425784930dad099e11e885712b635141cb859d070e0ba4130423d92b60e0c1b8807904ce256c104829f020e10e403e83710706153c1f680e719961bd434c86f90dd6257c117c5c1022617742ce85a5069208bc18b827a8413217c4ad83830a9e041c14f823d140a27e4031c5c1020e0a7c03e843908aa0ffc66882090dea1be434c86e70dd61d4c2ee85a90976138c3878d2b0cc2018c55a827a847b256c03e8387072d0826216820884270e5c00441938326256414f826f12b6334437b82ff047a121c18f8213103203f41a28569117108f614e895b085a0a7c1508cd10dee33742908009047a00244ad829d19a210b437b8cdd0a4203f415c895b085a0a8413788c106422814383834508a214e211ec16b10b9064e4ad819313f210b441688c283271f0411e895912b609a42738e111072087c18c800912b61edc186819305c90c361378390847b256c1348009047a22ec48e82b913ed08f64ad842d19a220b437c86510dd60dec46041a183120c4408a82c909ee07440d08407042a0874285823d06191096113800887eb06240c78314822f1bd437c86990dd6045c49883b6870700241108383084d09061c583f2834716742c6415f831200541c381610bd5031e1c583ee801317fc4d3899f113e031c2c1815f0012006c4a5831f0bae068c5448d93084a26420d1c89f133e24744d2415f913e267c48e884702be068c4d2415f913e04144cf8439018e18844a583f502be0dc20d1c89f018e0c7c0d1894a818f227c31c889f133e2474220844704822694063889e888f1104004889f133e175c48e87ef140227bc2e184c5084a182a220c99f113e211c510895c884b0b2c2a143f5863e109a11ec48904790f062b3847c86b3006c1ac401982f600621cbc4f71ae90dde1cb837686f30e5c1bc4099878202621ddc3bb01310f361fa8098875f0ebc04c43b1876202621d5c3ab01310e961d28098877313e404c43b389ea0262045c08b01310eb61dc809887370eb404c4089811202621c7c38f01310e361c68098870f110404c4129807a04a2007c447001d08d61a6823486e3332c21c8107053e18da166c0930d0d0afe1cd8aa0856f153c30e419d879a0ada0b0c4fb013100262ff889f00121874063c29d133e031c4a5819d01320afc07e816109f6109408783871a36) (ReplayFast.packedGroup 6 0x18742e18228838b008408f8281030107060fb82f6837702f40c4821d02ba09aa064c0bd032a0ebc1d88189079a00dc05f8473091a12c413581bb019207042c3842b0371070610e81510cf9032613581c1019209ac2b98587030203f433c816d0de200ec5e941c18192161c1b28151179d03262a7821d02a224bc2a9856f04e219e437884e3097203220ddc1bb043a0e140a882d300c2154c33e82710cea18a418185fb178d06ee2a785730b0e301c1fe8831197e2a8c29e8cc0806f02f40c48dc3006d06e65858a7b018a2b1a08fc36b0782031412340bd832a02f41e684ad074a38840088013017214a428483f2817b06541d883f90afe15ec71080110026013405e811e81932c0453780c9170906866518ca70aa232920cac33f034206240ca8377064e08720d0c227067d066e5748b2f018a2a8a0cbc14506b20cb43074195809a0de20c3c1ed15fa2c0412f8afe830b164c2fd80c915fd059e1e6800882cb0bdc00a415b8656005208ac587001104361a5855881eb03d401040ff802a03be077827881eb0d8416a8b1315a2031454340ef81de0452078c49f0c3903be2c482d705aa30a2036c06d017103865958b270aa22ca2065c6070656132421440bb9b220efa05bc2c7011a0f8a057c045152502a60b082e6813b2c745fb8c3308c6306204dc3bf067e0afa02ec2d306ad01260c48214807b06242f68215013e341c2f68215000a074c115856300ba2d7c5a88049007901762f68215000a074c1158563007a032c5588ab300930f846fe403d831200f42f681890d02085201ec2c114c2294400285ed042a074c52f822b0ac613040dd866f1a56066c02a81ce80730fe40024027852e2d72005c2eb094612940b34005978a000e0028b73095200e40018b810a9a06245ab8027176a001403a866f16e607045b081b30362002a001c18916ae009c5da800500ea19bc68b803d16e612a410f82170092174401c8baf0e1a2f0400181c10176383c4928b61171e0b4c2d840498c3a00f60c48b57004e2ed40028b730a9e089c10b80750cde1bbc01e8bbd178a15945e08507097214ea01ec189000a089c10b85751789009e0c48005004e085c01e8b57076a29a40198bbf093633243378d171a562dcc25481c903662e645b085e703821532013c03d094e062400280270af2085402680ef0771009e01e83b514d2129c002818916ae2dcc254805d041a2aec04a81b308da2d8433780271a2e2f0402482d70e190176002818900b900f60028189007a085c02ece23042900f60c48005007a04fc256804f058101260f084ff0a5100f6113820d177e00245de855117821c340028b73095200e618c82d700570bd400a400b977a29a41568bb4800b00f455d802b00922d5c00281f917020a3c15d835705a606ec33a862900162ef42aa8bc105a612a412b870c801712a40e6872117310016015804916ae00f455d8bbf128a19d4314803d1576017453480c515f600ac5df84a905820014121851d06060b4c3b88473009d001601e82c10cee18fc33a86290cde1984695802b00922d5c10e805d14d22aec0628afb013e2efc24d80390152026c5b08005177a07245cc800b171e038404e8bc108fe06141378705175d027625481450e760b4c2d78bae800b19dc04d8b610c7e00f4015804915762d5c01c80a9000a19bc6958de4813700f41608abb00ba29a40628afb00de073a02ec02b009200f410e8bbf16ae2aec0e581b1128a2ef45b0866f1a5601746f38afa80bb00ac5df8049007a08740e58bbd178a15445e08b571576251433a86290952378c16983030bf62f0c16086090b09012601e81f301b22e0415d8bbf038a143a015c03d00560a3c0f9803d00560a3c0fc8bc5177e002455d8b57007212a42b88bc10a0201245e18165048600341604049893617ec702810c805700240158227170100ae015803d0312087c004821d0aca2f12015c009043e00f415d804900ba2f04032802a809303640e2815a805700f410f82bb043a00ac02480b680bb087c15d8045058100f60fb8b81025a2efc0fe8b570936017425480f5007a026c5d78333015d026e0968bbf03fa2d5c02e84a9013a07dc5c0812d177e07f45ab84a9030e0cdc16982ef17322e3c429809b0cde19d416482af08d6198431489831312250c11b830301b6241201ec0f503ee2e040968bbf03fa2d5c05184a901fe061c199833705a62ebc5cc8bc505de2e3c42986750caa18a418185fb1786097459d803d01b603c452b8609032903fe02e81f7170207f45ab812d177e126c07a80af815e29a424b8ddc81eb07dc5c0812d177e07f45ab849b00ba12a41328de305a61c3419980af14d2377433a86290c321474180409d90a6026c33a84ff0c5211943b8405d83ee027457d8b8101fe07f40968b57177e214c33786711a561a3407a8b6100ba37bc6f3819717822ef40e68b9904e609dc5c7873b175d03d625481b503722e64287821080572aec5ab8039152600ac04f828f15f606c40e58b61177a017425e402b82362d5c55d817b0056035c0d080f51675068601c869480930aec5ab8abb095a01240d083b501de24e45de41a18aaa0ed45de419584ca056c0c9c3b90011061e00a84a916ae2efc17d849b10a619e431a851f09fe0e1205bcb57178a2ed42ba856500ea12845de80b71781060e63e801482cf)))) (q (q (ReplayFast.packedGroup 6 0xa9c0a288ae8417174405b82090e7e0932104c65d016d048e05b807f0d8a0d44127820b024502161c38085071e089c00c8098838b1094056818903b1062e22483de816f071405b826902270d0444e40b98172031a05bc1c50226082405b891d04d2262205bc1c50412044c48e826908c21bdc66e80b71335044e134818b086e082407e8113046e0bec2248466846f062c21b845f0dee337446c80b711c1044e08988a2816f0b1c20880b68227062c0a1820901fa08dc2248112846f22ac4568d49016d062e07e8237028a0624163818b061d08de474820908c21bdc17f80fd0892195a104c20904d208a2104c20904d20b0a104c619086e117c37b8cdd0c2e188c22b80b6838b17bc40a8845046e073c41f891d109207141048840846f21142f7883f109605b4002846100321bdc17f85f505f618042778541102a0f3c209423585f6051205bc425032602da118c25502c907660ec81d100d22a4a115ca7301e229aa114c5e50c82008c2da422782c20e3c1df408397762d9c5ae8bcb008212f2004c0830011086e2a7833e802b08fc00a42198a9e0fe210bc54f07e900e62a7803882bf057c00440cb81960052108c54f1b2d022616980888137153c04d420984320022101c54f0b4507ee2a7826283e70b4c54e41f18a9e0c52029c053002907a62c98008824f00240938014810f021c00a41e7886600520f2c54f0a8904e62a7813883c7153c25941e18a9e086a0ebc3fb0011067e2a7819e83a70ce400a41cf8b0600520e2c5db0011003e00780148317062c00441c1886200520ddc353002905ae0b580088373153c28241af8a9e0ea20d0c3470029066e2df8008832f0b4c1e541958a9e26fa0c3c54f124906162bb8014830315b400a41698ce600520acc4750011012e2a7804a82ab153c63f40e581ca00520a3c54f1c55051631080148287055400a413d85e6005200dc01b002904ce169837c823f153c54240ff85a6051207ac615001103c62c0800881df15ec00440e38ade0022064c56b001102f627b8008813f08e400a407385a60cb2037c4c309a61554295406183ca0052027c067152501360b6800480770bc407f403780e60a34071402185f6166a00cc195075e00640268227016d00660b68021006e370c00c80bd032a0ebc1d8839b0312013c2a3806117922f345ad86110cde19e468b86f100762f442b789210c0a187458185530ba217ac43a81f7035e09146074061832a0e6c1d883af017a006401b8dc302da0084027806f00120f342c380bf00c217ec0c28b8280df06541cd80371b8605b40378020809f05b402783cd0ade02fc0c3406f8a9e013e30e85c302b1008601b8dc3091a11cc0558019017a06541d2839b031200845e78b5d17aa0bac0c085fb0cea18a418182d303e22ddc16b8bb305120cb2010c0371b86123400c8195075e06240648021180d013602780371b8611e4055804d003206541d783b107360c2409e82350286092430e80c91795013e01b801902da05441a24037809e062405e821d044e06541fc8189017a123409f8019075e0e941d8839b006e054c03783f3013e152407781690796167c30e40ef8a92080c004813f02f60bcc12482e30c3a066c0a3811f03f60cc45cf409f831202f409f8019032a0ebc1d283b1073618240e2819b05de0322037c195091a11cc00c83af07620e6c0c48771013e02e403785bd03aa0924064802105e6181c6034037803200da027c019009e00de160834502d9006600c8189017a12c46e1813f006e00240ca83af0a1a0794206813301e2068200cc189017a12c46e1813f003203bc07c81f081df165c2ca84b1006e062405e8dc3032a0e941d8839b01ea03bc2144019831202f42588dc3027e05ec01b8195075e0e941d88293032e05ec14a80190ee20b141fc401985e6184c125801903a9065e2588037031202f46e1813f032a0e941d8839b026603d42e582ef01dd04ce2588dc3031203d43038195075e0e941d8839b065a0a0c214829103a903d60c480bd027e12c407a819701f3004c31d40f5831202f409f817b096206541d783a507620e6c0f282950852374c0ea800d02660b02077c13f03c605ec30e844b077a01cc07c83228193032405e8195075e0ec41cd818901de03d400481b9002a0cb42cf861d0a8a2fac0a382d917b906e600482d305ee051c30e86090c0e17440dc80a902da2d620dcc48f0aa2302c5f485270bf616443504147981215442ab8c0d17ca29740a340f581de032405e8195075e0ec41cd818905e603d20a3c1f7037103d600a80f50796167c30e854505aa2faa07ac00917fa14945fc8a7517ce18742a8855705b217442e18bfb17be2f642f58a5d03ee06bc2f140ef892a008606481bb032a0ebc1d8818901ea008405581f7017201bc0ea80ef05ee0abc19640ef85e203bc00a4021832a02fc1f580c9037602f41d7839b031204fc04f80b9002218ec23981f105a60bcc09f809f0172002401285bd0c0e008466381810cea18a42d0830281eb03241fc80c9037602f40ca83a5073606240e0801501ea01346e180ab03ee11e40778131065903be077861d0b8602a40b6814681eb00541d783a507620e6c09f83f3028a004c31d81c501ea18743028158838b19ec196860907ce0a0c30d41c1819206ec05e819507620e6c0c482d3038204fc0bd81e5038a) (q (ReplayFast.packedGroup 6 0x220b4c21b0011059e10c800882bf085c004403980720022070c0e10011056610880088137026c0044155840600220a7c1fb001105262728008828f07c4004413d83ca002209cc139001104ae0f1800882530784004412786be0022092c8f10011048e0cf80088243070c004411f844a002208ec5370011045e0dc8008822b06bc00441139cba0022083c39d001104160ca800881eb080400440f1860e0022077c1870011012e025800881d70554004409181220022071cc790011033668f80088193051c00440c3922a002205ecde9001102de6b680088107047c004407f8442002203ec51b001101ee28a800880d7155c00440698a3a0022032c20f0011018e2ad800880b71574004405589b20022016c4dd001100a615b8008803f157c004401d8ac2002603180b7023605b4016859d0012007432685d307be00140b380290012007432685d3003e015418c80b700c6046c0b6802d0b3a0aa407382c101460f7c00281670c7a0c1421c845f0dee337437a83750d3209d43d1891f19fa04740908171082a068413e85d4803f016c004801d0c9a02dc031811b02da00b42ce85d30552039c16080a307be00140b3863d060a145c1e2826106da03ac07483ff0cb6196421c845f0dea0dd437b84550bea119c3b285df029e007c13a891f19fa01ec25f8415080218ba00fc0b700c600b42ce8009003a174c32683df023605b400281670051007603180b70872016c22f86f50182002400e814b059e17d458880b30c2e00b42ce806300b602dc21c845f0dee0bfc2fe845504c2177c24c8503079e067200ec063016e10e402d845f0dea0304016859d0012019418c85d70d2e38942018149003e02d40348619016e018c016859d04c20d74154811b02da00241ef800505fa059c35586670039019603280698012185a032c18100c602dc21c805b08be1be43758009027a027c02a86450e9a05ac3244055816e018c016859d023605b415480e7027a092c12981c10582028c130818107be0db4002840702ce02fc014805515e209d40948af480b702dc08d816d00c600b42ce80091316118437a86f90e02001406083750c96197c33185c70c4a0aa413080e907be039c075836d02ce0b04313805b0146180c6e5828b056a07ac6b08305063201ec0a48501097e105409e84df0c5d018e0048062805b002401680638c9e05ac114402d8312018c0168069016e01fc21c845f0df21b143688065053a09b407381250742109439b4065816e01fc004806a80c702dc08d804d005a01a405b842500c601fc00480650312075c0e8829d00d7343c0c681070c8a0da4318406580ca00b400c80b70236018c0568a9300aa01ac064818902ae020a035c02d016e046c0568a9300d610e422f87010c9601fc05180cd01620fcc1a14065805a0d0c05b811b084a0192034c02d00d2018c004802d016e046c0b6807f14e607a43114069816e046c004802d02da0014212807f0872117c380864b00d200f4530822b14c6028c0ff80cc80d3002401680b7084a01a403f807d03361634073853f018501f605b811b02da00141a1806581de011c549806b00ca0562034c009005a02dc08d816d000a09bc03f8bd514e2045407180f100c62e1c5e88bc916ca12e40f74063816e046c03481ab036a14b4549402d816e046c0b6800502ce00b40148d84805b02dc08d816d000a059c07880ef01c600b202dc009016e171c1678626805b02dc08d816d017e00a457f8b0308162bf458085fb04bd00a624880098052018c016800900b6275a004c07d005a00a400480b70872117c37a80c1023605b44748005020a0bb40b4407d80c600b401489d5001228e2031c02d1346018c05b8107053e01f41c3821280c700b401489a8805b00a402d89a100b600a4016899b016e041c14f807d1142057c3578992805b00b402dc213070e0b2405e80b7023610940c481c502f2076410e8215024e004c0f9402d805a00a44a6402d846a00b401489a1005a02dc0148ccb0dee33744cd81e702562282016c0b7023605b407a82ea805305d40c98029005a016c48e889080b702dc66586f90dd61bd434c82a5087e041c38a822f06e100b62e88112805300b40c980b7087e16ac22f80291306271c031831b0312109408b4029816e10fc2d5845f0df21bac37b86d90dea0dd4060819302ea0a9408d816d04160b04051802907ae016c4e788b5080a358420a85d880b702dc152819304161be437586f50182334c202890f11c100a602d80b7023605b400281670051016e05b843f08be1be43758193054a048c677807c805302dc21f845f0df21b1437586f719ba1bd422a8193145227241ff84ed0e2a0edc014805b0da9064e0ba802d0ba21094157847082eb00b405b8209044e068c03f8193084a05d2113c0e7016e0a9421f811b02da16ac32e845f061601fc37a88d906ea0d54002841702ce236c0f68cfc8413039c05b82a50412082e05b85ab09960c2c45a420981ce02dc15285d102361cfc0b6824d000e0fb4456402d816e01e4152802d01ce08242e8857d034702dc15280e7041500b603c80b7054a10fc2e8802d0afa117c22d86f911c21bac3628d0d0daa33bc0d188b4805b02dc08d816d00f20a94003822719960dc437c86eb0d8a00b420c8cef02c616742c688ac844f02dc08d816d000e01e42e8824d04b2) (ReplayFast.packedGroup 6 0x32e465581b3004a06fc0e5849d14f2307c5948867180500560058009001e0bec0138007002a1784005800702a60e2200ac00b0096056c003816d0596073c0fa81710036142c0b28253002a368c11d8407034a0094050808703a9009e005800702da0b2c2e1802b00c2009c08280ef03e9009e005816d000e01a4650809b026e011a007c00f0012002c00385c300d201fc0b684450596378408b8c5b1976072c023400f8016002400385c30c1614d4544831900d201fc06687350d7a009c0078bce804f002403f86b0801f1a3c05e400980de027c2e18445004e087c004860d0c460b44007406f809a188c005809f004e05a40b08047038e0e1c0db859d0c1a002403485f51b4e17f2035c00b09d20f4c298400f8bea003c23040459bbe019a013c60d004e03f4022404782d205840474045813e009c0af800b0146188c03484610dee08f46134027813e04ac004816d000a026c0b4838702c2023c03c808b004e02ac09881970089009e01382c101ce14fc2f740278016027c2dd82c919961bdc66e818902be174c013815501ce10241e140458bde28842e4400f801601a437b86fb05fe1cbc2fe811f0c01002630681450012003c02280ef0272027c2e1801b0096054c02381f900d606dc210806e808f027c164823a808b003c004809f0b86142407e8153013e00e4002809b00ce1c2c1f9401b82e2018411840098012003c025809f0b86073c0b4804508e6142403081850192060c0b2801b000a05b422282cb02820694023825302aa009405080870779011e1c4809e808b003c04f818f00c9006e005800908ba1bdc36c800f0a22028c21786168013003c00480ef013e0e1c2e181711ab5002600d800f00c2059404f850903060e1c02586230012087c164823b04a606da004c00b001e027c28484610dee0bfc36c801b070e00240b682cb03ea167405b8367015d0026005800f05820014051820d02ce185c02280088037058404f400f8c46002c05d80e301ca0b0423086fb0e5e027c00d838707162de40348bcf01d6032c01e8047001e377a065c00b070e087c0668161010a14d4065849e81d70b0404f838716f204bc0b0805e81cb02ec0ae80a30c2e188c00584610dee1b640348c2707b6101459e40e3817600e200dc0bb0035037e26a80e48177002c0ab80e301be02ec57240e38c46002c0ab80a708c21bec39780df0312038a072c40f0ab1038e0058069005e0874601821f003a09440c840df813e026c0b48161013205b205dc0690c4502be04680ba813f002c0038622813705a40b540998886023402f406f800a019e0b4846902cd017e04c8019077d014e2ce838880871cbc066401b82d20012005c98b1132261400d804301ca002c07d846113121bdc66e80531305010e0b6800a804f08740a3804b094608ea00dc8990c320bec03789848017009c16080e70016006c4c1811b0c3200140b48043052e349c4c24043858200a4002816702d20e2c1c38b7901be170c0c4851905f6073c0b08085011e046406581bb0085009e4c1861902ba01fc002801902d2009c5bf84d3074e0a5c17d8b5103fa094c0b24027930618640058029000a059c0b4838b070e2de400c815d015608140fb820d00be0a5c2a08bb705f617ec0e78165004e2ee202fc005003214643a182fb039e0594013c06d0b2e063c162401b803603dc41f4021864a0b0408785b2803700a4005c00502d200645dd8189004d001e003801b0052002c5cf806918f601fc0338c448017008400589a08043006c1528007001600841a7818902fd0086005801b00460a841528021069e050c457401b8452002e00d81070586006c2fa809b000e00a40348d330dea1bdc17f88bf0bfa27440348005179e28f45568019009636d40058bbb07a2056455f8b4f01222d7200dc09b000e00a400d809f00d227440578b9f179e017c31980eb0546074c318405f81d62abc07e805e815f34cc37b80691c65027e161801b8136001c03484610dea1bdc37c80c10db20bfc362809f0036333c227845107aa17f42ce8189133609b4216840501fa1f74424401b8036253404fc91d0137228469986f90dd610dc01485c900fe048429a809b0ea624dc448409b914210dc01480070b9201a403f812509aa048429a8127155a31ec071806782da081c0bf404580d2118437d872f00b614d437b8cdd0db21e8c1b180b1048100ee20f84230132006404d4007800e01140148229058600ec14e86171a661be437586f700d205242d38cdb02c60f9461380e70b82028c11982c118ce03ec04f85d4808b001c02280670b4e0b0a033c0070c2d01162fa80690bfa1d84345860d19a234cc3154007853a001c03f84610e021bec35e872f067a033418c85350245001e003816d113a0b2c4e889a0800f227400382c91341010e0218045075604c2027c0690509010e033804f015e010a035c24902c900ee01d81c904b6097401d84a5059210742dc81cd058e0d6c0b6815501561294014892f00da0454002403b8076097416082c702d900ee16482c7007603ac0b6802900d500ee164802904960abc0fb803b00e605920bacb2d180a30f42318c2080d72f3c5c4806b1795023e0b4808e82e312ac032408f82ce00641c5808e82d70e2c0b340f18a6a016a00dc029003501be0a5831d01e100260378008806300c400440218042))) (q (q (ReplayFast.packedGroup 6 0x34c058801700162eec1f983d301e1006e03c80c5011e017c014841f088605b45828a5d0c1500460008013001e0e2c0088079011e017c014844302da2afa009c00f0002028c009801b0052023c03c80108037002403f8b89002f01bc0b640138002028c007838b040a07dc00480030016006403f809902da004403c808f027a00a42be832f17762f2c51f8a3d16ba2ddc23087a300fa0d7401a83cf169e184437a870100ae025c33780811a2e05cc436810301d205343b280dc8023000c004807f0836268a007c001075e0eb400780130021005623088e68027000c004800b09aa01fc0b080290afa118437d872f003a14441e983e907ee2eec0d981bf02da3074600811b0905004600083ad001e0024001800b09aa01fc0b080290afa08b45678a550f46047409281b3037e01f4565843b158d003e00784d507160fcc004800300fe14d400f87330d1611844d1400f8012000c051800100fe02c452e80d10f46190c47380c10fda1c5c0c189d480030134000838b0886003c04683ba801f00041c580990002395c008801301710006026800100062384005800311ce03f40c540058006228a000c189000a054c00083670016000c00289a3133a274413080531351000600180090016001403f8459000213ac6268be106ba12840b78041001e00546118215014605445a280750cde19d433b8d170caa18a41bf8303063a052c170847b01660f240ef8109078e0bb433286690bbe191c1b98a2301e50056004800300fe2f84275854b0012002c001807f025a2b341e8850b17c201040b784a106ba290c27584590296017403a8b0f0cde19d41e48d2f02120bb433280c10d9a1bd416e85f70bf21184620846f004612dc2d68c5709560dba007c001000a055c10e4001802a005c10681f90036003c0d88000801f005400b81f9001e02740ba860907e1003e0048319063a00aa000c1b3027604341cc80c5152a000416c800e8037005400b81f9041a14c4270852f0bd211dc0d88051034d005e00580170a621384297802f016601ec03581f708ee0b340ef4017801624cc002801717fe2c9465580b50166006c57080a7018a332425a866f039606c46958ca91bca306a00dc00b00f605440fb8b4b187214cc35f4017802e003e00183030d561aa46848d1700ea003a00bc009001601fc18e814b002e2ca41e9847a802f0024005814b06ba24cc22c80171496300c0b7804100ea19bc1e4810905da19b400d83d1018a114c25a85f70bf2072c063846f00aa32c200dc009180601040b7835d00ea19bc1e4810905da19a439786471a2e01fc57280d503ee01e400d80df04fe018a00bc00b00120c7400b802102660fc430484da8043002c00483cf07a602cc0a5831d000a116409f81510036381c17086871a12194c03a8a411682114c27e803f0cda03b408482ec80370024002813f02a20c7400b835d00fe2f6c5a1816f008201d433783c901ae042406d82ed184a19a40be8647080e03541c9807900ee01ca00bc00b163a2fdc65080b300ea0f4c3378adb1a2e07dc7038c32802b00240058005004a02c403f8459002a0c740a58717193e2924289847b0cca0f441e986cd19420b840fc8c32802b00240028025002a14c42708513063e006c00b810b0366069c02c8e0b00e9006e004800b000a0094289831f09c214c40e384cf13a201d433a86a30556046c0b6401580060024002802506061aac3548d091a2e003c03a8c9f002a0cc40e38c72802b01d42368a94801f2ffc0078ac5065207dc37f8bda801f002c05283d303b6300c0fc8bda800f0024001807f161e2c2429780070606072c355862d164d001e001852f1612296418180330eb9000e004800b00d2000c0178007001a003c26a80ef09fe142c27580f5003a11dc10381dd0e5a13843438093009d003e004800b001a001c0348003005e13ac0d681f9041a081c23b84e909c202540d4866f1a2e076c0ef80c30a0e010c3af400d80fe0022003c009001601a4001802f001a02f404d816707e602c40038169070e01fc007808f00f20b240db859d01a636bc089400f801605a40b08006801b002c0348003005e128c255800702d20e1c6b940038016001c164800b0012003c00682fb002a006c0e780070b86000c03380270042043c097803c804f002c0048007001a003c001816905f6005400d85c300ce002403f82fb004e02ac048812d00da2d440b28b6915e600dc2318b5e804f0e1c1608161029d006e00580070b8608340fc82c10056056c0018045008d00560058009000e0bec007800d002a002c00385c300d2000c5d8809b02d2059c023860902b6019c0b08085011a132416089af07e50056005800905f601a418c8331005600541648b9a802b00240fc82c906690036005800905f6003c00385c300d205b4165800d06320cc40158061002a17840778c7702d202a200ac00b000e0b2c2e1806903ea04140378c76801b002c004800702da0b2c22282fb001e073c2e18069004e182400a801b03ea012c012806f196e03846588087001a06f409a81b1011a300c5a68c1f005a088a006c0df001a3642043c00b00d204dc2148a9b021e0f62037c09b02d20262025c009001605b403f80070b8601a4629809b026e023a00dc00b0012005417d800f004e182400380690bc2002403f816109e205a41bb8c53196e) (ReplayFast.packedGroup 4 0x6609f80ad10e218ec0948030802f002c0048167001a06240fc84ad017a182c31d807116aa00ec0d98174801700240b3800d031230140cc8a4f149a087c656800b0a2208340fc8ae7187a007400b801f0d56006400a401f8012059c0c48c05012632b200cc2e105be1b2403a872b0cde1efc02d400b8012059c0068189180a32b40208199149e293410f8cbb0016008400c81f7187a01d433786751a56345c314801505c20b7c36486430e56007c03c81b1019e213c610401f843e156426a81b3003e20bc610400d801a002401c400d804a0024006816702ae2b3400d804918b200a41c385d10a160364077817100ca2f8462881b7095a06442ac8679036a1bc41228c10804b055c2cc4003800607b2005c4db0015008e61f800a80430f4c005401d814a002a00dc0a7001500661e7800a802f0f44005401580060c0a009c07d001500460018994801f000c4d140098002003c00b808f00260e2c00c816d05820e1c5bc8ddf057a1cc4004817702f612140b8813e80130024001800f002e00040478013071600640b682c1070e2de46ef82bd0e620404008801b00fe051424085b7058a02c406986430c8e030437d82ed002900662e1838716f204dc09782c0802f002400180010716003c008801b003201fc014857d08c21c0437d864b0e5e)) (q (ReplayFast.packedGroup 2 0x1bd41ba80230009000e0c4800902ce00340048167009a002c0148387017e000c003811101110036046804c8017005c005800d001206240b380130032059c04181b30061004e0b38cbb002630140cc8c21003207dc573801b199219bc33a8d2b0c52005400e812901f203fa00eccbd006237bc72b8b551659) (ReplayFast.packedGroup 0 0x7800302d20004008800308ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24021 : (runProg 6 (evenMask 217) (s24021,get4 s24021 0) p24021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h40 h64 h78 h79 h84 h87 h90 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4628 u102 102) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,Z5747,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7473 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z165 u20 20),(R (R Z5211 u22 22) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1388,(R Z6823 u40 40),Z1388,Z1388⟩,⟨(R u113 Z2515 113),(R Z7770 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z512,(R Z5445 u22 22),Z512,Z512⟩,⟨(R (R Z1543 u14 14) u22 22),(R Z7065 u16 16),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,(R u49 Z2682 49),Z3764⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z5559 u23 23) u87 87) u102 102),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1784,(R (R Z7337 u16 16) u40 40),Z1784,Z1784⟩,Z2883,(R (R Z4196 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4932 u79 79) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5823 u102 102) u106 106) u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2230 107),(R (R Z7556 u40 40) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3318⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R (R (R Z5232 u23 23) u79 79) u87 87),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1420,(R (R Z6873 u40 40) u64 64),Z1420,Z1420⟩,⟨(R u49 Z2532 49),(R Z7804 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3582⟩,⟨⟨Z579,(R (R Z5475 u22 22) u106 106),Z579,Z579⟩,⟨Z1584,Z7148,Z1584,Z1584⟩,(R Z2757 u22 22),Z3817⟩,⟨⟨(R u84 Z970 84),(R (R (R Z5578 u23 23) u87 87) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1862 u40 40),(R Z7362 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2949,(R (R Z4248 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4972 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1287 90),(R Z6325 u40 40),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2276 107),(R Z7637 u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3380⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z5265 u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6938,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u49 Z2588 49),(R Z7847 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨Z615,(R (R Z5523 u23 23) u87 87),Z615,Z615⟩,⟨Z1654,(R Z7196 u40 40),Z1654,Z1654⟩,(R (R Z2813 u23 23) u63 63),Z3845⟩,⟨⟨(R u84 Z1029 84),(R (R Z5681 u102 102) u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1888,(R (R Z7385 u16 16) u40 40),Z1888,Z1888⟩,(R u43 Z3009 43),(R (R Z4378 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5015 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1351 90),(R Z6765 u16 16),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z7708,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3439⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5301 u79 79) u106 106) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1475,(R Z7016 u40 40),Z1475,Z1475⟩,(R Z2650 u20 20),Z3708⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5540 u23 23) u87 87) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7314 u16 16) u40 40),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R (R Z2866 u40 40) u64 64),Z3878⟩,⟨⟨(R Z1067 u22 22),(R Z5725 u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2018 u40 40),(R Z7428 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3089,(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4674 u106 106) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,Z5758,Z1135,Z1135⟩,⟨(R Z2177 u46 46),(R Z7485 u64 64),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u127 Z3246 127)⟩,⟨⟨Z182,(R (R (R Z5217 u22 22) u79 79) u112 112),Z182,Z182⟩,⟨Z1398,(R Z6842 u40 40),Z1398,Z1398⟩,⟨(R u113 Z2519 113),Z7778,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3525⟩,⟨⟨(R u43 Z525 43),(R (R Z5449 u22 22) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1547,(R Z7076 u40 40),Z1547,Z1547⟩,(R u113 Z2708 113),Z3771⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1807,(R (R Z7342 u16 16) u64 64),Z1807,Z1807⟩,Z2888,(R Z4209 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4954 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1242,(R (R Z5841 u106 106) u126 126),Z1242,Z1242⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7587 u64 64),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3322⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5249 u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z6885 u16 16),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u113 Z2552 113),(R Z7818 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3598⟩,⟨⟨Z589,(R (R (R Z5483 u22 22) u102 102) u112 112),Z589,Z589⟩,⟨(R u127 Z1605 127),(R Z7159 u40 40),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R (R Z2781 u102 102) u126 126),Z3825⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5584 u23 23) u87 87) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1869,(R Z7366 u16 16),Z1869,Z1869⟩,Z2960,(R Z4321 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4976 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1336 90),(R Z6605 u40 40),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2307 45),Z7656,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3397⟩,⟨⟨(R u8 Z359 8),(R Z5270 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z6951,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,(R u113 Z2604 113),Z3644⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1660,(R Z7264 u64 64),Z1660,Z1660⟩,(R u127 Z2827 127),Z3858⟩,⟨⟨(R u84 Z1033 84),(R Z5691 u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u45 Z1899 45),(R Z7390 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u107 Z3041 107),(R (R (R Z4392 u23 23) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5030 u102 102) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1356 90),(R (R Z6773 u16 16) u40 40),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u49 Z2496 49),Z7733,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3464⟩,⟨⟨Z463,(R (R Z5310 u79 79) u126 126),Z463,Z463⟩,⟨Z1492,(R Z7030 u64 64),Z1492,Z1492⟩,(R u84 Z2663 84),Z3718⟩,⟨⟨Z750,(R (R (R Z5545 u23 23) u87 87) u106 106),Z750,Z750⟩,⟨Z1742,(R Z7320 u16 16),Z1742,Z1742⟩,Z2870,(R Z4062 u22 22)⟩,⟨⟨(R Z1089 u87 87),(R Z5729 u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2029,Z7441,Z2029,Z2029⟩,Z3101,(R Z4523 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4704 u112 112) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R Z5776 u106 106),Z1139,Z1139⟩,⟨(R u43 Z2214 43),(R Z7506 u40 40),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z194,(R (R (R Z5223 u23 23) u79 79) u87 87),Z194,Z194⟩,⟨Z1403,(R Z6857 u40 40),Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R (R Z7786 u40 40) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3553⟩,⟨⟨(R u107 Z547 107),(R Z5455 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1556 90),(R Z7117 u64 64),(R u90 Z1556 90),(R u90 Z1556 90)⟩,Z2734,Z3794⟩,⟨⟨(R u90 Z926 90),(R (R Z5568 u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1827 107),(R (R Z7352 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2902 49),(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4961 u22 22) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1275 u26 26),(R (R (R Z5855 u106 106) u112 112) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2245 43),(R Z7604 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3326⟩,⟨⟨Z300,(R Z5254 u79 79),Z300,Z300⟩,⟨(R u90 Z1442 90),(R Z6917 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2556 113),(R Z7833 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3609⟩,⟨⟨Z596,(R (R Z5495 u22 22) u106 106),Z596,Z596⟩,⟨Z1626,(R Z7169 u64 64),Z1626,Z1626⟩,(R (R Z2785 u102 102) u126 126),Z3830⟩,⟨⟨(R u84 Z1021 84),Z5659,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1876,(R Z7373 u16 16),Z1876,Z1876⟩,(R Z2971 u26 26),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4997 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1341 90),(R Z6715 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2311 45),(R Z7673 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3413⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z5275 u79 79) u126 126),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u84 Z1459 84),(R Z6991 u64 64),(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u113 Z2617 113),Z3654⟩,⟨⟨(R u78 Z708 78),(R (R Z5532 u23 23) u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1671,(R Z7295 u16 16),Z1671,Z1671⟩,Z2841,Z3863⟩,⟨⟨(R u84 Z1037 84),(R Z5698 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1950,(R Z7395 u16 16),Z1950,Z1950⟩,Z3052,(R (R Z4412 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5036 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1361,(R Z6777 u16 16),Z1361,Z1361⟩,⟨(R u113 Z2506 113),Z7746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z5422 u22 22) u23 23) u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1514 u125 125),(R Z7053 u16 16),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u84 Z2669 84),Z3741⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5549 u23 23) u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R Z7324 u16 16),Z1754,Z1754⟩,Z2875,Z4073⟩,⟨⟨(R Z1094 u87 87),(R Z5736 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z2046 u101 101) u111 111),Z7457,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,(R u45 Z3111 45),(R Z4546 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4926 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1145,(R (R Z5791 u102 102) u112 112),Z1145,Z1145⟩,⟨(R u43 Z2224 43),(R Z7540 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z5227 u23 23) u79 79) u87 87) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1410,(R Z6869 u40 40),Z1410,Z1410⟩,⟨(R u49 Z2528 49),(R Z7793 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3572⟩,⟨⟨(R Z559 u79 79),(R (R Z5459 u22 22) u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1572,Z7141,Z1572,Z1572⟩,Z2745,Z3810⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R (R Z5573 u23 23) u87 87) u106 106),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1840,(R (R Z7356 u16 16) u40 40),Z1840,Z1840⟩,(R u113 Z2934 113),(R (R Z4232 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4968 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1281 90),(R (R Z5866 u112 112) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2249 43),(R Z7612 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3357⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5260 u79 79) u102 102),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1446,(R Z6924 u16 16),Z1446,Z1446⟩,⟨(R u49 Z2576 49),(R Z7838 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩,⟨⟨Z610,(R Z5503 u22 22),Z610,Z610⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7176 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R Z2808 u63 63),Z3837⟩,⟨⟨(R u84 Z1025 84),(R Z5666 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1882,(R Z7381 u16 16),Z1882,Z1882⟩,(R (R Z2993 u106 106) u126 126),(R (R Z4352 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5007 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1347 90),(R Z6742 u40 40),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7677 u40 40) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5290 u79 79) u102 102) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1471,(R Z7008 u64 64),Z1471,Z1471⟩,Z2634,Z3672⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R (R (R Z5536 u23 23) u87 87) u106 106),(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨Z1677,(R Z7303 u16 16),Z1677,Z1677⟩,(R (R Z2861 u40 40) u64 64),Z3873⟩,⟨⟨(R u84 Z1041 84),Z5708,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1967 u40 40) u46 46),Z7415,(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,(R Z3075 u64 64),Z4472⟩⟩,⟨⟨⟨Z141,(R Z5044 u106 106),Z141,Z141⟩,⟨Z1383,Z6789,Z1383,Z1383⟩,⟨(R u113 Z2510 113),(R Z7762 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1519,(R Z7060 u16 16),Z1519,Z1519⟩,(R u84 Z2673 84),Z3760⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5554 u23 23) u87 87) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z7333 u16 16),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,Z2879,(R Z4100 u106 106)⟩,⟨⟨Z1125,(R (R Z5741 u106 106) u126 126),Z1125,Z1125⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),Z7464,(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,(R u45 Z3125 45),(R Z4581 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4632 u102 102) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,(R Z5748 u126 126),Z1132,Z1132⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7475 u40 40),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u84 Z175 84),(R (R Z5213 u22 22) u79 79),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1392,(R Z6828 u64 64),Z1392,Z1392⟩,⟨(R u113 Z2516 113),Z7772,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨(R u43 Z516 43),(R (R Z5446 u22 22) u102 102),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z7066 u16 16),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u49 Z2687 49),Z3765⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (R (R Z5560 u23 23) u87 87) u102 102) u106 106),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u43 Z1789 43),(R Z7339 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2884,(R (R (R Z4200 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4933 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5824 u102 102) u106 106),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u107 Z2238 107),(R Z7572 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3319⟩,⟨⟨Z247,(R (R (R (R Z5233 u23 23) u79 79) u87 87) u126 126),Z247,Z247⟩,⟨Z1423,(R Z6877 u64 64),Z1423,Z1423⟩,⟨(R u113 Z2549 113),(R Z7811 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3585⟩,⟨⟨(R Z586 u16 16),(R (R Z5476 u22 22) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1594 u23 23) u63 63),(R Z7151 u64 64),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,(R Z2759 u22 22),Z3818⟩,⟨⟨(R u84 Z971 84),(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1863 u40 40),(R Z7363 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2952,(R (R (R Z4313 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4973 u23 23) u87 87) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1306,(R Z6469 u40 40),Z1306,Z1306⟩,⟨(R u107 Z2277 107),Z7650,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3392⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5266 u79 79) u126 126),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 Z1451 90),Z6939,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u49 Z2591 49),(R Z7848 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3635⟩,⟨⟨Z616,(R (R (R Z5524 u23 23) u87 87) u102 102),Z616,Z616⟩,⟨Z1657,(R Z7221 u40 40),Z1657,Z1657⟩,(R u127 Z2815 127),Z3847⟩,⟨⟨(R u84 Z1030 84),(R (R Z5682 u102 102) u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1889,(R (R Z7386 u16 16) u40 40),Z1889,Z1889⟩,(R u127 (R u107 Z3031 107) 127),(R (R Z4380 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5023 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1353 90),(R Z6767 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u49 Z2490 49),(R Z7711 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨(R u65 Z446 65),(R (R Z5303 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1477,(R Z7022 u40 40),Z1477,Z1477⟩,(R Z2651 u20 20),Z3713⟩,⟨⟨(R Z747 u16 16),(R (R Z5542 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7316 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2867,Z3879⟩,⟨⟨Z1076,(R (R Z5726 u102 102) u106 106),Z1076,Z1076⟩,⟨(R Z2020 u40 40),Z7432,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z3091,(R Z4508 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4676 u106 106) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1136,(R (R Z5763 u102 102) u112 112),Z1136,Z1136⟩,⟨(R Z2178 u46 46),Z7486,(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u84 Z183 84),(R (R Z5218 u22 22) u79 79),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1399,(R Z6850 u40 40),Z1399,Z1399⟩,⟨(R u113 Z2521 113),(R Z7781 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3545⟩,⟨⟨(R u43 Z530 43),(R Z5450 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u78 Z1548 78),(R Z7081 u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u113 Z2714 113),Z3773⟩,⟨⟨(R u84 Z922 84),(R (R (R (R Z5564 u23 23) u87 87) u102 102) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1815 107),(R Z7344 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2889,(R Z4211 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4955 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1245 84),(R Z5843 u112 112),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2242,(R Z7596 u64 64),Z2242,Z2242⟩,Z3323⟩,⟨⟨(R u78 Z281 78),(R (R Z5250 u79 79) u102 102),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z6900 u64 64),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u113 Z2553 113),(R Z7819 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3601⟩,⟨⟨(R Z590 u16 16),(R (R Z5485 u22 22) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 Z1611 127),(R Z7160 u40 40),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R Z2782 u126 126),Z3826⟩,⟨⟨(R u84 Z1018 84),(R Z5655 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1870,(R Z7367 u16 16),Z1870,Z1870⟩,Z2963,(R Z4325 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4977 u23 23) u87 87) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1337 90),(R Z6657 u40 40),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2308 45),(R Z7659 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3399⟩,⟨⟨(R u8 Z365 8),(R (R Z5271 u79 79) u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1455 90),(R Z6958 u64 64),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u113 Z2605 113),Z3649⟩,⟨⟨(R u45 Z634 45),(R (R Z5528 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1661,(R Z7272 u40 40),Z1661,Z1661⟩,(R u127 Z2830 127),Z3859⟩,⟨⟨(R u84 Z1034 84),(R (R Z5693 u106 106) u112 112),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1904 45),(R (R Z7391 u16 16) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u127 (R u107 Z3042 107) 127),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5031 u102 102) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1358 90),(R Z6774 u16 16),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u49 Z2499 49),(R Z7735 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3465⟩,⟨⟨Z474,(R (R (R Z5419 u22 22) u23 23) u87 87),Z474,Z474⟩,⟨Z1494,Z7032,Z1494,Z1494⟩,(R u84 Z2664 84),Z3719⟩,⟨⟨(R u78 Z815 78),(R (R (R Z5546 u23 23) u87 87) u112 112),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1744,(R Z7321 u16 16),Z1744,Z1744⟩,Z2872,(R Z4063 u22 22)⟩,⟨⟨(R Z1090 u87 87),(R (R Z5730 u102 102) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2032,(R Z7443 u64 64),Z2032,Z2032⟩,Z3102,(R Z4529 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4922 u22 22) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z5777 u106 106) u126 126),Z1140,Z1140⟩,⟨(R u43 Z2218 43),(R Z7533 u40 40),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5224 u23 23) u79 79) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,(R Z6862 u64 64),Z1407,Z1407⟩,⟨(R u49 Z2525 49),Z7787,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3555⟩,⟨⟨(R u107 Z548 107),(R (R Z5456 u22 22) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z7127 u64 64),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,Z2736,Z3795⟩,⟨⟨(R u90 Z927 90),(R (R Z5569 u23 23) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1828 107),(R Z7353 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2916,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4963 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1276 u26 26),(R (R Z5858 u106 106) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2246 43),(R Z7606 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3327⟩,⟨⟨(R u8 Z302 8),(R Z5255 u79 79),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1443 90),(R Z6918 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2557 113),(R Z7834 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨Z597,(R (R Z5499 u22 22) u112 112),Z597,Z597⟩,⟨Z1627,(R Z7171 u64 64),Z1627,Z1627⟩,(R (R Z2786 u102 102) u126 126),Z3831⟩,⟨⟨(R u84 Z1022 84),Z5660,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1877,(R (R Z7376 u16 16) u64 64),Z1877,Z1877⟩,(R Z2972 u26 26),(R (R Z4349 u22 22) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5000 u126 126),Z87,Z87⟩,⟨(R u90 Z1342 90),(R Z6725 u40 40),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7674 u40 40),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3415⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z5280 u79 79) u112 112),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1466,(R Z7000 u64 64),Z1466,Z1466⟩,Z2626,Z3658⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R Z5533 u23 23) u87 87),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨Z1672,(R Z7298 u16 16),Z1672,Z1672⟩,Z2844,Z3864⟩,⟨⟨(R u84 Z1038 84),(R Z5699 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1962,(R (R Z7396 u16 16) u64 64),Z1962,Z1962⟩,Z3067,(R (R (R Z4414 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5040 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1362,(R (R Z6778 u16 16) u64 64),Z1362,Z1362⟩,⟨(R u113 Z2507 113),(R Z7748 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R (R Z5423 u22 22) u23 23) u87 87) u102 102),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1515 u77 77) u125 125),(R Z7056 u16 16),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,(R u84 Z2670 84),Z3756⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5551 u23 23) u87 87) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z7326 u16 16) u40 40),Z1755,Z1755⟩,Z2876,Z4076⟩,⟨⟨Z1122,(R (R Z5738 u106 106) u112 112),Z1122,Z1122⟩,⟨(R (R Z2048 u101 101) u111 111),Z7458,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R u45 Z3113 45),Z4561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4927 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R (R Z5802 u106 106) u112 112),Z1146,Z1146⟩,⟨(R u43 Z2225 43),(R Z7546 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3308⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5229 u23 23) u79 79) u87 87) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,(R Z6870 u40 40),Z1411,Z1411⟩,⟨(R u49 Z2529 49),(R Z7795 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩,⟨⟨Z565,(R Z5460 u22 22),Z565,Z565⟩,⟨Z1573,(R Z7144 u64 64),Z1573,Z1573⟩,Z2746,Z3811⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R (R Z5574 u23 23) u87 87) u106 106),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1853,(R Z7358 u16 16),Z1853,Z1853⟩,(R (R Z2942 u105 105) u125 125),(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4969 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1283 90),(R Z6257 u16 16),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2250 43),(R Z7618 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3372⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5262 u79 79) u106 106),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u84 Z1447 84),(R (R Z6926 u16 16) u40 40),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2578 49),(R (R Z7839 u40 40) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩,⟨⟨Z612,(R (R Z5504 u22 22) u126 126),Z612,Z612⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7182 u16 16) u40 40),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R (R Z2809 u23 23) u63 63),Z3840⟩,⟨⟨(R u84 Z1026 84),Z5669,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1885,(R (R Z7382 u16 16) u64 64),Z1885,Z1885⟩,Z2999,(R Z4353 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5008,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1348 90),(R Z6747 u64 64),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),(R Z7684 u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,Z3433⟩,⟨⟨(R u1 Z414 1),(R (R Z5296 u79 79) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1472,(R Z7010 u40 40),Z1472,Z1472⟩,Z2639,Z3677⟩,⟨⟨(R u78 Z714 78),(R (R (R Z5537 u23 23) u87 87) u112 112),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1678,(R Z7305 u16 16),Z1678,Z1678⟩,(R Z2863 u40 40),Z3874⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z5713,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R (R Z1969 u40 40) u46 46),(R Z7417 u40 40),(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,Z3076,Z4476⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5048 u112 112),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1384,(R Z6792 u64 64),Z1384,Z1384⟩,⟨(R u113 Z2511 113),(R Z7765 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R u78 Z496 78),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1523,(R (R Z7062 u16 16) u40 40),Z1523,Z1523⟩,(R u84 Z2674 84),Z3761⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5555 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1780 u102 102),(R Z7334 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2880,(R Z4104 u112 112)⟩,⟨⟨Z1126,(R Z5743 u112 112),Z1126,Z1126⟩,⟨(R (R Z2100 u72 72) u112 112),Z7465,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z3176,(R Z4583 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4640 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,(R Z5750 u126 126),Z1133,Z1133⟩,⟨Z2175,(R (R Z7478 u40 40) u64 64),Z2175,Z2175⟩,(R u127 Z3242 127)⟩,⟨⟨(R u84 Z177 84),(R (R Z5215 u22 22) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1393,(R Z6833 u40 40),Z1393,Z1393⟩,⟨(R u113 Z2517 113),(R Z7775 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩,⟨⟨(R u43 Z519 43),(R Z5447 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z7067 u16 16) u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u49 Z2688 49),Z3767⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R (R Z5561 u23 23) u87 87) u102 102) u112 112),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u43 Z1801 43),(R Z7340 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2885,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4935 u79 79) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1238 84),(R (R Z5828 u102 102) u112 112),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2239 107),(R Z7582 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3320⟩,⟨⟨(R u8 Z251 8),(R Z5247 u79 79),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1432,(R Z6880 u64 64),Z1432,Z1432⟩,⟨(R u113 Z2550 113),(R Z7814 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3587⟩,⟨⟨(R Z587 u16 16),(R Z5477 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1599,(R Z7152 u40 40),Z1599,Z1599⟩,Z2764,Z3823⟩,⟨⟨(R Z988 u87 87),(R (R Z5581 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1864,(R (R Z7364 u16 16) u40 40),Z1864,Z1864⟩,Z2957,(R (R (R Z4315 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4974 u23 23) u87 87) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1334 90),(R Z6597 u64 64),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2278 107),(R Z7651 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3393⟩,⟨⟨(R u8 Z354 8),(R Z5268 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1452 90),(R Z6940 u40 40),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2602 113),(R Z7851 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩,⟨⟨Z617,(R (R Z5525 u23 23) u87 87),Z617,Z617⟩,⟨Z1658,(R Z7232 u40 40),Z1658,Z1658⟩,(R u127 Z2818 127),Z3848⟩,⟨⟨(R u84 Z1031 84),(R Z5683 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1892 45),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3035 107),(R (R Z4384 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5027 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1354 90),(R Z6770 u16 16),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u49 Z2491 49),(R (R Z7722 u40 40) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3462⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z5304 u79 79) u112 112),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1489,(R Z7023 u40 40),Z1489,Z1489⟩,(R Z2652 u20 20),Z3715⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5543 u23 23) u87 87) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7318 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2868,Z3881⟩,⟨⟨Z1077,(R (R Z5727 u102 102) u112 112),Z1077,Z1077⟩,⟨(R Z2021 u40 40),(R Z7433 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z3099,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4696 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1137,(R Z5765 u102 102),Z1137,Z1137⟩,⟨(R u43 Z2212 43),(R Z7487 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u84 Z187 84),(R (R Z5219 u22 22) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1400,Z6852,Z1400,Z1400⟩,⟨Z2522,(R Z7782 u40 40),Z2522,Z2522⟩,Z3546⟩,⟨⟨(R u43 Z531 43),(R Z5451 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1550 90),Z7087,(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u113 Z2720 113),Z3774⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5566 u23 23) u87 87) u106 106),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u107 Z1818 107),(R Z7345 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2892,(R Z4212 u79 79)⟩⟩,⟨⟨⟨Z35,(R Z4957 u22 22),Z35,Z35⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5853 u106 106) u112 112),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2243 43),(R Z7599 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3324⟩,⟨⟨(R u78 Z290 78),(R (R Z5252 u79 79) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1440 90),Z6902,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2554 113),(R (R Z7822 u40 40) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3602⟩,⟨⟨(R Z591 u16 16),(R Z5491 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z7162 u40 40) u64 64),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,(R Z2783 u102 102),Z3827⟩,⟨⟨(R u84 Z1019 84),(R Z5657 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1874,(R (R Z7369 u16 16) u64 64),Z1874,Z1874⟩,(R Z2968 u26 26),(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4994 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1338 90),(R (R Z6669 u40 40) u64 64),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2309 45),(R Z7667 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3410⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z5272 u79 79) u112 112),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u84 Z1457 84),(R Z6976 u40 40),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u113 Z2613 113),Z3651⟩,⟨⟨(R u45 Z637 45),(R (R Z5529 u23 23) u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1666,(R Z7279 u40 40),Z1666,Z1666⟩,(R Z2836 u87 87),Z3860⟩,⟨⟨(R u84 Z1035 84),(R Z5694 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1913,(R Z7393 u16 16),Z1913,Z1913⟩,(R u127 (R u107 Z3044 107) 127),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5032 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1359 90),(R Z6775 u16 16),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u49 Z2502 49),Z7737,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3467⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z5420 u22 22) u23 23) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1497,(R Z7033 u64 64),Z1497,Z1497⟩,Z2665,Z3733⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z5547 u23 23) u87 87),(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1748,(R Z7322 u16 16),Z1748,Z1748⟩,Z2873,(R Z4064 u22 22)⟩,⟨⟨(R Z1091 u87 87),(R Z5732 u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z2043 u101 101) u111 111),Z7453,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,Z3103,(R Z4532 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4923 u23 23) u79 79) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z5780 u112 112),Z1142,Z1142⟩,⟨(R u43 Z2222 43),Z7535,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5225 u23 23) u79 79) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1408,(R Z6863 u40 40),Z1408,Z1408⟩,⟨(R u49 Z2526 49),(R Z7790 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3557⟩,⟨⟨(R u107 Z554 107),(R Z5457 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u78 Z1559 78),(R Z7136 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2737,Z3799⟩,⟨⟨Z936,(R (R (R Z5570 u23 23) u87 87) u126 126),Z936,Z936⟩,⟨Z1833,(R Z7354 u16 16),Z1833,Z1833⟩,(R u113 Z2921 113),(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4964 u22 22) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1278 u26 26),(R (R Z5860 u106 106) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2247 43),Z7608,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3328⟩,⟨⟨(R u8 Z305 8),(R (R Z5256 u79 79) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u84 Z1444 84),(R Z6920 u16 16),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2558 113),(R (R Z7836 u40 40) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨Z602,(R (R Z5500 u22 22) u112 112),Z602,Z602⟩,⟨Z1630,(R Z7172 u64 64),Z1630,Z1630⟩,Z2787,Z3832⟩,⟨⟨(R u84 Z1023 84),(R Z5661 u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1879,(R (R Z7377 u16 16) u40 40),Z1879,Z1879⟩,(R u90 Z2976 90),(R (R Z4350 u22 22) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5004 u102 102),Z88,Z88⟩,⟨(R u90 Z1343 90),(R Z6730 u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7675 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3417⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z5281 u79 79),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1467,(R Z7003 u40 40),Z1467,Z1467⟩,Z2628,Z3668⟩,⟨⟨(R u78 Z711 78),(R (R (R Z5534 u23 23) u87 87) u102 102),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1673,(R Z7300 u16 16),Z1673,Z1673⟩,Z2847,Z3866⟩,⟨⟨(R u84 Z1039 84),(R (R Z5700 u112 112) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1964 u40 40) u46 46),(R (R Z7397 u16 16) u64 64),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,(R Z3073 u64 64),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5042 u106 106) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,Z6785,Z1364,Z1364⟩,⟨(R u113 Z2508 113),(R Z7753 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩,⟨⟨(R u78 Z486 78),(R (R (R (R Z5425 u22 22) u23 23) u87 87) u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1516 u77 77) u125 125),(R Z7058 u16 16),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,Z2671,Z3758⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5552 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R Z7328 u16 16),Z1756,Z1756⟩,Z2877,Z4077⟩,⟨⟨Z1123,(R Z5739 u106 106),Z1123,Z1123⟩,⟨Z2081,(R Z7460 u64 64),Z2081,Z2081⟩,(R u45 Z3115 45),(R Z4570 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4929 u79 79) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1147,(R (R Z5809 u112 112) u126 126),Z1147,Z1147⟩,⟨(R u107 Z2228 107),(R Z7551 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5230 u23 23) u79 79) u87 87) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R Z6871 u40 40),Z1413,Z1413⟩,⟨(R u49 Z2530 49),(R Z7796 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578⟩,⟨⟨Z567,(R Z5461 u22 22),Z567,Z567⟩,⟨Z1575,(R Z7146 u40 40),Z1575,Z1575⟩,Z2748,Z3813⟩,⟨⟨(R Z960 u20 20),(R (R (R (R Z5575 u23 23) u87 87) u106 106) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1858 u40 40),(R Z7360 u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2946,(R Z4238 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4970 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1284 90),(R (R Z6289 u16 16) u64 64),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2251 43),(R (R Z7622 u40 40) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3375⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5263 u79 79) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1448 84),(R Z6929 u16 16),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2579 49),(R (R Z7841 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨Z613,(R (R Z5521 u23 23) u87 87),Z613,Z613⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7184 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R (R Z2811 u23 23) u63 63),Z3842⟩,⟨⟨(R u84 Z1027 84),(R Z5674 u106 106),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1886,(R (R Z7383 u16 16) u40 40),Z1886,Z1886⟩,(R u43 Z3002 43),(R Z4355 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5009,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1349 90),(R Z6758 u40 40),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),Z7701,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,Z3434⟩,⟨⟨Z429,(R (R (R Z5298 u79 79) u106 106) u112 112),Z429,Z429⟩,⟨Z1473,Z7011,Z1473,Z1473⟩,Z2640,Z3680⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R (R Z5538 u23 23) u87 87),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7306 u16 16) u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2864 u40 40) u64 64),Z3875⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z5714,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1996,(R Z7422 u64 64),Z1996,Z1996⟩,(R Z3077 u64 64),(R Z4484 u102 102)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (R (R Z5208 u22 22) u23 23) u79 79) u87 87),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1385,(R Z6800 u40 40),Z1385,Z1385⟩,⟨(R u113 Z2512 113),Z7766,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R (R Z5429 u22 22) u23 23) u87 87) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z7063 u16 16),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,Z2675,Z3762⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5556 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1781 u106 106),(R Z7335 u16 16),(R Z1781 u106 106),(R Z1781 u106 106)⟩,Z2881,(R Z4116 u126 126)⟩,⟨⟨Z1127,(R Z5744 u112 112),Z1127,Z1127⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R Z7467 u64 64),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,(R (R Z3179 u46 46) u64 64),(R Z4604 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4644 u102 102) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1134,(R Z5756 u112 112),Z1134,Z1134⟩,⟨(R Z2176 u46 46),(R Z7482 u64 64),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u84 Z181 84),(R (R (R Z5216 u22 22) u79 79) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1397,(R Z6838 u64 64),Z1397,Z1397⟩,⟨(R u113 Z2518 113),(R Z7776 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨(R u43 Z522 43),(R (R Z5448 u22 22) u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1546 90),Z7074,(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R u49 Z2694 49),Z3769⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z5562 u23 23) u87 87) u102 102),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1802 43),(R Z7341 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2886,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4952 u22 22) u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1240 84),(R (R (R Z5830 u102 102) u112 112) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2240 107),Z7584,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨(R u8 Z260 8),(R Z5248 u79 79),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z6883 u64 64),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u113 Z2551 113),(R Z7816 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5482 u22 22) u102 102) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 Z1602 127),(R Z7158 u40 40),(R u127 Z1602 127),(R u127 Z1602 127)⟩,Z2773,Z3824⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5582 u23 23) u87 87) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1866,(R Z7365 u16 16),Z1866,Z1866⟩,Z2958,(R (R (R Z4316 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4975 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1335 90),(R Z6599 u64 64),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7654 u40 40),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3395⟩,⟨⟨(R u8 Z356 8),(R (R Z5269 u79 79) u102 102),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z6945 u64 64),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u113 Z2603 113),(R Z7852 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1659,Z7261,Z1659,Z1659⟩,(R u127 Z2821 127),Z3854⟩,⟨⟨(R u84 Z1032 84),(R (R Z5685 u102 102) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u45 Z1898 45),(R Z7388 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u127 (R u107 Z3037 107) 127),(R (R (R Z4390 u23 23) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5029 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1355 90),(R Z6771 u16 16),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u49 Z2495 49),(R Z7732 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3463⟩,⟨⟨Z459,(R (R (R Z5305 u79 79) u112 112) u126 126),Z459,Z459⟩,⟨Z1490,(R (R Z7026 u40 40) u64 64),Z1490,Z1490⟩,Z2659,Z3716⟩,⟨⟨(R Z749 u16 16),(R (R Z5544 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R (R Z7319 u16 16) u64 64),Z1731,Z1731⟩,Z2869,(R Z4056 u79 79)⟩,⟨⟨Z1078,(R Z5728 u102 102),Z1078,Z1078⟩,⟨Z2028,Z7436,Z2028,Z2028⟩,Z3100,(R Z4521 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4700 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1138,(R Z5772 u126 126),Z1138,Z1138⟩,⟨(R u43 Z2213 43),Z7499,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R Z189 u72 72),(R (R (R Z5220 u22 22) u79 79) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1401,(R Z6855 u64 64),Z1401,Z1401⟩,⟨(R u49 Z2523 49),(R Z7783 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3547⟩,⟨⟨(R u107 Z542 107),(R (R Z5452 u22 22) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z7112 u40 40),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R (R Z2731 u101 101) u125 125),Z3793⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u107 Z1819 107),(R (R Z7347 u16 16) u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2893,(R Z4213 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4960 u22 22) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R (R Z5854 u106 106) u112 112),Z1254,Z1254⟩,⟨(R u43 Z2244 43),Z7601,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5253 u79 79) u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6910,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u113 Z2555 113),(R Z7829 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3606⟩,⟨⟨Z593,(R (R (R Z5494 u22 22) u106 106) u112 112),Z593,Z593⟩,⟨Z1625,(R Z7166 u64 64),Z1625,Z1625⟩,(R (R Z2784 u102 102) u126 126),Z3829⟩,⟨⟨(R u84 Z1020 84),(R Z5658 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1875,(R (R Z7371 u16 16) u40 40),Z1875,Z1875⟩,(R Z2970 u26 26),(R Z4327 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4996 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1340 90),(R (R Z6671 u40 40) u64 64),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z2310 45),(R Z7672 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3412⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z5274 u79 79),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1458,(R Z6981 u64 64),Z1458,Z1458⟩,(R u113 Z2614 113),Z3653⟩,⟨⟨(R u45 Z638 45),(R (R (R Z5530 u23 23) u87 87) u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1670,(R Z7289 u64 64),Z1670,Z1670⟩,Z2840,Z3861⟩,⟨⟨(R u84 Z1036 84),(R (R Z5696 u106 106) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1949,(R (R Z7394 u16 16) u64 64),Z1949,Z1949⟩,(R u107 Z3045 107),(R (R Z4408 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5034 u102 102) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R Z6776 u16 16),Z1360,Z1360⟩,⟨(R u49 Z2505 49),(R Z7740 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨(R Z481 u14 14),(R (R (R Z5421 u22 22) u23 23) u87 87),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1503,(R Z7036 u64 64),Z1503,Z1503⟩,(R u84 Z2667 84),Z3735⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5548 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R Z7323 u16 16),Z1749,Z1749⟩,Z2874,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z1093,Z5734,Z1093,Z1093⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z7455 u40 40),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,Z3104,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4925 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1143,(R (R Z5781 u112 112) u126 126),Z1143,Z1143⟩,⟨(R u43 Z2223 43),(R Z7538 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5226 u23 23) u79 79) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1409,(R Z6868 u64 64),Z1409,Z1409⟩,⟨(R u49 Z2527 49),Z7791,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3559⟩,⟨⟨(R u107 Z558 107),(R (R Z5458 u22 22) u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z7139 u40 40),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2742,Z3800⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R (R (R Z5572 u23 23) u87 87) u106 106) u112 112),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1837,(R Z7355 u16 16),Z1837,Z1837⟩,(R u113 Z2928 113),(R (R Z4224 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4967 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1279 u26 26),(R Z5863 u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2248 43),(R Z7611 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3339⟩,⟨⟨(R u8 Z309 8),(R Z5258 u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1445,(R Z6923 u16 16),Z1445,Z1445⟩,⟨Z2575,(R Z7837 u40 40),Z2575,Z2575⟩,Z3615⟩,⟨⟨Z609,(R (R (R Z5501 u22 22) u112 112) u126 126),Z609,Z609⟩,⟨Z1636,(R Z7173 u16 16),Z1636,Z1636⟩,Z2790,Z3833⟩,⟨⟨(R u84 Z1024 84),(R Z5664 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1880,(R Z7379 u16 16),Z1880,Z1880⟩,(R u90 Z2987 90),(R (R Z4351 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5006 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1344 90),(R Z6732 u16 16),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7676 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3418⟩,⟨⟨Z406,(R (R (R Z5287 u79 79) u102 102) u112 112),Z406,Z406⟩,⟨Z1468,Z7005,Z1468,Z1468⟩,Z2633,Z3670⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R (R Z5535 u23 23) u87 87),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨Z1674,(R (R Z7301 u16 16) u40 40),Z1674,Z1674⟩,Z2853,Z3868⟩,⟨⟨(R u84 Z1040 84),(R Z5705 u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R (R Z1965 u40 40) u46 46),Z7398,(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,(R Z3074 u64 64),Z4470⟩⟩,⟨⟨⟨Z139,(R Z5043 u106 106),Z139,Z139⟩,⟨Z1365,(R Z6787 u40 40),Z1365,Z1365⟩,⟨(R u113 Z2509 113),(R Z7755 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨(R u90 Z488 90),(R (R (R (R Z5426 u22 22) u23 23) u87 87) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z7059 u16 16),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,(R u84 Z2672 84),Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5553 u23 23) u87 87) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z7331 u16 16) u64 64),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,Z2878,Z4079⟩,⟨⟨Z1124,(R Z5740 u106 106),Z1124,Z1124⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R Z7462 u40 40),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,(R u45 Z3124 45),(R Z4572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4931 u79 79) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R Z5819 u102 102),Z1201,Z1201⟩,⟨(R u107 Z2229 107),(R Z7553 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5231 u23 23) u79 79) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1419,(R Z6872 u40 40),Z1419,Z1419⟩,⟨(R u49 Z2531 49),(R Z7797 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3581⟩,⟨⟨Z568,(R (R Z5462 u22 22) u126 126),Z568,Z568⟩,⟨Z1578,Z7147,Z1578,Z1578⟩,(R Z2756 u22 22),Z3816⟩,⟨⟨(R Z962 u23 23),(R (R (R Z5577 u23 23) u87 87) u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1859 u40 40),(R (R Z7361 u16 16) u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2947,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4971 u23 23) u87 87) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1286 90),(R (R Z6291 u16 16) u64 64),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2252 43),(R Z7629 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3378⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z5264 u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1449,(R (R Z6931 u16 16) u64 64),Z1449,Z1449⟩,⟨(R u49 Z2587 49),(R Z7845 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩,⟨⟨Z614,(R (R Z5522 u23 23) u87 87),Z614,Z614⟩,⟨(R (R Z1651 u16 16) u64 64),Z7195,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R (R Z2812 u23 23) u63 63),Z3843⟩,⟨⟨(R u84 Z1028 84),Z5676,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1887,(R (R Z7384 u16 16) u40 40),Z1887,Z1887⟩,(R u43 Z3007 43),(R Z4357 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5010 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1350 90),(R Z6764 u16 16),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7704 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3437⟩,⟨⟨(R u65 Z434 65),(R (R Z5299 u79 79) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1474,(R Z7015 u64 64),Z1474,Z1474⟩,Z2645,Z3684⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R (R Z5539 u23 23) u87 87),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7308 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R (R Z2865 u40 40) u64 64),Z3877⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5722,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2017 u40 40),Z7426,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R Z3078 u64 64),(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5210 u22 22) u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1387,(R Z6812 u40 40),Z1387,Z1387⟩,⟨(R u113 Z2513 113),(R Z7767 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5443 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z7064 u16 16),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,Z2681,Z3763⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z5557 u23 23) u87 87) u126 126),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z7336 u16 16),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,Z2882,(R (R Z4194 u22 22) u79 79)⟩,⟨⟨Z1128,(R (R Z5745 u112 112) u126 126),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7468 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3181 u46 46) u64 64),Z4612⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24021 ok24021)
