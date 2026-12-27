import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s25101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116985077504344104) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 9371765739143089799212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 1062926485121531916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15973810384) (lf 8707709977384637136946) (lf 15973810384) (lf 15973810384))) (node (node (lf 110511187435657) (lf 7084234350616960499728) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723149) (lf 1144030862041055308) (lf 59927477723149) (lf 59927477723149)) (node (lf 1990867) (lf 7231889370199221420052) (lf 1990867) (lf 1990867)) (lf 3219847)) (node (node (lf 10035389090457605734408) (lf 9371720692151699734552) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11363716799950965997588) (lf 116009885630506) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 999920077649821850) (lf 114359947362360) (lf 999920077649821850) (lf 999920077649821850)) (lf 3178821)) (node (node (lf 1269787) (lf 139646433230876) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 7231970428395444469768) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 846767993437683750) (lf 1908841) (lf 1908841)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 1144021519279570988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1116987273641721900) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769480) (lf 7674701295563557027852) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523800631) (lf 7674701321951836094524) (lf 8523800631) (lf 8523800631))) (node (node (lf 13624254603) (lf 756683908678221840) (lf 13624254603) (lf 13624254603)) (node (lf 16040419495) (lf 122604673761288) (lf 16040419495) (lf 16040419495)) (node (lf 581655) (lf 855765297222058004) (lf 581655) (lf 581655)) (lf 3375377)) (node (node (lf 936836693155217544) (lf 9371900836136794882072) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107986125593821334) (lf 122608163455024) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288977) (lf 7674593222366639472676) (lf 6510288977) (lf 6510288977)) (lf 3539279)) (node (node (lf 10551960965571011592206) (lf 7822284265248361283614) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 666609713886167052) (lf 140200551833759) (lf 140200551833759)) (node (lf 16712016041) (lf 9003083055948826001446) (lf 16712016041) (lf 16712016041)) (lf 1116999919636250640))) (node (node (node (lf 11074117765) (lf 107215269396544) (lf 11074117765) (lf 11074117765)) (node (lf 1342096881098178570) (lf 9371900852629469298742) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 61028331806735) (lf 7231970431693979353102) (lf 61028331806735) (lf 61028331806735)) (lf 113643491687329514818043960)) (node (node (lf 774698310208405636) (lf 900799095412162576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 1004406080392364044) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023575) (lf 882795697656070180) (lf 2023575) (lf 2023575)) (lf 3473695)) (node (node (lf 116558434312324) (lf 1144006672784883740) (lf 116558434312324) (lf 116558434312324)) (node (lf 8120639529) (lf 6936615357632695353352) (lf 8120639529) (lf 8120639529)) (node (lf 1597603) (lf 936838887815643172) (lf 1597603) (lf 1597603)) (lf 3473761)) (node (node (lf 105563922088088) (lf 7084324435803647606824) (lf 105563922088088) (lf 105563922088088)) (node (lf 12953567392) (lf 882793497290637324) (lf 12953567392) (lf 12953567392)) (node (lf 13429720636300764741676) (lf 7674692304856976687146) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 107215269134364))) (node (node (node (lf 22541666230281) (lf 139651063988300) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416811) (lf 927847082797678656) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 1062937482922655764) (lf 44535523155985) (lf 44535523155985)) (lf 15839494332)) (node (node (lf 10671480967) (lf 864774695634042904) (lf 10671480967) (lf 10671480967)) (node (lf 4094058517) (lf 129757338665068) (lf 4094058517) (lf 4094058517)) (node (lf 14564270233) (lf 97867272699952) (lf 14564270233) (lf 14564270233)) (lf 3211569)) (node (node (lf 10330428896601853558792) (lf 954868679756480540) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103366039781530) (lf 747672308155727880) (lf 103366039781530) (lf 103366039781530)) (node (lf 15906676901) (lf 1044925280483213348) (lf 15906676901) (lf 15906676901)) (lf 3342701)) (node (node (lf 774711505958748292) (lf 864783493874843688) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 954873085387358340) (lf 9002749775282748817420) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943823) (lf 130849266139184) (lf 16040943823) (lf 16040943823)) (lf 878307491057238046)))) (node (node (node (node (lf 1106053) (lf 878301994438541356) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 7822284272944942678060) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 9002812825677532119052) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577896691) (lf 9003056040948131495986) (lf 16577896691) (lf 16577896691))) (node (node (lf 7379382255801213173892) (lf 864770297587531792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 954876377143345230) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632900) (lf 81367618945044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326211)) (node (node (lf 88520417992841) (lf 9371765728147973521432) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638441930791) (lf 950362886877184042) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321693) (lf 855787294031331388) (lf 6510321693) (lf 6510321693)) (lf 3342661)) (node (node (lf 10671579283) (lf 756691605259616286) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117047) (lf 8781496930589865377800) (lf 140200686117047) (lf 140200686117047)) (node (lf 108807751456828358694338600) (lf 7010564480006927826982) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 878288798419763216))) (node (node (node (lf 2483101701) (lf 100066497658934) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 864791189114060854) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 765699907113009166) (lf 15772278987) (lf 15772278987)) (node (lf 16712130743) (lf 8707746011679214305340) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 774698307187736592) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 1004384090159480844) (lf 12819161231) (lf 12819161231)) (node (lf 1827033) (lf 1098959680723943444) (lf 1827033) (lf 1827033)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 756691601501437980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 1004407182454145074) (lf 3825655833) (lf 3825655833)) (node (lf 876647) (lf 6567806592340562624548) (lf 876647) (lf 876647)) (lf 3473749)) (node (node (lf 88521357582479) (lf 7822320294045380313118) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260913) (lf 7010429357724455305228) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449976939) (lf 855777391849898026) (lf 7449976939) (lf 7449976939)) (lf 878288798956634136))) (node (node (node (lf 13221798021) (lf 1144021520621748288) (lf 13221798021) (lf 13221798021)) (node (lf 1417387) (lf 900825483691229248) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929432590) (lf 8781496933888400261134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905708437736)) (node (node (lf 94567463469188) (lf 9371846788543219826704) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369129474381414416) (lf 950352989795991572) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5973385289) (lf 765703206855852070) (lf 5973385289) (lf 5973385289)) (lf 3195173)) (node (node (lf 3691241495) (lf 1144008871808172060) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023577) (lf 666607515399782408) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 801730897383931940) (lf 7047258181) (lf 7047258181)) (lf 3195235)) (node (node (lf 319523) (lf 7822194198753371848744) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1071944681640542220) (lf 1614019) (lf 1614019)) (node (lf 1941739) (lf 9003074050948594499626) (lf 1941739) (lf 1941739)) (lf 116559171977244))) (node (node (node (lf 79790579942186610048679940) (lf 1144027568137027662) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 9150539929242110165056) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395977) (lf 6567779561946705330196) (lf 53331750395977) (lf 53331750395977)) (lf 8523735103)) (node (node (lf 9346855575561) (lf 6715326495137909162008) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852154901) (lf 122606552743972) (lf 7852154901) (lf 7852154901)) (node (lf 761883) (lf 107762877497392) (lf 761883) (lf 761883)) (lf 3506485)) (node (node (lf 10330573028832560971784) (lf 109957605818396) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 765686706665242632) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 7674692301558441803812) (lf 1892455) (lf 1892455)) (lf 3342703)) (node (node (lf 1026915284114751620) (lf 9371846801737359360040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302198343) (lf 765688906225369100) (lf 5302198343) (lf 5302198343)) (node (lf 1958119) (lf 936852081955274800) (lf 1958119) (lf 1958119)) (lf 954852741804097566)))) (node (node (node (node (lf 1597573) (lf 900827139401121836) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 9371846803936382615596) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 1071933684510556172) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121131093) (lf 1044938474622779448) (lf 8121131093) (lf 8121131093))) (node (node (lf 7379454317793767399556) (lf 1116971880478375952) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 9372062995410194464846) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470204565) (lf 1062930883168043028) (lf 134704470204565) (lf 134704470204565)) (lf 3227913)) (node (node (lf 114908697043081) (lf 7822284261949826400280) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 1044951123436044330) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810645) (lf 1062952876890751036) (lf 1810645) (lf 1810645)) (lf 3457353)) (node (node (lf 1269899) (lf 9150359766565317345310) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 8707800026287440527368) (lf 1564855) (lf 1564855)) (node (lf 15638257865) (lf 1044926379994841126) (lf 15638257865) (lf 15638257865)) (lf 864780748316999696))) (node (node (node (lf 2483200005) (lf 1144021519950659638) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 9150449851752004452406) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 6567779558648170446862) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114783927) (lf 8781713131959281877052) (lf 17114783927) (lf 17114783927))) (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465014505614) (lf 1004392886252634124) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728711) (lf 9002866873271107174420) (lf 1728711) (lf 1728711)) (lf 3391773)) (node (node (lf 5704458261) (lf 954849988058529820) (lf 5704458261) (lf 5704458261)) (node (lf 66524816023607) (lf 122608297689144) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 7674611236765148987428) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 8191210140627843104910) (lf 1144001175227039774) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592305) (lf 9002677717688710758412) (lf 4362592305) (lf 4362592305)) (node (lf 15906726091) (lf 1098971775351783466) (lf 15906726091) (lf 15906726091)) (lf 107212584878104))) (node (node (node (lf 2617368583) (lf 109964249792584) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 9150485886046581620800) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297862) (lf 87970862727188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905574121688)) (node (node (lf 87420906365067) (lf 1143993478645645328) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 1004406080929234964) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1044926383753330726) (lf 8120967257) (lf 8120967257)) (lf 3162407)) (node (node (lf 12282175639) (lf 927841584031383580) (lf 12282175639) (lf 12282175639)) (node (lf 12685041835) (lf 87970057486344) (lf 12685041835) (lf 12685041835)) (node (lf 7852564549) (lf 7674647265562168016932) (lf 7852564549) (lf 7852564549)) (lf 3228009)) (node (node (lf 1368227) (lf 7084369471799921393704) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 6567779557548658819084) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 1062947375842476080) (lf 15906676909) (lf 15906676909)) (lf 136350381572124))) (node (node (node (lf 79791760605869320014209028) (lf 1144030866671910996) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055082509) (lf 109957605851208) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 7231862348601457147924) (lf 14027448521) (lf 14027448521)) (lf 140203706269886)) (node (node (lf 44531361898505) (lf 6715371531134182948888) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825508373) (lf 950362886474530852) (lf 3825508373) (lf 3825508373)) (node (lf 1007643) (lf 134151156957232) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 88520954912905) (lf 6443073564) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581245) (lf 936823494652854280) (lf 1581245) (lf 1581245)) (node (lf 6912794663) (lf 9002857874867945439268) (lf 6912794663) (lf 6912794663)) (lf 3408249)) (node (node (lf 10847144904496058220550) (lf 954855486422417448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 9002776796880513089548) (lf 15503843527) (lf 15503843527)) (node (lf 17114718443) (lf 1062953972912341040) (lf 17114718443) (lf 17114718443)) (lf 1116999920575774750)))) (node (node (node (node (lf 1204363) (lf 94568939520044) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 927836087681400876) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769540) (lf 7674692288364302270476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712114389) (lf 1062953972912341048) (lf 16712114389) (lf 16712114389))) (node (node (lf 2885804043) (lf 6346436645261274316816) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 1144050653250650208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002017000365523092) (lf 7010564470111323176980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 7674566190327676371080) (lf 9371846792941266337816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802505322663) (lf 122607492284464) (lf 135802505322663) (lf 135802505322663)) (node (lf 778271) (lf 6567788577942053109796) (lf 778271) (lf 778271)) (lf 3457357)) (node (node (lf 10478164998020038606860) (lf 9150404802561591132190) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2089151) (lf 6936615359831718608908) (lf 2089151) (lf 2089151)) (node (lf 15638241481) (lf 8560136018197622521894) (lf 15638241481) (lf 15638241481)) (lf 954852740864573456))) (node (node (node (lf 10000343173) (lf 927848738507571264) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 100062001201206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 846754799298150414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8121131113)) (node (node (lf 81000834017453136196747268) (lf 7822284257551779889168) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130854635749518) (lf 122604942131212) (lf 130854635749518) (lf 130854635749518)) (node (lf 2023647) (lf 90170691289124) (lf 2023647) (lf 2023647)) (lf 3522845)) (node (node (lf 83572884127876) (lf 819747494782369820) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362543145) (lf 129757338239032) (lf 4362543145) (lf 4362543145)) (node (lf 1892547) (lf 801730896981262372) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 106113677910169) (lf 1116979577060327454) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362543153) (lf 801728703997820940) (lf 4362543153) (lf 4362543153)) (node (lf 15772246187) (lf 846770192461004842) (lf 15772246187) (lf 15772246187)) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 116561319460940) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 105559559340096) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 855771900063236116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 15906611389)) (node (node (lf 10671497359) (lf 9371900831738748370960) (lf 10671497359) (lf 10671497359)) (node (lf 3825623077) (lf 14966587440) (lf 3825623077) (lf 3825623077)) (node (lf 14564368585) (lf 882798996190953514) (lf 14564368585) (lf 14564368585)) (lf 3162411)) (node (node (lf 12282159239) (lf 1144014369366392860) (lf 12282159239) (lf 12282159239)) (node (lf 12819194011) (lf 738665108900970504) (lf 12819194011) (lf 12819194011)) (node (lf 15638241477) (lf 9002812838871671652388) (lf 15638241477) (lf 15638241477)) (lf 3195245)) (node (node (lf 3020234789) (lf 7379562412976084877352) (lf 3020234789) (lf 3020234789)) (node (lf 97926681115943859833552900) (lf 7674584201973245181964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1648378493627318350) (lf 104457765847088) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 878296495940796446))) (node (node (node (lf 84122371432581) (lf 139651063988320) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 1144024264971386952) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912791167120) (lf 7010510426915794632724) (lf 114912791167120) (lf 114912791167120)) (lf 8523620417)) (node (node (lf 44533509398541) (lf 6715389545532692463640) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236837) (lf 1044957720103157796) (lf 7852236837) (lf 7852236837)) (node (lf 1810587) (lf 1062947379332612146) (lf 1810587) (lf 1810587)) (lf 3473729)) (node (node (lf 972865490711134356) (lf 1144027563506122780) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356211743) (lf 9002812823478508863496) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911015) (lf 9003074047650059616292) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 127005875314855) (lf 9372062974519473537064) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 855760899175481356) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927441) (lf 855781789896474674) (lf 16040927441) (lf 16040927441)) (lf 878296496611885096))))) (node (node (node (node (node (lf 90117) (lf 1116999921246863400) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 7379562415175108132908) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 1098955282677366796) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15839592656) (lf 9002857882564526833714) (lf 15839592656) (lf 15839592656))) (node (node (lf 110512261177481) (lf 9371630615761105649680) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059301) (lf 136347495694412) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 8707628896098669903892) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 79724190736521) (lf 7084369463003828371480) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 122606955397162) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 127554087092280) (lf 1810525) (lf 1810525)) (lf 3195205)) (node (node (lf 2080612379) (lf 1144050653250650140) (lf 2080612379) (lf 2080612379)) (node (lf 12953575583) (lf 7674692286165279014920) (lf 12953575583) (lf 12953575583)) (node (lf 66527500509225) (lf 936839987327270950) (lf 66527500509225) (lf 66527500509225)) (lf 3277185))) (node (node (node (lf 1089541) (lf 864791194952532022) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1144008871808598060) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 8707718963693170966540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712130803) (lf 8781505966376422457404) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 9150341744470226436112) (lf 11476787339) (lf 11476787339)) (node (lf 12819193999) (lf 950373879711924232) (lf 12819193999) (lf 12819193999)) (node (lf 974871) (lf 882786895388934164) (lf 974871) (lf 974871)) (lf 3457297)) (node (node (lf 10134659219) (lf 1116976278525444120) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 127558314950704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517712) (lf 8560036937906308562980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375445)) (node (node (lf 10551960982613777399830) (lf 864777996316704798) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 6567707499954620760076) (lf 17114325151) (lf 17114325151)) (node (lf 15638012073) (lf 801734195516145706) (lf 15638012073) (lf 15638012073)) (lf 1144003925214478352))) (node (node (node (lf 13221601413) (lf 1116998271643877440) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966025822242) (lf 1116992771199860790) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 100949364644900102929465414) (lf 7674692289463813898254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905775554793)) (node (node (lf 79174300680324) (lf 7822320286348798918672) (lf 79174300680324) (lf 79174300680324)) (node (lf 11215908654132547092496) (lf 1062965519932293132) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9076798002143725928598) (lf 1044925284241702948) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3490079)) (node (node (lf 1237015) (lf 864785690750451740) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 720657313366704136) (lf 8120639513) (lf 8120639513)) (node (lf 8929278100447367282850) (lf 1044925280483147812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145)) (node (node (lf 105563922088080) (lf 7379472340983537303592) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953551008) (lf 936836692819181580) (lf 12953551008) (lf 12953551008)) (node (lf 1639370194860736556) (lf 8560136020396645777450) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 109964249595932))) (node (node (node (lf 40133852274697) (lf 954876383787122766) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898341) (lf 9150512907644345892928) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 1098966279941685268) (lf 53331750412361) (lf 53331750412361)) (lf 2089087)) (node (node (lf 13892837519) (lf 83569326391320) (lf 13892837519) (lf 13892837519)) (node (lf 7852236851) (lf 950352990869733412) (lf 7852236851) (lf 7852236851)) (node (lf 16711884953) (lf 10737877040) (lf 16711884953) (lf 16711884953)) (lf 3244337)) (node (node (lf 10330573011789929414664) (lf 105559559241756) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104465551409306) (lf 6936723444023752441864) (lf 104465551409306) (lf 104465551409306)) (node (lf 16443547845) (lf 1062939679261130788) (lf 16443547845) (lf 16443547845)) (lf 3162479)) (node (node (lf 1026915284316102818) (lf 9150449844055423057960) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026930679425286276) (lf 6936723446222775697420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958123) (lf 134148203675696) (lf 1958123) (lf 1958123)) (lf 900827138461597726)))) (node (node (node (node (lf 1138821) (lf 864785697394393132) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 864785692898099244) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 846753699786588172) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662515) (lf 9003074055346641010738) (lf 16443662515) (lf 16443662515))) (node (node (lf 7379454313395251101828) (lf 79169937702928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 9371900865823608832078) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 846758097833033748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 114908697059465) (lf 7379562404179991855128) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 1004406082405629994) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820749) (lf 882808891795603516) (lf 6241820749) (lf 6241820749)) (lf 3342663)) (node (node (lf 10671579275) (lf 9371702681051725103134) (lf 10671579275) (lf 10671579275)) (node (lf 12953575583) (lf 7674701293364533772296) (lf 12953575583) (lf 12953575583)) (node (lf 13282196222757367775272) (lf 8781451911086266007590) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 878294295977984016))) (node (node (node (lf 4630585349) (lf 107214598307894) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 7600923349557583544374) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 87970460073998) (lf 13893197963) (lf 13893197963)) (node (lf 17114783987) (lf 8781532987974186729532) (lf 17114783987) (lf 17114783987))) (node (node (lf 24740957921293) (lf 9150359758868735950864) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583335) (lf 738667310273036300) (lf 16040583335) (lf 16040583335)) (node (lf 1777863) (lf 7231970434992514236436) (lf 1777863) (lf 1777863)) (lf 3424537)) (node (node (lf 1220629) (lf 864777994168942620) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 1062972119552196658) (lf 8120639543) (lf 8120639543)) (node (lf 106994141370981130044981282) (lf 765702100364902436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490133)) (node (node (lf 105014166282383) (lf 900806793335734302) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592317) (lf 7231790286609372577804) (lf 4362592317) (lf 4362592317)) (node (lf 7315742763) (lf 936842186350526506) (lf 7315742763) (lf 7315742763)) (lf 864780748853870616))) (node (node (node (lf 7231862348606289805445) (lf 109964249628744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 7600959383852160712768) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967755) (lf 738678309751390228) (lf 131405666967755) (lf 131405666967755)) (lf 136905708437720)) (node (node (lf 94567664820356) (lf 954842291477512208) (lf 94567664820356) (lf 94567664820356)) (node (lf 1369129474381381648) (lf 122605479002132) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8120901717) (lf 91270202916902) (lf 8120901717) (lf 8120901717)) (lf 3227941)) (node (node (lf 10268893331) (lf 864791188308672540) (lf 10268893331) (lf 10268893331)) (node (lf 66524279021593) (lf 7674512142180183867400) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 6936777502612443775012) (lf 7852630117) (lf 7852630117)) (lf 3309923)) (node (node (lf 352291) (lf 774711501327269928) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 1098966279404814348) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 97860293378096) (lf 15906726061) (lf 15906726061)) (lf 116561319460892))) (node (node (node (lf 79791760605864921497911300) (lf 116559172075604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 9371900858127027437632) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388905489) (lf 738671706507608084) (lf 44535388905489) (lf 44535388905489)) (lf 115457101795695841518534718)) (node (node (lf 26939175854093) (lf 711652310450946072) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107685) (lf 950357388916310052) (lf 4094107685) (lf 4094107685)) (node (lf 1007699) (lf 114359947362352) (lf 1007699) (lf 1007699)) (lf 3522869)) (node (node (lf 88520954929301) (lf 1117002666804314140) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221912093) (lf 6936741458422261956616) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449944167) (lf 8560136017098110894116) (lf 7449944167) (lf 7449944167)) (lf 3482023)) (node (node (lf 1368103) (lf 92365419806760) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 6936741460621285212172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718415) (lf 1044938474622779440) (lf 17114718415) (lf 17114718415)) (lf 954870333990141982)))) (node (node (node (node (lf 1138823) (lf 107213927055404) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 94564443062316) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 1098955282677432332) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712114419) (lf 1062952873400696888) (lf 16712114419) (lf 16712114419))) (node (node (lf 1138699) (lf 1143993478645252112) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 1117009263874277460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 1098959680723877908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 114909770817677) (lf 864774697781821464) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 1062965521945559082) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1098992669026058320) (lf 794719) (lf 794719)) (lf 3375437)) (node (node (lf 10478020865789331144716) (lf 9371720695450234617886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 8781587002582412951560) (lf 12819292319) (lf 12819292319)) (node (lf 15638257833) (lf 7010609516003201613862) (lf 15638257833) (lf 15638257833)) (lf 878307490117713936))) (node (node (node (lf 4630683653) (lf 900827140743299136) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 9371810780636921724982) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 6936714440123032567822) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 80999653353768227677749252) (lf 7379562399781945344016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130854635782310) (lf 950352989259120652) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023635) (lf 9003074038853966594068) (lf 2023635) (lf 2023635)) (lf 3440925)) (node (node (lf 5704491029) (lf 86867861291036) (lf 5704491029) (lf 5704491029)) (node (lf 31339772715033) (lf 122608700391480) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876163) (lf 8560054952304818077732) (lf 1876163) (lf 1876163)) (lf 3539287)) (node (node (lf 8191210140627843072142) (lf 7822347315643144585246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222010417) (lf 738678309214519308) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906726059) (lf 801734195918815274) (lf 15906726059) (lf 15906726059)) (lf 927848735823216664))) (node (node (node (lf 4765048839) (lf 1117002671837872200) (lf 4765048839) (lf 4765048839)) (node (lf 1400971) (lf 9371846814931498893376) (lf 1400971) (lf 1400971)) (node (lf 8191291231262545068174) (lf 801728704534691860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443613405)) (node (node (lf 9731956875) (lf 7822347307946563190800) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 1062972117538930708) (lf 16308953267) (lf 16308953267)) (node (lf 6510288921) (lf 93469226172458) (lf 6510288921) (lf 6510288921)) (lf 3211559)) (node (node (lf 10671546515) (lf 954863182198259740) (lf 10671546515) (lf 10671546515)) (node (lf 12685041819) (lf 846764700003172360) (lf 12685041819) (lf 12685041819)) (node (lf 6778560549) (lf 8560090981101837107236) (lf 6778560549) (lf 6778560549)) (lf 3309929)) (node (node (lf 1400995) (lf 819747496258879528) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 738667308461096972) (lf 46734412128261) (lf 46734412128261)) (node (lf 1957999) (lf 1071954575231434800) (lf 1957999) (lf 1957999)) (lf 136352529055772))) (node (node (node (lf 84122371432583) (lf 136350381572192) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 1144024264971223112) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858284177) (lf 8560027921910960783380) (lf 114912858284177) (lf 114912858284177)) (lf 1148553160883421374)) (node (node (lf 44533509398543) (lf 7084306412609045069848) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852204069) (lf 1004406082002976804) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608356753915930) (lf 97867272749106) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375425)) (node (node (lf 119307817394325) (lf 136347495530524) (lf 119307817394325) (lf 119307817394325)) (node (lf 1548461) (lf 1044909887320358920) (lf 1548461) (lf 1548461)) (node (lf 16040927463) (lf 7231979450987862016036) (lf 16040927463) (lf 16040927463)) (lf 3424633)) (node (node (lf 12282306727) (lf 9371900844932887904296) (lf 12282306727) (lf 12282306727)) (node (lf 8486430125394151096454) (lf 801717702841729036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718415) (lf 1098982770468175920) (lf 17114718415) (lf 17114718415)) (lf 1144003926154002462)))) (node (node (node (node (lf 1597579) (lf 107213927219244) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 9371873825534146887724) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 8560136003903971360780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547861) (lf 1098982770468175928) (lf 16443547861) (lf 16443547861))) (node (node (lf 9597722763) (lf 7084306408210998558736) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 1004392885984198664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 729159) (lf 8707664924895688933396) (lf 729159) (lf 729159)) (lf 3244301)) (node (node (lf 936828446616682632) (lf 1143997876692156440) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855784546461073558) (lf 14160429104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827023) (lf 747687701855387684) (lf 1827023) (lf 1827023)) (lf 3539277)) (node (node (lf 85837127663780156267462668) (lf 9371765731446508404766) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 720657313635139596) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 8707709970787567370278) (lf 15638241449) (lf 15638241449)) (lf 954870333050617872))) (node (node (node (lf 11074084997) (lf 954868685058244672) (lf 11074084997) (lf 11074084997)) (node (lf 127554691580040) (lf 1144014369366573110) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827939109294114947084) (lf 9002812826777043746830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8121131065)) (node (node (lf 81000834017453136398098436) (lf 864770299735310352) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416605737) (lf 116007872430092) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826967) (lf 801730904363253796) (lf 1826967) (lf 1826967)) (lf 3359007)) (node (node (lf 954846693886673028) (lf 864783491727163420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 720652915320127496) (lf 4362543129) (lf 4362543129)) (node (lf 1990891) (lf 90163711967268) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 106113677910161) (lf 1144001175227203614) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806208975238779568176) (lf 87970325921804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1071986469458493610) (lf 1062942977796014122) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 107212987154460))) (node (node (node (lf 11208417415) (lf 13087014988) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 1116998268757835840) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 882793497827508244) (lf 1712209) (lf 1712209)) (lf 16376496348)) (node (node (lf 113810124972175) (lf 1116971880478933008) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825623061) (lf 122607493185586) (lf 3825623061) (lf 3825623061)) (node (lf 16711885013) (lf 1044928582776586282) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 1253401) (lf 900825483422728220) (lf 1253401) (lf 1253401)) (node (lf 12013887643) (lf 6567779555349635563528) (lf 12013887643) (lf 12013887643)) (node (lf 15638241445) (lf 846766893926121508) (lf 15638241445) (lf 15638241445)) (lf 3244397)) (node (node (lf 88255274378863047984037892) (lf 864783492532666408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 8560027917512914272268) (lf 125908377215173) (lf 125908377215173)) (node (lf 1648386740300103758) (lf 114354578456624) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 819744752982736926))) (node (node (node (lf 92918464454789) (lf 1144050655733727352) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124849165) (lf 9372062992111659581512) (lf 33538124849165) (lf 33538124849165)) (node (lf 696403) (lf 765693303735009300) (lf 696403) (lf 696403)) (lf 8120967233)) (node (node (lf 44533509398537) (lf 7084324427007554584600) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236821) (lf 1062965521542905892) (lf 7852236821) (lf 7852236821)) (node (lf 1827019) (lf 1098976176351641650) (lf 1827019) (lf 1827019)) (lf 3506497)) (node (node (lf 972861642219094152) (lf 116554675683356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956087) (lf 846751500763332616) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577781927) (lf 765703199339659302) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 12282290311) (lf 7084369473998944649260) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 882782497342357516) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709713) (lf 1044932977064607794) (lf 15906709713) (lf 15906709713)) (lf 878307491728326696))))) (node (node (node (node (node (lf 90119) (lf 1144021519011135528) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 864785691555921964) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 801717703244398604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990771) (lf 9002866889763781591090) (lf 1990771) (lf 1990771))) (node (node (lf 110512261243017) (lf 711647907975233552) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 139646433230924) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9002776801278559600660) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 88520417992845) (lf 819738701508034584) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638441930803) (lf 950357389318963242) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510321749) (lf 129753110380600) (lf 6510321749) (lf 6510321749)) (lf 3227973)) (node (node (lf 1946378259) (lf 6346436652957855711262) (lf 1946378259) (lf 1946378259)) (node (lf 17114341567) (lf 8560136001704948105224) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757368004648) (lf 1044926379994775590) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 878285499884830736))) (node (node (node (lf 872488965) (lf 878307492667850806) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 9372062976718496792620) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 7674728317161321299980) (lf 1663051) (lf 1663051)) (node (lf 17114800375) (lf 7674728343549600366652) (lf 17114800375) (lf 17114800375))) (node (node (lf 13624500363) (lf 9371702673355143708688) (lf 13624500363) (lf 13624500363)) (node (lf 16040583339) (lf 1004417075240370184) (lf 16040583339) (lf 16040583339)) (node (lf 103367511432038938879508502) (lf 936830091722686484) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522833)) (node (node (lf 10403094675) (lf 1143997876692320280) (lf 10403094675) (lf 10403094675)) (node (lf 4362543159) (lf 129756532932656) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 8781397866791225835556) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 10551960982613777399822) (lf 9150449838557864919070) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 666609714423037964) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 93462246850602) (lf 136904835670185) (lf 136904835670185)) (lf 1144021517400522768))) (node (node (node (lf 11074183301) (lf 1116999922857476160) (lf 11074183301) (lf 11074183301)) (node (lf 10994736873683535806474) (lf 1144014369366736950) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 8560136005003482988558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905641238745)) (node (node (lf 774698310208405636) (lf 900799096754339856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381414440) (lf 1062972117002059788) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1777753) (lf 1062939682751217700) (lf 1777753) (lf 1777753)) (lf 3522847)) (node (node (lf 2080579607) (lf 94564442800156) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 6051198663690790535176) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315726437) (lf 1062939679261065252) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 105563922038928) (lf 774711499985092648) (lf 105563922038928) (lf 105563922038928)) (node (lf 565315) (lf 1044923083876270092) (lf 565315) (lf 565315)) (node (lf 13429720636300764741676) (lf 8707709972986590625834) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 13086851100))) (node (node (node (lf 40134926016521) (lf 113262784675918) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 9371873836529263165504) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 6272631656766815633428) (lf 44535523123217) (lf 44535523123217)) (lf 8523833455)) (node (node (lf 7600770206283894702214) (lf 1116976278524887064) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3422855189) (lf 1004396186398179364) (lf 3422855189) (lf 3422855189)) (node (lf 761931) (lf 103364830920752) (lf 761931) (lf 761931)) (lf 3326257)) (node (node (lf 10330573028832560988180) (lf 1116998268757737500) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 7674593206973476683784) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 1098968476816965668) (lf 16443547813) (lf 16443547813)) (lf 3211631)) (node (node (lf 8412490009117514285188) (lf 9371810772940340330536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 765688905688498188) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 855787287454646320) (lf 17114718439) (lf 17114718439)) (lf 107212987531294)))) (node (node (node (node (lf 1204357) (lf 878307491996762156) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 9150449846254446313516) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035269) (lf 855760899175546892) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108019665060905138) (lf 855787287454646328) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7379454317793297612932) (lf 954842291477118992) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 1117005965339394126) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 882786895388868628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567)) (node (node (lf 114909770817679) (lf 864774696439644184) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104730989123407855638) (lf 950367284923760682) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 936852087324147772) (lf 6241820701) (lf 6241820701)) (lf 3408201)) (node (node (lf 1302683) (lf 7084324430306089467934) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 7674728314962298044424) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757233557544) (lf 846767993437749286) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 878296495001272336))) (node (node (node (lf 2483134469) (lf 1116999922186387510) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7822284278442500816950) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 846764700405825550) (lf 15772246155) (lf 15772246155)) (node (lf 16577880247) (lf 8707800054874742849596) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 9371720687753653223440) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040386703) (lf 950349690724188172) (lf 16040386703) (lf 16040386703)) (node (lf 2023641) (lf 8707709960891962720276) (lf 2023641) (lf 2023641)) (lf 3522841)) (node (node (lf 1946361877) (lf 900806791724777500) (lf 1946361877) (lf 1946361877)) (node (lf 35737953558569) (lf 1098994319501459506) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 6936741473815424745508) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 8191075032088930599054) (lf 9371846796239801221150) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 8707529812508821061644) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449960491) (lf 1044928579018031146) (lf 7449960491) (lf 7449960491)) (lf 878307490654584856))) (node (node (node (lf 1006706695) (lf 927851487487967304) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 7822320312737077985344) (lf 15772000427) (lf 15772000427)) (node (lf 114912858300559) (lf 747685509006147604) (lf 114912858300559) (lf 114912858300559)) (lf 1121531563521933528)) (node (node (lf 1171471) (lf 79171280273424) (lf 1171471) (lf 1171471)) (node (lf 11215908654132547092496) (lf 1004400583371014164) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5973385241) (lf 91270202982438) (lf 5973385241) (lf 5973385241)) (lf 3309861)) (node (node (lf 10671562903) (lf 900819985864507420) (lf 10671562903) (lf 10671562903)) (node (lf 12819341491) (lf 765699906710355976) (lf 12819341491) (lf 12819341491)) (node (lf 7315693637) (lf 7010564478907416199204) (lf 7315693637) (lf 7315693637)) (lf 3178857)) (node (node (lf 417827) (lf 9150359772062875484200) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 6272631652368769122316) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 846774590507466800) (lf 1941733) (lf 1941733)) (lf 10939531292))) (node (node (node (lf 79791760605869319544422404) (lf 116561319559252) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 1116998268757999680) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 6936714443421567451156) (lf 53331750395921) (lf 53331750395921)) (lf 140204243271902)) (node (node (lf 44531361898509) (lf 9371657641756916432920) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094107669) (lf 116009483042852) (lf 4094107669) (lf 4094107669)) (node (lf 679963) (lf 127554087092272) (lf 679963) (lf 679963)) (lf 3359031)) (node (node (lf 84122774184073) (lf 1144024264971190300) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 7674611221371986198536) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 8707709969688055742500) (lf 7047274535) (lf 7047274535)) (lf 3252619)) (node (node (lf 10846928731713944436742) (lf 1144006672785178664) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893181639) (lf 7010528436916257636364) (lf 13893181639) (lf 13893181639)) (node (lf 2089199) (lf 1062952873400696880) (lf 2089199) (lf 2089199)) (lf 89620801650718)))) (node (node (node (node (lf 1204359) (lf 954857689941966892) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1116987273641558060) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 7010609501709550452748) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662549) (lf 1071960072789655608) (lf 16443662549) (lf 16443662549))) (node (node (lf 1006739467) (lf 7084261372214724771856) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 1144030862041153620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117540287063797563540) (lf 801722101290909716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3326217)) (node (node (lf 114909770817673) (lf 9150449835259330035736) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968418983) (lf 1062972119015325738) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1099008062188847212) (lf 778319) (lf 778319)) (lf 3391821)) (node (node (lf 10478164980977407000588) (lf 7084369466302363254814) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325175) (lf 9002947931467330224136) (lf 17114325175) (lf 17114325175)) (node (lf 136904835915945) (lf 7231970444888118886438) (lf 136904835915945) (lf 136904835915945)) (lf 900827137522073616))) (node (node (node (lf 4630814725) (lf 105564055633984) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 900819987475267638) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 6936723447322287325198) (lf 59928820162573) (lf 59928820162573)) (lf 9372063017957968363702)) (node (node (lf 81000834017446539126980612) (lf 864770298393133072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130853293572238) (lf 1004396184787566604) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728663) (lf 747687708834709540) (lf 1728663) (lf 1728663)) (lf 3473693)) (node (node (lf 117108257235091) (lf 1144001175226662940) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 127558314950712) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 8707628904894762926116) (lf 1925351) (lf 1925351)) (lf 3359067)) (node (node (lf 8191210140077751713934) (lf 954849988864278558) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575929) (lf 765699906978791436) (lf 4362575929) (lf 4362575929)) (node (lf 16040943819) (lf 8707664936990316838954) (lf 16040943819) (lf 16040943819)) (lf 107212585041944))) (node (node (node (lf 11208302727) (lf 1144024269602144328) (lf 11208302727) (lf 11208302727)) (node (lf 1925291) (lf 927847081589702720) (lf 1925291) (lf 1925291)) (node (lf 8781650092566125297806) (lf 87970862792724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443613373)) (node (node (lf 87420906365063) (lf 954842292282884112) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177395601554) (lf 122606553661476) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901705) (lf 93469226237994) (lf 8120901705) (lf 8120901705)) (lf 3227943)) (node (node (lf 10671546503) (lf 100062001020956) (lf 10671546503) (lf 10671546503)) (node (lf 12684976283) (lf 936836692550746120) (lf 12684976283) (lf 12684976283)) (node (lf 15906709733) (lf 8707664933691781955620) (lf 15906709733) (lf 15906709733)) (lf 3342697)) (node (node (lf 1466531) (lf 819747497601056808) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 6936714439023520940044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324303) (lf 1098976173398310960) (lf 69826438324303) (lf 69826438324303)) (lf 139648916504604))) (node (node (node (lf 92918464454791) (lf 136352529055840) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350157) (lf 954873078608461896) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448465) (lf 8707601874500905631764) (lf 14027448465) (lf 14027448465)) (lf 8523817057)) (node (node (lf 26939175837705) (lf 756688305382555672) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204053) (lf 1004407181514620964) (lf 7852204053) (lf 7852204053)) (node (lf 1827037) (lf 846774597218435122) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 720660063086346376) (lf 139646433067036) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559213) (lf 6936777487219280986120) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 8707718976887310499876) (lf 16577798375) (lf 16577798375)) (lf 3449251)) (node (node (lf 11342766215) (lf 1116985074618466344) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 76969572433932) (lf 1646665) (lf 1646665)) (node (lf 16040960233) (lf 1099008059235991600) (lf 16040960233) (lf 16040960233)) (lf 1144021518340046878)))) (node (node (node (node (lf 1335443) (lf 1116999921515298860) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 954857685445673004) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 8707709956493916209164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117027414004498644) (lf 1099008059235991608) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403029131) (lf 756683907336044560) (lf 10403029131) (lf 10403029131)) (node (lf 12819194023) (lf 950352988990685192) (lf 12819194023) (lf 12819194023)) (node (lf 729111) (lf 9002812830075578630164) (lf 729111) (lf 729111)) (lf 3293453)) (node (node (lf 936836693155233932) (lf 9371873814539030609944) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107989974220161190) (lf 14965735472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2089183) (lf 6936723459416915230756) (lf 2089183) (lf 2089183)) (lf 3359055)) (node (node (lf 10478164998020038557708) (lf 7379562407478526738462) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819292319) (lf 6051198665889813790732) (lf 12819292319) (lf 12819292319)) (node (lf 136904835899561) (lf 8781496947082539794470) (lf 136904835899561) (lf 136904835899561)) (lf 89619862126608))) (node (node (node (lf 13221568645) (lf 954870336271843392) (lf 13221568645) (lf 13221568645)) (node (lf 127554691563656) (lf 9371873831031705026614) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114897932) (lf 846754799298215950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528306077753)) (node (node (lf 95117487743115) (lf 9150449830861283524624) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055115281) (lf 122604942196748) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023623) (lf 90170691354660) (lf 2023623) (lf 2023623)) (lf 3408159)) (node (node (lf 116558434312338) (lf 92364077334556) (lf 116558434312338) (lf 116558434312338)) (node (lf 8120705081) (lf 6936606350433440595976) (lf 8120705081) (lf 8120705081)) (node (lf 1925283) (lf 846766893926055972) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 106113677861009) (lf 9372062969021915398174) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953567420) (lf 846764700271607820) (lf 12953567420) (lf 12953567420)) (node (lf 1941613) (lf 1098971775351849002) (lf 1941613) (lf 1941613)) (lf 107213926793244))) (node (node (node (lf 13356032135) (lf 136352529055820) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 1144019866924712000) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523156041) (lf 936836693356052500) (lf 44535523156041) (lf 44535523156041)) (lf 16376496316)) (node (node (lf 13892722831) (lf 1143993478645809168) (lf 13892722831) (lf 13892722831)) (node (lf 7852204083) (lf 14966587448) (lf 7852204083) (lf 7852204083)) (node (lf 14564368537) (lf 1062942981286101034) (lf 14564368537) (lf 14564368537)) (lf 3244331)) (node (node (lf 31337759301641) (lf 105558217064476) (lf 31337759301641) (lf 31337759301641)) (node (lf 104466222563482) (lf 6936714436824497684488) (lf 104466222563482) (lf 104466222563482)) (node (lf 16443613413) (lf 855774093315080228) (lf 16443613413) (lf 16443613413)) (lf 3260781)) (node (node (lf 95119098552453) (lf 7600923341861002149928) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 8707601870102859120652) (lf 117111478853765) (lf 117111478853765)) (node (lf 1648386740300070990) (lf 127550328602672) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 878301993499017246))) (node (node (node (lf 110511187370117) (lf 1144050657881211000) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723173) (lf 116554675683404) (lf 59927477723173) (lf 59927477723173)) (node (lf 1745107) (lf 6567806583544469602324) (lf 1745107) (lf 1745107)) (lf 211114286383168)) (node (node (lf 10035389073414974177288) (lf 7822194189957278826520) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852040213) (lf 1062972118612672548) (lf 7852040213) (lf 7852040213)) (node (lf 1728715) (lf 103364830920760) (lf 1728715) (lf 1728715)) (lf 3522881)) (node (node (lf 972865490711134344) (lf 1144030862041055260) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823350956063) (lf 936823494652919816) (lf 69823350956063) (lf 69823350956063)) (node (lf 15503777959) (lf 6936741474914936373286) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 15503646887) (lf 819749696624312364) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 936825693676109836) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843176) (lf 1062947375842525234) (lf 15973843176) (lf 15973843176)) (lf 92369916264488))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819749701120606252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 7600923344060025405484) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 8707664920497642422284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852679219) (lf 9002947954557074407474) (lf 7852679219) (lf 7852679219))) (node (node (lf 6198790635083801870468) (lf 756683904920027152) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 1144050653250650188) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 801722100888240148) (lf 64327135043605) (lf 64327135043605)) (lf 3318163)) (node (node (lf 114908697059469) (lf 9150404799263056248856) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 116009885696042) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 134151156957240) (lf 6510321741) (lf 6510321741)) (lf 3293509)) (node (node (lf 1946378251) (lf 7084306415907579953182) (lf 1946378251) (lf 1946378251)) (node (lf 12953575607) (lf 8707709954294892953608) (lf 12953575607) (lf 12953575607)) (node (lf 13282128667113555558440) (lf 1071947978161651750) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107212047613968))) (node (node (node (lf 1409359877) (lf 927848737836482614) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 7379562420672666271798) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 9003074034455920082956) (lf 5302231115) (lf 5302231115)) (node (lf 16712130791) (lf 8560172059089269456956) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 7084324422609508073488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 950340894631034892) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 1062930883168108564) (lf 1777875) (lf 1777875)) (lf 3375385)) (node (node (lf 12013707411) (lf 9372062965723380514840) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 129757338239024) (lf 3825655849) (lf 3825655849)) (node (lf 876645) (lf 765702099828031524) (lf 876645) (lf 876645)) (lf 3424597)) (node (node (lf 10551960982613777367054) (lf 9371810767442782191646) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260921) (lf 6936642381429482881036) (lf 35738356260921) (lf 35738356260921)) (node (lf 9150634525732254580904) (lf 846770192460939306) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 107212584484888))) (node (node (node (lf 13221666949) (lf 1144019869408149568) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 9372062982216054931510) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 8707709957593427836942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1121531563521933528)) (node (node (lf 94567664820362) (lf 9150485859658302554128) (lf 94567664820362) (lf 94567664820362)) (node (lf 1369121227708629008) (lf 1004392886789505044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6510288981) (lf 1098968479770247204) (lf 6510288981) (lf 6510288981)) (lf 3178789)) (node (node (lf 3691192343) (lf 1116987273641295900) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 666607514862911496) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852597349) (lf 1098968476816900132) (lf 7852597349) (lf 7852597349)) (lf 3539297)) (node (node (lf 303139) (lf 7600833269868454576168) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1062937482385784844) (lf 581699) (lf 581699)) (node (lf 1639370194458083372) (lf 8707718980185845383210) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 113262784528412))) (node (node (node (lf 40134926082057) (lf 1117005970372755534) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 954868680561950784) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 738671705970737172) (lf 53331750412305) (lf 53331750412305)) (lf 8523833407)) (node (node (lf 1187857) (lf 1143997876691763224) (lf 1187857) (lf 1187857)) (node (lf 7852154917) (lf 116009482977316) (lf 7852154917) (lf 7852154917)) (node (lf 1007709) (lf 104464342564912) (lf 1007709) (lf 1007709)) (lf 3391797)) (node (node (lf 10330573028832560988168) (lf 1144019866924613660) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 8560036922513145774088) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 7231970443788607258660) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 1026913085091496068) (lf 900812290893873192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 6567806579146423091212) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 882808885621522480) (lf 16040911055) (lf 16040911055)) (lf 927848736225869854)))) (node (node (node (node (lf 1335429) (lf 900814494413422636) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 9371810775139363586092) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 1062926485121597452) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 882808885621522488) (lf 2007157) (lf 2007157))) (node (node (lf 7379454317793767399558) (lf 79171279880208) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 1144027563506270286) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 1044916484390125588) (lf 134705007206549) (lf 134705007206549)) (lf 3178761)) (node (node (lf 88520417976457) (lf 7600923333064909127704) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104703966975552176150) (lf 1004417077522071594) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241755165) (lf 1044938478381236284) (lf 6241755165) (lf 6241755165)) (lf 3424585)) (node (node (lf 1269907) (lf 774706003769131038) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 8560226073697495678984) (lf 140200686117023) (lf 140200686117023)) (node (lf 16712016103) (lf 936839987327336486) (lf 16712016103) (lf 16712016103)) (lf 878301992559493136))) (node (node (node (lf 4630618117) (lf 1144014371850010678) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 864791190456238134) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053955576127045770) (lf 936836692953399310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114783975) (lf 8707908141265799938108) (lf 17114783975) (lf 17114783975))) (node (node (lf 42334217707533) (lf 7084369458605781860368) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 738667311078342668) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 9002857866071852417044) (lf 1777815) (lf 1777815)) (lf 3375389)) (node (node (lf 46731190542357) (lf 86866519113756) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 116011227922488) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 7010528450110397169700) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 8191210140627843104918) (lf 86867861667870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592313) (lf 8781316788803793485836) (lf 4362592313) (lf 4362592313)) (node (lf 16040960235) (lf 1062942977795948586) (lf 16040960235) (lf 16040960235)) (lf 900827138058944536))) (node (node (node (lf 2617319431) (lf 954873085252239432) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 900825485033406528) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 765699907515662356) (lf 131405666967695) (lf 131405666967695)) (lf 136905708339416)) (node (node (lf 43432789811215) (lf 1116971880478769168) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 122605479067668) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 846768000148668454) (lf 6510288969) (lf 6510288969)) (lf 3326245)) (node (node (lf 10268893319) (lf 100060658843676) (lf 10268893319) (lf 10268893319)) (node (lf 12819341483) (lf 87970057420808) (lf 12819341483) (lf 12819341483)) (node (lf 7315693605) (lf 7231925407792333471780) (lf 7315693605) (lf 7315693605)) (lf 3211625)) (node (node (lf 1351843) (lf 9371720700947792756776) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 738667307924226060) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 855781789896425520) (lf 1941677) (lf 1941677)) (lf 13087014940))) (node (node (node (lf 79791760605869320014209030) (lf 1117009268907638868) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538393350181) (lf 9372062987713613070400) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 7010501419716539875348) (lf 53331750363153) (lf 53331750363153)) (lf 140204243140798)) (node (node (lf 26939175854089) (lf 6346436649659320827928) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852236857) (lf 122606552809508) (lf 7852236857) (lf 7852236857)) (node (lf 614427) (lf 129753110380592) (lf 614427) (lf 614427)) (lf 3424567)) (node (node (lf 88520954929289) (lf 116553870311452) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559213) (lf 846751500763267080) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 8781496945983028166692) (lf 7449927719) (lf 7449927719)) (lf 3375481)) (node (node (lf 10847144912192706764834) (lf 927833888658145320) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503794375) (lf 8707628891700623392780) (lf 15503794375) (lf 15503794375)) (node (lf 1958095) (lf 1071960072789655600) (lf 1958095) (lf 1958095)) (lf 107212987695134)))) (node (node (node (node (lf 1597575) (lf 954870334929666092) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1144008871808434220) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 7231970430594467725324) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712114405) (lf 1098981670956531768) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885787659) (lf 9371657637358869921808) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 9372062998708729348180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 6936777493816350752788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178765)) (node (node (lf 720655664502898824) (lf 9371810764144247308312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105015642742935) (lf 1098994318964588586) (lf 105015642742935) (lf 105015642742935)) (node (lf 1040479) (lf 747687701318516772) (lf 1040479) (lf 1040479)) (lf 3440973)) (node (node (lf 10478164998020038606868) (lf 819742000042917918) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564831) (lf 720654015100207116) (lf 1564831) (lf 1564831)) (node (lf 16712016101) (lf 7674692302657953431590) (lf 16712016101) (lf 16712016101)) (lf 107212048007184))) (node (node (node (lf 9463472261) (lf 107215269232704) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580068) (lf 9371846809433940754486) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551661581) (lf 6936741461720796839950) (lf 59928551661581) (lf 59928551661581)) (lf 2039929)) (node (node (lf 81000834017453136398098442) (lf 7600923328666862616592) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130854635782286) (lf 116007872364556) (lf 130854635782286) (lf 130854635782286)) (node (lf 1827015) (lf 765702107344224292) (lf 1827015) (lf 1827015)) (lf 3490077)) (node (node (lf 117108257235077) (lf 774711497837576220) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136281) (lf 129756532932664) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 9002776810074652622884) (lf 1990887) (lf 1990887)) (lf 3391835)) (node (node (lf 88521357598865) (lf 9371900839435329765406) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362575921) (lf 87970325856268) (lf 4362575921) (lf 4362575921)) (node (lf 16040943787) (lf 9002812842170206535722) (lf 16040943787) (lf 16040943787)) (lf 1116999920173121560))) (node (node (node (lf 13355786375) (lf 113262784528460) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 954868679756578880) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125265038) (lf 846764700808478740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443482301)) (node (node (lf 9731956871) (lf 9150539902853831098384) (lf 9731956871) (lf 9731956871)) (node (lf 4094107699) (lf 116009886548010) (lf 4094107699) (lf 4094107699)) (node (lf 8120901657) (lf 846770199171924010) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 12282224791) (lf 1116992771199516700) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 6125057697579801018376) (lf 12819259563) (lf 12819259563)) (node (lf 16443580645) (lf 8781451909986754379812) (lf 16443580645) (lf 16443580645)) (lf 3178861)) (node (node (lf 1351717) (lf 9150404808059149271080) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7010501415318493364236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1648386740300103782) (lf 103358120001584) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 139651063988252))) (node (node (node (lf 110511187370119) (lf 139648916504672) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477755949) (lf 1117002666804510792) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027399313) (lf 9002749779680795328532) (lf 14027399313) (lf 14027399313)) (lf 8523817025)) (node (node (lf 44531361882121) (lf 9150341748868272947224) (lf 44531361882121) (lf 44531361882121)) (node (lf 4093943829) (lf 1004417077119418404) (lf 4093943829) (lf 4093943829)) (node (lf 1810635) (lf 936846589766008882) (lf 1810635) (lf 1810635)) (lf 3440961)) (node (node (lf 7969714099905612644488) (lf 1117005965339246620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 7674647250169005228040) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 9002947946860493013028) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 15503532199) (lf 1144006672785342504) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 846753699786522636) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960209) (lf 846774590507515954) (lf 16040960209) (lf 16040960209)) (lf 774711505823563816)))) (node (node (node (node (lf 1597587) (lf 1144008874291871788) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 9371900847131911159852) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 8781496932788888633356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121147447) (lf 7231979464182001549372) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 7600815242275805528080) (lf 11476770955) (lf 11476770955)) (node (lf 11476983951) (lf 122604673695752) (lf 11476983951) (lf 11476983951)) (node (lf 680007) (lf 846758097833099284) (lf 680007) (lf 680007)) (lf 3326221)) (node (node (lf 936836693155233928) (lf 954846690329395224) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220161174) (lf 116011093688368) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826975) (lf 7010510435711887654948) (lf 1826975) (lf 1826975)) (lf 3457359)) (node (node (lf 1302559) (lf 864777994974527518) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 6272559594774731063308) (lf 17114325175) (lf 17114325175)) (node (lf 16712016073) (lf 9002866883166711824422) (lf 16712016073) (lf 16712016073)) (lf 107212048171024))) (node (node (node (lf 10000375941) (lf 105564055797824) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 954863183003811894) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7010609502809062080526) (lf 1695823) (lf 1695823)) (lf 8121032761)) (node (node (lf 95117487743109) (lf 9371810759746200797200) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 950362884863918092) (lf 35737416605713) (lf 35737416605713)) (node (lf 1630359) (lf 846766900637040676) (lf 1630359) (lf 1630359)) (lf 3440927)) (node (node (lf 116558232961156) (lf 92365419511836) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825541145) (lf 7674476113383164837896) (lf 3825541145) (lf 3825541145)) (node (lf 1990851) (lf 855774093315014692) (lf 1990851) (lf 1990851)) (lf 3440993)) (node (node (lf 88521290481808) (lf 6715389554328785485864) (lf 88521290481808) (lf 88521290481808)) (node (lf 106115624304800) (lf 855771899526365196) (lf 106115624304800) (lf 106115624304800)) (node (lf 1639370194860933164) (lf 7231970447087142141994) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 105564055535644))) (node (node (node (lf 1122313) (lf 139648916504652) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 7822347334334842257472) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 1044923084413141012) (lf 53331750412365) (lf 53331750412365)) (lf 16376365244)) (node (node (lf 10671480971) (lf 9372062961325334003728) (lf 10671480971) (lf 10671480971)) (node (lf 4094058533) (lf 122608298491966) (lf 4094058533) (lf 4094058533)) (node (lf 16711885001) (lf 1098971778305130538) (lf 16711885001) (lf 16711885001)) (lf 3178801)) (node (node (lf 31337759285257) (lf 927847081589604380) (lf 31337759285257) (lf 31337759285257)) (node (lf 104466222497946) (lf 8560027915313891016712) (lf 104466222497946) (lf 104466222497946)) (node (lf 15906676933) (lf 936838887815708708) (lf 15906676933) (lf 15906676933)) (lf 3309933)) (node (node (lf 125905692598437) (lf 7822284270745919422504) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404162) (lf 8781388846397831544844) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114718443) (lf 129749620293680) (lf 17114718443) (lf 17114718443)) (lf 864780749256523806))) (node (node (node (lf 92919001391241) (lf 6198790635077291409424) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 1117009263874179148) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 765693304271880212) (lf 1728707) (lf 1728707)) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 774702705234247704) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716799950966112276) (lf 1098994318561935396) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1663131) (lf 104464342564920) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 972865490711117960) (lf 136347495694364) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216672799) (lf 7010609499510527197192) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266164902) (lf 91263223595046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)) (node (node (lf 127005875298439) (lf 9150404810258172526636) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 1044912086343614476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15973843152) (lf 1098976173398360114) (lf 15973843152) (lf 15973843152)) (lf 107213658783784))))))
set_option maxRecDepth 524288 in
private def p25101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e463bf873a8d6f138c5c8418b8e8a1adc0cb40d1831603440d64e93899a11ec7494ead8e863aae3a286fa938f271c49b4ea98c52399626f859f0c9d1df63bf877c938f18644e4850d08f6145c30789cb098e271c09989c5091a1c943bd873d0a46116c23489c30b3e180a4e3c1330c2e184c286847b0a2e183c3fb87f9098e1234392877b0e7a148c22d85c9171e27142c7845f138e39943004ea784aa150a752c39302ae3912751c59f0c012d2e1ca8b4a9d4302b40318b3a9d3f1c94386c77b0e193a76099848c9d3704cc0cb47278eea1c9a74cc9cf0cf2272a749c48d02ca39de392877b0d5139d6312851d070a19ba730c7250ef61af271bc48d0e4e1dd43598196972b15cc3364b938c4a14742c785430bbe19b25c8c15102f12e3e30986170a852e363bd86b097171aec3bf86f296fb060c2e88b77832e2dc635d877f0d5d2db60a68e4496cb136c32546d189a6148a0edc03503b51a3e03586d10eee1a3a2bec57d0af6130a5a5c6310cdd01760e8857d00b91b2e01f80c88d071b2c3b6875b0b7d0a4614886828587137c32542438586032e12186c8818f031c00580ca9547138c0bd476181320912341c03f0d051d4671c80c88e0f1ce4383470583be1b1a36ec127007e04e236dc5750a851b661e2848707ad02ce04a80eb016512460238491027d017602e82008c93192425686508cff19fc36c46ad8dc61a763b68750832306440c780208d331de434c467f8cfe1b7c162468d8ab63a32345c6dd0daa39c2343c0eb05851a0e06486591c711a0674a82ca8ad3073c71b43e58d1a1ab21ecc3c907c90d6e02e84c2860716fc162824f84861d62123c1cf00820a2c0f042438ef21b82120c56503ff073c0f140b9817209020f4c68b0ec1077e3bb86d08173072c0e68b6d16ee02e45be81e903be0a0c5c182ed05de2d2c5ca860b049e09441ab835b03fd07a65be81cd16ee072c5b681cf1cea2d2c02281e90aca2e541a882ef170502e60e58b6d039e090c05c8561050e078a121c1cd16ee072c5b681cf04b20c0c0f040b981720f641238b9484832dc40e78243048209640f181e10ac201045c88279167d090612181cf048215840f181e7051a01145c185691695090612180b9172a0f641238b6d1722152c72487570cfe1b6412045c5839e01242b381e6891f10dc2e243d981722e540e781e1008a2e4c5a542478506123a05ccb91039e15940f181e7004601040248045167e2e345a580b90b56091a05ccb910a9a10dc1e285c10eb61d7c34186870e0a1a741ec81330172025c123ce9316d9090e5b8820304862ddc5be82d705b60b74551824717062d2c5ca8b6d04b20774145828d04822cfc5c886d90db616ac33f86810dbe1d5c3698b8b058a170419285250a8a07bc5c7822f16c91b5634186d4848f073c16d82dd1696091c5ca4b8b886e39845c64aa3839e0b5c16d82dd17062d2c5ca8283048f01142b281e884872dc40e782471696011455181e90ac215945c88b951716090c13082771cee2db2121c203058a1b7c33f86d904862db41a8848f891e2e0a121c5ab04852e2e1238b4b039e011455181e90aca2e545b8848f17060d345c583ad16f92a8e5518b7c954b16c42804aa395462db412086d90cfe1b7c12c820316e23a645c1834d15493a6612c820316e20ecc162424184b209045b84aa597160eb41624aa3848e2d2c1418b8303be0d5c1ad824f04a22a943058aa29d2f0b1474ac6d10eee1b7a552cb8303fe2a8e5ca848f85de2df20ffc1cf1c6a049c0228aa3154a05641e68501091e04fa0acc543004207fc2a180210c6605641914247848e39d45b64e9385062e0c2b4c2ed16f90c0e0208b3f16e209d473b42478ad20c0c1238697172a2e4e17a8b7c8d2f073c2b2860b03d2003416a45698ad2091e1238b7c848309041218b3f0b560a3c5c8424784b20bb45c1828b051a2cfc5c880970b56091c36c867f0dbe080c5b883b9058915a65be82f50ad22e52120c09704be09022b4c20316e2073c2b2860b03d2003400880230082012416a8b3f171a025c12f82410db21b6c33f86810da615a40f98b648ad30f140f785250ad215bc34b8543172610dc2d78b909d231b4c747c7790db53a360e781e89d170f24024856707c53a260e7855b03c53a1e3bb86d89d0b12bc1914e838e721a72740c511092d39fe34d8e7d8eda1c1273dc1cf0092159c0f24e798eda1b2a73ace7516f939de1a88b829ceb0bb416d8b8306a22dda34bc6970e0202e409983d89ce710dc52d4e71839601440f84e6f8efe1aea736c55f0cb539ae305861c9cd30d1c198834911e1399e027856d03e139962f385428e231dac3884b5f842208145af4e638a363932211c18b0041107621184ab083939861e484910ac60f922dac5b50a01397e270817a9cbb13840be4e5b8e7a16363bd87248b171634292858a9cb3143424581951caf1c9c3ba86b29cab14240ca85231ca71ac43bd873c9ca3109c21c4e4f84920dcc1af4e4d87da115a725c6bb0efe1a9a0bfc4e302f905d60bf84af02e939262d585be9c8f054c0c481b48ba314640c18e3e8b97172c2e885429c8b06340d74e43897a12b4720c085083d38fe1bc8e3c920f241c19d83291461241e48a8325120d38f60a481a29c77141c23684389c73027405085009c6f01140f44e35824e0b52719c1c703b5) (q (ReplayFast.packedGroup 6 0xfcc2614e9d8a6a0e8c74e85090a260ce433c83971d6e240450084d3025a051c0b28efd0d5619243ba859f0e7e28443688469142d3a0623e8e809d3b05341d1818d0a3e19e41cb8eb716da06d460881b7019a22b40718a1b142e37ce23385090a26109c6e786a10d461dfc3b5871d0e82111424d85229ba711ec26581330c2214342464dcf815a118407f4d8b82aa14d428f8d8b1442373c33b8e991445373e1cd8da18cee288a6c5c51f1b1619ec33c8e991449362e1cd867b1a4b19e451245358a6a347e1cd8ec88a6b282c50785350726055c77c8ea507263b940db88a70cea2834271862901c6281c2338d870c9514d65078a0b0a120d941d189fb064e0e5c29a88fb09a604b40a38ee90d5219d43bd8a0d0d621c940cb84ed1df23a74328c4af0982192a29ac51f16da06dc453818d029a06d40718a0708ce27ec06f80e10cea28346c384e31016203429a86511a3e362469282d51c6a003424180c11b3e14446c58a05141219a40568133175d367e28089bf085d362e2888a05141202b40998ba89b13189c2c786469b0f14242898619141211ec2638e9d1cb6148a68fc36304aa0a7c7768eff03c6347c3348dd30616361a68fcdf31a7e0b9c6e746518a3e06340da80e101be038c453880b101a17a415385e3171e0d8c69282d51c6a150c00685cd0182196c2888a05141202b40998ba08a6b138c28f818d029a06d407080e313f6202c40683a31a3e0d4432882b3040214d431385771dda191a328c4e3101620342f485e3171e34942a185970ca1349624086231df5347e193836304aa0a7c1538eed1dfe078c7808d1f0cd2362c69282e71b41347e6c48d9f05ce347a780c2051aba19a41858d569dff165c2e685fc9df7130c323859f07e53bb632a8b8f0b1e17f274ec60f0c323a7450445378cea283a0aac1550a6e263c4c683991d6e19be33d899087b70f6c24945378736147429b866f1df13ba609681648a6f0e6c28e818d06be05340da82a70ce105567748537144a264c77d815519cf0e4c1d5c1571df1055650783a314463bec4808345031a142450081471dfa0e5c1af82551df212bc26081551dda0eac0d4881f0cba191c2c785f504020ae21d5cce707563392776c155098212bc40f882107460b0445680d91dda191c15c858f04013bf63078619143e3a4e0968e929df70e8c5078c110a3e285c1cb8b6d036e22b406380ad17ee0eac5fc4c118a3e0b0445681b7072e2db229bcee9182214dc33c898e9de71974779864a9d0318647404537872e14dc77d867914413bee0c68ef106bd14de0c6839706be0d741d1867913fa28841bd8efb04aa3be429b81c511520b04673453782a6055406c881b03aa14da77dc9fd06f60e8c196851f16da06dc45482c11bb13be60c68ef78a3e39140da80d903893bd62668ed49ddf366c21a8be298233ba41d1898d141a304477b8eef067e23ea777c18d06be147c0a681b51dea18a47774ef59dea0e8a77bc3a307263bd619389fa9de717342e48ecc982306341cb835f18223bc63148ee502ae3bbe14f8322982306341af835d0746282c28f85090a2e27ec60888fb028e134c12a8eef038a229c0d8806101c6059c50386ab08ce1dd439f86d09ddf147c06c8e47036a0554405880d0a6f3bb415c82010a6e0b52776c4c1095e17a45c7865d0bea191a608c18d06be147c0a68b6d036a06dc4538a05018e02b46068669054e3042774cee9141e19ec5114ee98cee3ba2775c4711cc53ba633a8a0a9dcf04bc0cb4ee58a3e055c0c681b49dc704d40104ee18c2a150a18ec1330a1a184471b431b8636130418e4edf828a3a4a752c51f1d493b760408e5c9db301e40398020939f11ec1e88488939b00dc06246ed8efe1bb22f8c5f113951cbe3bf872f0949272e315862f0a8519be260866e9383137424b46fd8dfe1bf238fc76b0e3d0e8e4e083a3139a272c33a89cf1daf14741c28e989dab04bc0b2438f871e3b2628f8e998bda19c24e0c9cb0746273433d89c09393147c1cd8e4493870e441ae835f05a63a9a477c47508ad2266314864a87470e8c4e547f78b2e26fc2a143a38fee192444c88ef1d32167c4e183a306e2197a4e2c4a102c526fe2e4865a8747134c28883a31391261628f8ed4926f06240104899926e3b5c4c281830fee138c3258629137e27144e7837f0c923a6428b8e3d0d761dfc39d8ed9037a272c44c85091d923b6e267846f0a453b664e289cf0a2e24dc76b898503061fdc271864b0c5226fc1bf8e3d0d761dfc35784c11d3205e409589cb0a12065c1b283c29daf1fdc271864b1d3206e425c84c11dab0e0c72246c58dfe1b1274cc9c1138a3a62769c7750ddd3b4639f8ecf8eea1aaa766c6270c46150a765c5eb08a13b262cf89c297232e4435d4ec7807e04e400c80c88c1b12043064ec581b6114a761c47d092d0ece67f83b319cd3b0623e84928e871d143a149c58fee189432584c509c6136c26f89c49d7f059475ec1971d772e343544eb3830605145bb81a29727392c0b249c5939627244e188ef0747144c282847b126e2714097846907a2122c72d86d0812314741d1866e811f023c0048090938f165c5c947f98c4a147475947f7938e273c312851d0fee1fe4759c6130c2e3aca75cc12f1c6f11ec71b4eb78c4a3ad628e866e9d6719b4758c5df0bca150a757c4e302f1) (ReplayFast.packedGroup 6 0x1c3a50ccaed0c91284e2a18b8f0c46191a47cc5cd11f11b0e3618eab07751ae637f86b891f317242a145218bde148240bc8171a4a288240bc67b1b4119be28e866e8e8b14342648e368e3b18a432746bb9d32229a211c14d0a3e036408f81ad00e601e40c484228d63147c1f684731d89148628f80e31c99122e23d848a89d702b40cc44c5971a1bd21a5c3e90809078e0b486a082ab05540c183a303c613ac358852111fe0d140a287450d761dfc35386af0e3a13142668a1d08fa1864509850f06951d160c185190ba2068c4fe837d0ede288a38eced502ca2874377c12b0d57136c7404521874605540f184eb0d6219e435584c5098e134c3a289010ede1482355c67906d20ce428481830d561dbc4808145025a3afa355c67906d2142435584db0dde04b409988fc8ddf14645be8a0111f21c7475946b182aa13ac0f186ef09c6060c28c83691432378430c8817143a1274286819716fa1ac44fe877b0ede1af4511837d034537862718a1906d2378444c89fc9bc32df42878a12902f183c30c8a1d100f143471b46ef83c6201c263815509d6133c377481589c6192a377c4e30cf21d1429086290ede284450f86190b3e1932290c6790a421bba3a2c67906d214245be812b0e8914862848520900f078c271815509d6201c314876f0a12060c1b486790c96183c30c8a1f101304cc71b480789c61aaa3c0c6250c951aae28483690d5619e43778b7d025604cc3a2ce810756287a377c8071012280428e86251d6e19b432385350bea0d3432e46ab8a1219e4290c61906d214845be8133143e205c40a87f88a43201c40487f9140113ae0aa81e3074613ac3958a0e89d7282c28481830a32067c37784eb06fe27ec29081c111f60514269812d1dd21a9c35486ab0efe1dec3ba86bb0d621cfc0d081950da2033405480ed08b6047445346ef867e0c9c47d852113f513ae50581830a3213ac4fd852111f6051426981a31c963ba2290c62909c6192c3278e5d1b0d13ae50581830a32052471e86bb0efe1a9c27588fb09a63ba2275c1831416142428c8e3d0d761dfc357862102921afc3ba86ef061a378436187450f021cc439d880b101a138c290852309d63a742f485e3171e386a6f0c2e905c6065a275c5191416148c22d84e3033e3a742e985ef1bc219ac50381c309d6118c2528a0307ce167c04084208a43142426385211412361c23e834a9d3b116c3008e5d8b3e39726f0c45b0bde0abc503846308ce280c4538081023d078e0f18de1144219dc1d58a228d0b001c39c86849bc3378474e83ab14493a7633c81e29bc319ec0f14b6d828a05924e0c47d0a2227025a5c0a902350eae1cc83aa95db17d432e4497915a02b450b434b8a22197c24b83650256065a0f1c155033e282c1a581c103c6070a454c51906fe38f23b7c51d1695078e50685370746055450688a909a214240c185190a3a2d2c6c589fb0d760cd430f877f0ede1abc391873b0a46116c6f08a03010213840f186410b02108425e866f8bda19b20f1c3a3141a27ec19a880b02aa060c307865f0cb60d942e6819703c604ac17e866f15da125c50448a98a12060c28c84f509ee14445028a091152280c23b8b6d0e761dfc35d85371b172d2c39289fa8697282c506834b1b153a6650280c7015a11b45e14d8b82aa3b2445384d10a12060c29b8519169627ec39286bb0efe1cec29189c788da2812392c5191c7a1c761bb83aa8697282c50681551d9213440c1851907461c7447d814506963ba4353877f0d76068c1bb86751d32283a38ec9c7141a0554764872509a214240c185190746280c2c18e9d11f6362c22d84750a46281c502873b0e7a1cfc1f484270efe1dec3ba871d0d621c3c222840507fe033402f83cf07a2282423e84dd092a045c09580a903293a762688509030614640a2834b1dd21a9c355877f0eea1aec39f81a30da20ddc33a8463141e281c2f586709b17283476483a31d3a0cd433a8d8b13f53b2628e85369d3b340472eca031bc311a45024d8b9696283a392ca0d02aa0e8c27a84f70a22282439288fb140a14240c188a9138e280a392c4d106961c924e3c477138d30460a88e5c8cdf11ec099866e96db1344291867508be283c5038b2f87da3b2a392c511141211ec5028509030614640a2812f1dd21aa4355877b0eea1ac4392873f032a122c21986d0938f13840408121023e026c0648043007e106c25f81769153134428c858308d20f44291873b0e7e1dfc3ba86bb0e1e0ffc1f384a107d2068450380cd08ea114a395c3991d6d1a963a2872a8cdf184424644938dfe1a920b4c77f0e3905860b4849d02c105560aa898f092626344548eb70cdd22a60aa898f131a0e64337c679132514d631287f90c8e18344e344938cde26321d5c51d1d3105560aa8d8b0a6a0e8c19c8c11115223fc096839707560e5c75b8a2313fa0dec5978ca11df212bc0a9813d027218642888047092522a66088535031a147c1b2814d072e2db40da81b71151139e27884e7032d286609581331d022872454c3a311520b0475b8a23029a0ce450c862906460ab46ec86691bc1286675b8a23074622a416080cd067227f41bd83bb0df21dac35180e31432373c5094c11874614d419c8e9d0726055c77c83931d6e18a40ab8ee506460164271851f074619e432788211822167c2c78b1b01c6))) (q (ReplayFast.packedGroup 6 0x168c090811f083a010c215c09b0191046608c845b0da2282c502846908be280c50380830b4611cc20e84d90856048402183d90abe180a215c119141628142348a0308b61b4404185a3083a117c50381c10d62036c215811b008603223c1c14503060682339c73b1cde0682202c7190e51100628583d11bc2122a1d0c3cf0929046620088fb1416046475c873b02d21e0c0a184a1028e05144fd898d0cea283c1d086310366033406d8a07080a19ca3c1ce5511f6282c08c8eb90e7e3b3c269834302c9046647d8a0b09a6046420086d11016203472a8eb90e7e3b3c3c1805f00ea01ec0858163028605144c680d1126e06b23c1ca0b1caa2d2c5048a0d0da21e0c30c851111dd1e0e30c878296971b4450688fb09a63ae439e858d12861424246860f09160f3c5a58a0307a22812202c5d30891046647d8d0102320d0c50641198802340408c8a09080a317426d85110c323b04689804702720b740938cf6880b23ec68083430256046450486ab141905762b183e28233282c47d84d31e12046468085050a461cf42c68eb28233282c50681191e12141447d84d308021b445aa852301061cf439f8a030b1a1c3c767848d02c6183c250840482333c24505850511f6134c680840100be0574291873b1cde250c08c898d06523a944fd411983061da40d080a9019a0462784c13111f5090e1218e329e0f0fa4782c42708893c0e27784449a0310046804f0182a604a277ece791c651c462de865c8d0b143c0978ef507a21c42295c6850a553ba62c68dd2880323ec2008a0d06863bf4504851108fa23ec4a18a0b0dde1cec0b481c11dd212840a389fb0a3e06347728501019a036c2128445140d3ba647d894314161bbc39f8ecf0802283426b8ee89dff15641f14efd91f6250c50586ef0e7a16342008dd314193b6e73b81629dab07cc15c4ec5813e032275ccef90a0e2812759c63b09193a6602485671d19399e2f5866c938b3afc3364443884e110a377c5091df110065058943138a100447d84d31df2070439f8ecf1caa058c06c86ee9cab23ec09689428803100450548ef89b619247608ec30b3a39723c1c5a50c911bbe47d81471dca27ea200c94308021e0c37788fb09a6142477c873f1d9e07040868ee513f6051c477478391f6282c2698782994b12f43274783880223ec377805f09b61b443c1815d028e27ec3148ca51caa18642888ec10c9a156472ec04707c51e0e4a1840111f6271477c86ef0e7e3b3c0b288fb0f06070272cc5111d81395626d85a5084212f430c864c938b142450548ef82ca1e0e19489fb0eff03647724401928623ec50484cd0a1a100408a877e8e2339dc245440191de250c47d8a09025e143426686d1140a1e0c0418a0307a2122c394872d0e220f944e2840096bf07cc18d44059daa1012477c94311f6282428684cd00be1dfe4778a0511f62824097850d099a1b4439e858d091612343bf83d10c1e280c5a5c4df0b4a2cbe20f84bd0c991e0e4a188fb025e143426686d10f06122c2c6873d11df148c5054809819a2d2a3c1c3cf07a2280c2d2841c8eff282447d83cf0262122a3bdc3ed08311b460aa894286670ccc3684779807200f424a405780ae130a3bbc5151d891dd626e8e5c8ee7143440445198a323aca3b6c50d1d711dae23d8e588ed3144c72a476785f63a623b1c471165d1d8628d88ee8eb3144c76d41db8aa6076a3aac1c90ec11d2e1078b5e8dff085c73341a58a3206920f6c1c903d907c60e481f083df07240f74245839609121eac3c507a90f5e1e283d6888b1454222448d88f61232244c47b0911068628c81a0834f14640d3466b8a2e19aa224c5150891110e28a8442888f145422346eb8dfe1baa348c76d0d211cc63bc87308e071de438146c98ef21b223a4c7790eb11c663b587188d471dac35146898eea1a2238ac7750ee51c2e3bd870a8de31dec38a46e78ef61b9a279c77f09e50fae37883ea8e731bc43b447378de21d52384c6f10e111a4e39c86928e6b1d9c3c147338eee1d8a295c74b0a551cc63a4852a89e71cd4279470b8e6e13ca252c73309491a2639884a487d71c2c1f540078d12001a77dc149034714640d14ef989a6148e28985229c7f146471f43db8a220f6a317c51d0c5d1c76271871c8a4311c42904e6b8aca39aa0f3c1cf03cd0f7e1e483de8253120c09441e5839e07920f0c1cf03c108060e88200893311f424c449588fa1252217c3cd085d0f861e483e087c70f241f144538a36114a1f9c3cb07e5115628d845488a3146c22844578a36115a22cc51b08b119b628e866c8ce3147433842d583aa0b5271ac1d51c6905fe0a8817e8367147c0d941ad8a3e06b2722c51f1c8906be28f81ae8363147c0d846738a3a19ca772c3931dc93bb6315860c9c8f147c7234ed58b0219223fbc64b0c92362431187f6836b147c0da4ecb86ee2bb2764c3ef09853b160d084ef088911ce1f6847308411b460a3816789a6144c0b38ed10da12e5601b808687b711f430d83da8c5f18bc5ca4ebf8c3618547584eab82ae130a74ec5c9139515d62ba85a69d330bd417e8d5a9d0318940484e5d82f205f409a8ed881a3147c0684e4d8816130a725c39302ae0c7a71ec60f0c911c361f48e5108021c3438a4e3782a205ea6f0ce9f07fd36864e4898c9a4b05344e44aed8a3205140d1470f8eea) (q (ReplayFast.packedGroup 6 0x18fc31c8dfe9f333e645e8825b17e50c76265831c9f33099412f8d389f2f2f9c6d182711a513e562b081fe9f2700fc09f4f91801e00444e5419d8a1e02c40cd4193832613a40ce4f8f8a22173430d865a9f1b111c272c4e50a453cce2d18f329f17026c0614f89813e030a227c4790c06113c2fe4f87808a12624e2c04500921252187c661138a197a0e6c1c9039a0c3a7a0cf410e7914de35e80ad0a1e14da7c2c4d702c93e067608f811d853e0e7618ec1024e3e0602381389eff13e41af4f7d84920a527bdc4770b46108222bc45708aa12fc27f81b49ef316c42174f77807e010c24a49c59412271206bc0d301ae008203ac07b00ea008279ec0411e791b463688ef48be33ad42f886709eeb11c42f586008e2f0f441f485050e2d3dce0c681b09ee313e47274f6f895e12fc20f4f6d84e634ba7acc53b0c391076041841c99eb33d47ac82e505c232fa67acc5319ea0bdc65d46cf8d9e0f52780c1891e013dae12482989ed3131c28486bd1cde2e342c6873b032a122c21985229e5b131c286846d015a148c3b4873d09de1bc42c6843b1e5a12327b3c58700d63d9634987529dfb0b342a78efd0dc53d8e01b80c29ec3173c3304f5f81b206c27aec0ad1735202e2f685fc8e2f394440587170e1e18e41ff4e938a1a051c7494f5b8b9e1972202c50b07a210127accc5705be312a352c48d0d4a0bfa7abcc0304ca36c220ec5a308ee10727aac5cf05353d3e7a78f571eaa369c13d8be49eaf096c138826f17d53d56131826517ed3d3e7a78d3d179e09a46934f4f9e9e2f3413a8d2c9ea7096c139826f1b893d4613182671bd93d3e12f825d17a93d3612d827117e13d2e0228f498aca3a3276fc5051dbd3d162688f449727173c14a4aed828a2e4c5764f47808e0f627a2c4cb09ae247a209c50b09191026209840909853d0e282848c9e831bc421d4f2b8aae3caa79fc5cf01893cf62b0828f1d193cee06d81ac9e73051c0b24f3787a2122a79ac38104920d7a352c6a50dd13a3e74786e09e670fb42388420982302146084f21825a3c82798cb8d03310e162e985fc82830e14338413d8282003409e48ab8cea22aa797c4df0b3e1062765cecb077913ce27986ae9e5b183c3884e61834639842464f2b8aaa1972794c0e308b13c9e1b88f25870e0ef2791c1311e430ca40b24f1988da285650b86751429251e4a3867512913afe1e685009b430e041de4d8b8c160d72507c5050a4528361e88e2483f707ec0104a0b80823a32503c1f3046d28162ae85af0a8523ee06788fb088d27ee2d2864e938f033c07e498d819e068247ec98d11fa134c50e498d899a131c47f46cf8e121b3a4a1cec31d82196c09b8f1e8c3f187c1958640901b060c454443d8306068a1f9c3f30985101624484050879202e2858e51080a1222392c6af1cde05a435dc9c70341047e73781a482330464405880d14161aec392851112863c645068675141e14744fd812b023e3afc33684c1141219846d08d250d5e263473781831b15047e08c86bb101a202c392894302aa282c78c8a0d0cea283c4fd81370a22137432d8ec114123c7c33685f7023d27ee28884dd1d863afc501866c8e4b1aec50581191016203428889430a123c645068675141e28140958a071d7e19b43388a090c6219844fd8365073626340c18e9d16e21c92503c119140a05c435d81371286055428884dd0cb63b042e68f1f0ad2168c11e4a059416203440581190d76250c78c8a0d0cea283c26885090a22137424a8ec30ac63afc33686711412272c318866113f60d3c1cd85bb131a10a40c18a05140e1c9422f8b909e3f17341f14f198a22186478c4da1928614241b28e9d1b413c761f684509e3703443ba4e9d8306065a504c5cd1d39280e26081788d771aec5018a0b141214142638a0508d20f44291873d0b1a122c09989429e33138c3fb444387d2110a78bc4e31e2b16843274f11836a038606f80e100412e465c885229e1f01fc0ba4ee98c4a19b26c3c2d30c1930960568c24914f12ac25f817a8b3b16742a146bb9416282428284c7128605542d18ee91e1e04ac6c38a0d140a047c22d84770a46229c063873d015a2f142c6848d0c7a2eea08fc943023e1aea787c119010a05d2774c94302aa168c08c80851416282428284c71b0e28347878f11140a3c54453846d0a463ba439e4f158b4611dc20e823d008e3c4e2b383d89e2304640428e5e9e1f138425f814d084211dc0e14d878b46046404284e10c92399425e8d8708b61082786c46d0a451d0638f87409cab39542464e9f891639562c6873d0a45271e250844491f713bc0d048ef80aa08da29bcb8d0329046650589c71caa23ec4a18119114e282c377873d0de22e3429b8a090a2214242698a05015a1da40ce84ef06ca10ec2de86608da33b4437745379416250c47781191e1e1b44506894311f61bbc39f8ecf1e1a27ec3b785368da3250c47d812f0a12046447786d10b423a7c39f86ef1e1f116c35d4f0d828e0cdc77a49c78232271c4534f0b80860f8a784c09b01893b6e2d086489d733b6c2464eb38e321ad274fc8fb099a1c9c71e848c9bc31c7c3604d13807e0302680ce7702c133de3078ec298bb1d243a74b55831a06d25a5c0190271101e20389379d3e1222477c11903891cc64e5866c8d630fa422244738b0a1cc43a7411f8106) (ReplayFast.packedGroup 6 0x80231ac5390a7e18d46bc440f881e103411e8f1380923c4a1f0c3e107be3a2c01e855904792d5e5ab83dea0b301140f35057808a412282ac5550479414e6eb82e11b95414625684af06413bfe2068efea09f15840f34fb99f72329c63a82d9193541362548500a09715742af849894eb132c26a8a74a093158474650478ba60ae2062c09f018941162b281e68b3317ac2cc4f7584920ada2ccc1db1eea10a42cc873091df23bc11e4e6388e2398a1c4c38907793a162568e8491df23bc04441fb857207ec15b4f478abe3d1a7acc0550115094e2978f5882b3095412981589f3f12b42578b0a9bc3109c06781a11bc211126bcc3cb08fe130a501cd79140609cc12d8dc8940737d41338db088273e7c20949379806121c5d04129829604a23eec4a7096a05e23edc4ad14051f2e5d68b9d04e62e823e4c1d503a20c821ffc421083615641ec40718f921f2c010406f926e0ffa000c06f000201c20bbc7db0fba008203bc14f00ee05da821c3971ee539161cb8e449cc717bc7314fc99d6a17c42568e6c9ea318c431582d48367055c1ce81b29e6f142c79b4f3584223f22275c50f09d53c860a38f20880313242004e558a0a3952591c2f516453a7612d8f509b5b0dbc79a43eb8a123a721e3c3c707d50ece28e83b28ec7027c6d641db8a3a1d8a0e3c1c703b53a7e26385051d3d26160a6898487b713641ed498583722612820c18d035940fe0db814d02fa034476c43b388fe0f2c271862509850ea61d983a70752338a81ece13181610dc707503181621e5a5b9cc9d19520b6463b4b6788ee40c23a5c6e916e61d2c691821b16cd40ee1e483cb09c2107a81cc5a104750dd61ba83c286b30d642805037a06a36ec1398da4a06b096c1338dde9c8313841e483cb0b463902730c50d1cc1409e3189026a0670f24095812d092a13743d6485788b63cbc426c85708be11a4426485790ae118c4254f418a0e117c2138f41141d40c61e483cb0102138420d502fa05e19ec33c887ca05f2114816c675109140ae5fa8c0f04c22fa25b9c6e916e6350c1048d849e5f0f241e58f2ea053138c23f83cb0c52409e0a884c2a04b04c409687ca9cc304cc0c18e60a03f0da480f502387923eda810c0b10325407e099850d16f90e7e1cf8eb6877f0dc41c083bea03b20dc1e8883ca037218442a83d110e11dee238877a9643174c2c085fc961707cc1c883228b3b16542ce476d899a1db2579cb2115e62c2c1378ae495e709745794b2196422ba41318b02a0333c945505017808640562af83d8a02711ac52750118bd2178c2a1500f94d6299c33a8a689f8f0aac11d4b2795d22c9c1338b028dff01447e341c983921bfa806c055010d2bce12d8af2a01719e44344fad80823eb2804c9270cf2248a58ac55b00820792570c4bb0a3e12a47fb817895bf0e9456f4ad995aa2b841398ad8958b2c5455a826715892c56132827f1629401e5588ae504da2bf2802cb1d04f22ce2560d00515722b041378ab0a00b4014574827515e54016138827b1641400e33c89f48e2f135438b4aef8ab62bba7fac17103812bbe119803b03c92a861188ff4812f097c04b4a9f8af2080254dcaa115362ba410f8a9e9537089410c8a9a95432c74577821b1541400620a808a9fff0a741de4ffd8cea25d27fdc891112619d44474ff992c6259433a89669fef070c087817a849715dc10041fb849607ea7fac5771fe701541004ff18b5609127b0c4f51ec13fb6026806a95bf3fb456f4fef899e29327f6c51f03853fae49f867912813fa644d88a10cf222927f3c04f1fbd026604c82449fcb15ac2c34fe380a23f7a7f0c05103e13f7e2b781f09fbb01442b681f09fb7149429483029fb3060c28481949faf1cec507c4c7141d3f5633c89889fa727844ee845f13b52cd62c387378e6e1b5a44fc89f08be227257ccaf9166a2c7410e8aee9fa3138c3274b2385da0bc46b84af995f22c8c1108ae895f308641138af89f9700a47194097812e3f2a7e7c02d1c653f362078e8a9f9716b41638e8f04893f26028856d1f8f0b1c74a81f09f8b149429485c09f871c2434a4c959f86325417b8d489f870b8416f8c6a9ebf0e2c7af4fc187d2118c2224f5f83763d7a7dfc60b05a93ef601b81031f153eee17882db1a713ee67dc82f105b635527dccd6305ca37f27dbc4db0a22186476049c788c2271a202c4c908093ed626e8079026e05da7d9cbf71a7a09fc6f64411807a156420883e29b5b0a14699c04101912d861438f9496af157c2b1865c8e2f11a438b46e98dd20874108822916ad1ba6374822304162d82374c6e916b12ffe5ff8dc31ad6096c6f54bff97fe09741378d3297ff350c1318dac97b72f6c6b58c1b04e237aa5edcfb317fe09bc5ed4fb384f609d46a14fb18416084469e4faf803600440644fad8ac2079272ac4c71ca93eae31f8c0a9f53124c3a34101815a04027d3c12f1e593cc679886bc9f4b03ac07c8b9103413e462d785611f223a32736c5110c3639b47604fa38d523e865c681929f3f1cb437583009af334dc6bc82611a8d3e765f08d7904f2351a374c2171a2d062e17f818b0dd13e6e7cd8f9d1ba2096c6aa4f9d84c2099c69c4f9b9b6a368c1398d289c1338e47bb80c0993b382464e8d5905ea31a264ec2f305e23272704cdff192a0bf46a44dfb9f36382431d8dfa9f37)))) (q (q (ReplayFast.packedGroup 6 0x364821414b82963aba765c1831d9543e626f8420a0b3159482c50e18ade16b4870475583be3a1c73885290ea943de0f887370b09433621390cd088943b62e790eca1eb11a450750f3868a04bc680c0671a0143c64e5866ea16f03a40b1409d813a030a857c2d91c1541860ea81d306c5409e28e902680af053c02b4d2784da349a7a9c1d103a60ad2225c5b5089610ba684c3b11a113a7622184cf0a0e42da696cd2d1ea63a746d34d2d9a7a35b41308d2ca0b713340a281830266433c57682ef1cc13c76288865e9d3720345b888d89ccf087c1098d1c8ecf41843b3905a85c70b8c1778df785f235226a5c2e31021349669282dd05e6352a692cd5b05ce37da203c46b07a2101a2f0c5e11e3923662868e9a91af06dc69248d586d214245be48d3804e151c1fe848707ae42bc2c448cb8c520c7a45cc36d20e5189631288b911870dc46d0488d8d6e05fc01c813e8f370e341de4799831a43c2312c88d11aa1e6c3cc86790cf6236446b86250cda399c3fc85d311a60b0c465845f1186133c22190b78e82148a503c1f3140e42dc11d488d91aa142444650f1872e393a877c147066e0592876c3730cc11b0e19286c31df5424625a84a702f51de63bc9090a107155432443a982ae3bda1d3d08307520e9c67e50eb858a1b8c36a8fe28d171a2c3aa504ba096126476184d91e1502662d58098a1d310c41fd83d4a1cf2a44532867b151d404e80988baa1cb293c2328a60a1c70a1c5774cab99ca081466740878026002c0434031a1c600c401a8caaa1c731b40198d66a1c307c400282448a330df428c4f39865e3ce286fc50708da3be286ec5ef0bfd436e0a6817d207e042c86cc189035934066808eb88d7705a473781830d7503560a781b701aa06b21f7c3ef083d01de0048015027e01da7d9c45f1ca93ea67d480fe998333047d94fc38a920ff40008fc307a9430601d8ee18ab6079a70bc48308fa04fa701c5111f1e3b8432d4dff8a9207241ea87030da535c66e981330e5a1ae40c9427d84fa4302408c8111ab2380c1758dfe902320446b882d91c2d204616b82df1ac9203e3148b0a8ac712b425e880f0b3e1dec23884210c920f6601e85630c320f62407c4ad101e204486c81191e0617242f085fd0c863bce1b88ef29e07189c3118543171e3c0a86cc679142202d62f58ee8812b10dc04a80b4a1af34ec6b082111a353ece65c8cbd044e330a635cc6b05d2359213ec27d1f6609bc1388c1c9f6709f4600827b1f6509f613e827f04e62fda860d0d721822f3c1408fb2a18309dc86050d79a8a2f7413a8d6c9983330410e82191a053306676822119c515f66638c4b090e33021f9c57d07e543561d2833d120d434e3108310a1a340442fe50cf825a14627b5c3731ed543360f18dce824b049409c50cb897e06b2830cc9f19520be46354f8d825e2bb27a1c12f0a311f260a886290f9123ee19283ba8e3f167c38e46c182d239bc47d44498d823e3438f849b0891063e2638f428253063c0944f3788ee41826c3c62d1b0d29d62688a749d73132479b407789c201da6cfcebf1b3d382623e8e08928714444a144078992101a342c4cd0d0932962668eb88e1b117438646c589563292223c0cf0d8a111a0d3c467034d43261948edea18f04c472a50c58b3e1922861c4671521430613c8bd4a17f156c2b450bd83ee08ea191c34d064542ee168831ea173120c24082d4a16f00ec7a4464d8c5216847cf864c8667019c1994f038b2e19220d3c1691cde033c0d381a509423c0a4e1c3430656240a169c39103fa270a158c04120d905661c881f301ae08d418d823b05620b4c2ad81589d7f11fc75f50b582e208ea859c467149542c6240861c82530b4409442c1857e0b041d141fd83fa0ae2857c7030e9d23ee06788faa15b03bc61e48fb91f612842244399873217c2272c6c11cde1c7c39d84e5088942ae23385070a461cec73781690d753c362838f0c8d77109c06786ba9f1b1b04737871f0e763e32854c1130c050fc61f887609dbf04c476f50a787da41fa852c3f1098506761b6819ca1470d941b9819d023142861b283ea9ddb3bb4758509f825e123284ec36d0231426e007801d02714266761849909b23a2a1a0c343068223ca84bc9e10cea279284ac045027d424e1e8885a8e7309fc67746d78e721b5a848c49502ba3b0a7bac3911ee9423e02281e08ecb1d243b2508d82920de40d3404b89c204dc025508b84ee10ea844c183025a2bb2843c6151b0d42161078fe6874f0e9c1d68ce4a1070ea4684508186d641ca83fc0dd0bde1d82390c05904011b1639086c5034141f675d8b6ca0c312f425685a320c141ee23b842087ef0fdc397507988d2293283bc5bd205609b413c8da4a0eb13140cc50738a1e02c40cc507180fe08d2244c3d10912110a1eecf770185012e1ee87791eee2714025444388ba110a08fc11f0de5417e23b86028e4b033c21387250331201e12482968997132c308818302660da44034f0588be3c12244d05f091141be19588ae8913132c28584889dab0e4476a4f33810a3cca836c285018941ae2af83de8d371b5434d50698b7210ba728c4611ca1419e712843718314196318866ca0c70df41bc8a448d1f0724027868ea0c3020c210505f8e3e1ca282ec0412089416e70b82f71ac9325664a8d5b1bee0b9464f4d798afa) (q (ReplayFast.packedGroup 6 0xdc45a68f19115507861d5881702321d4c17f81e111560b861b88b4c83c30eac3a98a150756205c08c83710756205c08c83c30ea60f041d5881702320bfc0dc873703c21a4c0c180ad0c4220340a4837f0d7a1afc5c68ed31fb213ac17082ed06190f063a985070756205c08c82ff144a134440c8709132206e429183c10e6d26461d588170786046240cc3ab102e3c9408c46939e4a1a4a3a9c8c30756206c40c82ff0232205c3a989459e2e168478185c90bc617f2480c60b1c6923fe6688221196923f6313858f0c9d158e31386230ac51c0e3818ddb1b1e08146af47038e0635041068d208e07081c10c8d828ac7180c5028600892f158c73243c18756264c0c1814905fe1cec39e8e6f171a068c1bb8da107820d940de84970331058e75d81628dd73a9c15b42ff8756230c08c88170e0623f448088ff143a25140aa812f1db6183c84f813d0e5a0cec1b48c550dd63a4c0e082ff13fa0b3c3148e4a9203230c08c83ab0cf224043818a1f102e25240aa812f1db616843078e5508b604f419d8369193e195430147038756205c7db83c90e0619e440f8b4e8e070eac40b8fb7079220645a741e187561c0c4c841258a2211f47db86190d5619245b283c90ab2011c84d84b90c4e188c09281e10a8522ae45588ac985322b42378a10969f144426d86190fed2d360de83c2966b3aec77a4aed82721252500cd91043a35fa4ffce6716c525be0de83c08343068439d849d0a45251e1dd8b8b0ba11c361e8870c91a7060c2668f8c8ea705544a2474f89a63c823a6c6191e391cde4a389448e131a4c4fe44078a16101a383cf9504821972381c9930cea263a08fc11f07751b662868f428d2b143c392469393fe19d4500444583062bb20f1c1e308891a361dd8ead141d0c3e288830e8b133b4479c45878a0e148a0f0caa50cb5009e02683fd00d63d942c5400199a6000401381e08acf010c3a843f98ab23c2a028c56d042a0142013c027000209842438ce8804f00041308cd31972009c000826119da000413685bd223a0f5e12c8c28804f0004136826104b2009c1fe83f9176e2d3c6758111018d0c4e26e8ec083c3098465c403385ea331a013c027000209b41308cd3006632e41238bb68067000466981e1004600ac101854d04da098412c8cb9169e3d24116803319e2332c671863d0ada1cdc73841e1800209b41308cd304b207842b68cb9176e332c020822d1e92338c67882f505ba282c6288ce10a62049c71a8313027e04e426e817c83c3080c2a6800104da0984669825903c232e45db803300822d3c7a48ce319e218f4469858907ae31420f0c20303c2000473885670ea61a4c101800104c2334c65c8ccb12de08b40738fed169d159e101854d0b0d07862a68b348067096465c8bb7185600ec8924027800209841358ce4800333546698cb70b7a09640008f8719be078402282f5189d00066698cb70ace33642a6800107ea080c2de8259223e44740208f4919be282c2ad8cdb0c7a162c3a787030066313c0138b4d01064482019c0330db1159e6698cb7090f096474c43d78e9e1c0c013400199a632dc2de8259223e447402081e104b2334c65b85bd223e44740208f4919be152c3a68b4d040600042b4855b0ace336c66c83fd004e1c1c3a984870b15009e01583fd07ae121409f80190d9500066698cb70e9a2d3462780011d163362000c027040609646698cb70b7a447c88e80410d1a1c2434a8cd502be00041fe8cdb1853156c505468d804e09646698cb70b7a447c88e80411e92337c2a586d907fa1a3466d474d99a632dc2de825900762bbc66d8545223e44747a48cdf21ee080c1168cc919aa15b431e85850e9a077c7f08c29224b040c78450f784b200ec0f04cd384e6099c669406d8ada014602890f6800301b4000804d01ce3c246144f8784b215945058bc9a23e44725e2c56d21ed2f0e01e8f1e976b2314459867911911cde39b8588967718ec31ccb3b015602bc4b944878c7a3352024c2592242448c4b79127176a15848928569009200ec31c825f189e33645a680f50caa337c2438f870c492cee46780b1112118e6891896f224e448431c8655179518e6891896f176a449c892803b167601245e08259224215842b48b9b090e3e5410191290c4a03ec5e185f70bf62f245e2856b0c72234a894c60f1f0f19647c34bb5a2522ed412d8bb2a25309c412f8cb6a24f449c13a825f19ad449e5de825d1769449612c9049224125be891912119a62edc1348ce50cb22edc1328cb904d2339432a82590ac215a4628904919e23e1c0248ce9090e189405580af12dd448e12c80c6a243096488f80c72239447e88f827904da334a88fccdd04be33ba88ecbb7178e09845da511b8cf62a12585c15116151de63bc817aa007400c4fc49fb89be18a44fd5111a2223ae27c3c0491f0d06ce06c81b2a23307140e1814d16a9445e04d8f3e8a6b138c29a5115825e122a889c5110d5618647db865b008e3c7a3c0c61909b61e02888c72302d2110a887c18d0a01427e286909ea21b02b435d86a1138d442e00980c2832b14340978194a213169487c510789be1e02796c0ad03260d947964e518a1e02b47285105872e2d52881c5110a014406737843c835f06340a681b7035d41060a681b720811c960c180ad08c21c9287fc4c70ee543f613c8b86a1f7) (ReplayFast.packedGroup 6 0x67423f84e508ce0f241e586bf106e141c7db883d0f82131c05685230e7a1d1c37884931ca2407441984df0b3e107c02f80fd019a0e5c88c90428d7f06741e48fb709ca3a0423f8467079619e43f388610fae283c39e87470de2124c728901b09be167c20f805f02020afc3cc882088e71524239467389be107a332c2010565139623f87970a0e117c2728665031a26141c187851df21cf42c683c90a7e007c7db83710c4a0d7481282d51d723aa43ca46658f2e11fc22f83c90cca39bc39d8a0f1f6e1892332c79709ca39d43d287891e4e1e3c406878689cb11fc3c984e50f12117c1e48fb70c4a283c39d873d1cde2e343c381830ba242043c7878d07223dc487644e59d021e9433c8792889319e43f044478b4238f21bac12f1e710676223819d0e6e1fc4429847f033a111c42e83ab10ea0dd40de902e86eb21f426783e907ea109c28a85870e761cfc73781691f82110c06685d306ea20b40a486210cca22a21bac0110a7214cc76a8f751006169c0f28cc0833b11fc22387b710ea112442e845f0fa61bbc39e8b8d21f61fc40c18507025a065c0ce8369103a0dd442244498f6e217423f844710ea117c3e986ef0e7639bc22481bb0fe20dc4765444990ba11fc223887508be07040c688450f6e21d43e9877f01b20e5c41681b5028e0cbc25786d115da21ba223c4490fe2063427280cd0f420e5c0da84af208621d422387b715da1f4c0e2885d10de0dc47d344e588921fc43d084470f6e21d423f8467172e1e643e9885d0a22207437780ad1be621bc39e812f1e822e3413b819288931e8422387b710ea11fc23380cf028a1f4c0c186730ddd111e23f801b002e348407287f10f4221d423380cf0fa6060c0d085d30d7e070c22488750342174c0a0887d088e2172224c49d09420524272882d034a4194334887c834314240c18467019e112436081a08d7f1f4c3d0801100361afc42e4d2190ea34841d5887c9a43261433c88448d7f030c35f485396ce214a59fc79f0f6a004400b808908f221440318b3e99db004400d80c30f3e1f3c23f8017037e039435f87ee99d719d442a4ce98cea1f5a66fc67510c1336e33a87a499b319d43f74cd59b8236ac1378d3099a719dc43c4cd18cee19ec43c4ccb836e053476e44d989b22bb61e48011003e14445764cc9a12621b265bc1b7036532762e7818098d7347c817484f904e213a5b9cb73193a0b741738c6a996b1cec2c34c4f9f6e04fa615c5cf0bf9285650a8d3f1a5e097c5eb4c298972192a5c8c811142e37dc6924a1790220bbc6924869810a169481d4867972210f2432c2f119e520e61e4883890c7218c3e7850d0f8d218e284850500e1215e42084631fae20f235fc0cf0d7d20e67db87ea876705341d9458788be161a36cc6790f9e1b643e3482788ee3cba3f3c3c91f6e21c23e3c3c91f6e21b2038c3c90022007c00d80171f6e01c23d9c1831d7a2db223fc7c7142e20e423f87b30792219426986790cf6142443488671f6e215c4318ef9025e1cfc7678f390ede209a23fc865142e20e41e487c71852219c23f88270cf221a41d98fb7029a218c80f87e688ff30a443384e3142e20e423f83cb204e402a614ca170cf620e25f4c4dd09292e5e28f818d1d7d285e50b88671dae21a433a886496e732745b982db05ca359250bca171e4e209a5b2c2332181285e4328a171cea21a250bd02316ca1ecc42b8a170e7639bc3e3880d130a1f9a5b2c863098e04c40a3832902ca3b3c39f8857142d286e0c18f69101914de0c185370879285e4318a0f10c9285650a827104ca36a250acbf904b62fb2508cbd317d2099c6074a059f52148a2eec4f90cc1176e2ed85290bb9264e13f8d3a932341f40c948d1816202ac468498d8226031a4a4c2a30779234e07c82cc915b2fd45e9825b17d122ae092813c903f16842fe4819865204b462a4817837643ea3b6c5a10c051d4e1038ddc8e6f05340db8e448e17118488641ad829a03640d646898e0a3f2a332c4ed0d11127e19d813116d9111e28781830a2e109c2308de1131a111c24f86bd0cca1c2a384c6291e291b66286812f06fa14641da88d28d7f02b45cb45b1938a3d2224bc1d1039e08da20cc50d1dcd0fce28780ad03063cc471f43d991a60ed436c435b86b60fca037c4c907a211741f4806e85ff0cbc74942e183061db20f0c0471dfd06061d582ff03c2138c0c082e11042207c77981810832078476d8154830310640f087530756183c30c818105c222b450f81331caa30a4233846f092e286a170c3d90ea506063a983ab0b62060417088208b631d4c1d582e1103d06060f082ff09c6060447e8b8e8303078430c860f08321d4c1d58181085216c408c8679143e286c50b81331f6516c60c084f70b621a4e1b8866089d7060c1f58b71034506063a982e103c2186430784190ea60eac50f8133031e163439e81810cae285c20c81e10ea60bfc1d58b4d02aa3c5c79b90f5142106061d587530832183c0f08619143e13ac099818f0e5a1ae426386930a0206042e4866106ca1dca349c3ab0ea6106417f81e109c6120c81f899307d60d942e4866089d704cc0c7858d0e7a131c284851b1436148c22f8a1685c319e408c82e105fd10663a983ab12920f6633c88c302310f062718e650b3e12f4324841907b210820f0c1e10756205c08c875305fe))) (q (q (ReplayFast.packedGroup 6 0x40b2067c17702ce067c038847f03760d2c0c181a507063b5c0d0885b0f3e33b406784610d7604043508e4101fe0af43ff41a18306134428483450a461cec66d81a12156069c33488608707210441b879309a242aa0ddc1bb06971f0476b8ce90f9d06ee0dd885b106e3b5c66f41bb84b23ebc0c183c9002214cc05881bb16ce107423b84d91e8a07941a5845f0b0e2f6439e8b8d20e609bc5fe434b8022007c09d82591f5e210443687b506e204bc0decba7174209bc5ce41bb8376117c22e8850837702c412c8faf03060f240dd8ed70696144453a8383071e21b4664876b178204bc0de87b4871f02c438b867510e10e0e675885086970dc4058850f084e19842de843b0e361ae445c41bb8306210441984d10e2e1da441e85112065040606784270a1e040435d87250d421c4c8458dce834b02ac818417780e20eac668416782ee0d2c3da816700e218dc008853f003e14cc3e7819d10da04ec09781a5108206ec1c9861d0c2232c41d88c9283771f3c3da819d10da04bc42d84d7105643bc3548b8d0f32206c1b59020834b01c40bb834b0f6a059c008801f033a04ec3e7886d025e06ec4158337031a0dc45cb850310b6135c23f90ef1d261aa430786f11ebe1e7c23081a483770674436885b0f9e18dc008853f003614cc75281bb0c3a1e7c0618611015a2ec21c0c011002e022400d80c30f5a20dc3e087931d4220ca1b7c4c101210d7e70c83b11bbd0d2e1a58167130a05dc0388cd310810d2e68f816682ef05dc0b3434588ce117c3cb41a588fe109c0568711087506762888b9682ef01c431b8c6b00e219d44c2838f0fae1ee440b8b9706e221843d285111f4e21c20b3c0710fde33643fa8ed70cf61f82080c46108ba1e52046c183034901c60468071033a1fbc08088791cea21040b3839510561f1c80f87ce82cf01c40ce81011d6e21e2080c0710202210404687ef033a004400f87c7090a0dc43e78177027e04cc0b39029105605241bf885b0a6e2d343cf41778fde1f3c43187b520b61fbc1bf8f271055059e1b884f515a20db4876881a820301c404687ef033a1f3c0b381011055059e038808d0fde06741be81670db21ed20b3c629072240a45858b3106721ffa080d01f0f8d0236038819d08fe004400d85330a3e0234080879f02ce1ed41d9902910f220ac1bd87cf10b6030c23080ad072e1e64610881b08f221a43ff81e503b22f5a0b3c071011a04041d2819d02b607143e7815b0f3e004400f801b0f8e1214097813b10b6030c7ae410180e221041c1810106de0ef2080c0710f9e0e0c4c2808d0f3e004400d881b018202ac0808b55098201c43cf819d08fe39944288465167d0406038808d0f3e1f3c40d80ab0022006c060819d130a1ed41c1801f0a66040409c8e8d025a2e843e58baf057a17d415682370ffd04063e78e7510f21ed4008801f027204b40bb408d80e2023440b8840811b43ec0ce807110b606dc3da87cf0efe20ac19781470f8e1a14413885080e3067423f8071011a0404283845f02ce0d144138e8110aa133c39b877f0f7220c43eb8ef9025a16221a2ce81102e21220b3c19d00e2023408081670cf206341e48011003e1cdc1cb8f5f0f5a1f047db8e4f107a04ec08c8faf025e02c40bbc6691751059e33c847f102e0f247db88271066110c0b488568203040474088608203063433c8f5f106d03960408e5e811b01c40ce847f0022007c00d8017104e039404687e50fc63ba426787f50b0e1cfc767810102ee19e479387e082033ba43fa8449070225bc3d4874f0f75023623f819d00e2209c42680e50a2a230c774808d020220cc41b8849104a0fa4267814906fe18842c3873b1cde1cbc2768efa820306740388827109a19e443088551062141c26785230e7639bc2e887d6811b3ba4413810109a6051404681670cf2218442a858707d21cec73781690eee033476a4167828a19e44308855100a141c033834502cd02360a284d302b600442998017106620dc1f485070b0e1cec39f8e6f02d21c3c3bb80cd1daa3dd43fd808d03ca019c1a58167044e08845ac4101904e00442998101106620dc3d684cf205205442c3880f0e7e1fec38781e715362be402f8581069504063148ee9104e0f2433c87b91f6e40a478b901b100a0ce459940e5904e213423f85d301ca1f9474e87e281cb209c080884b099e21340728679106e0e044b788630f8a1ec4291873b0e7a39bc5c6835e8203174c413884d08fe141c74e8101070225bc3d78ef90e761cf47378b8d0f860d7e09690a11d9504061e48fb70ba6209c080835f02d21cec2c38a0f099e213a1afc5d3104e110c2f6867910a90406419883d08861d0450740fd899e110c0b48cb480e306741af807081cb1cac4304071802e006c07284e508fe0f241e586bf08f2137c2cf841f00be01c406788390fca119c008801b01861eec0568a0f1e821d1c2de849302023dac3ec82bf11861f82038c46700e21f9441c8507098e1eec29180ad0e8e124c07e407187923edc2338071141e1bbc39d87470f8a1b0424985d301fa02ac615881280e301c438588588ddf1c2c2338a0f0e761d1c36084930ba6271c0578c2b0f791afe2338f2f0d7e033c61788c303851afe1e4801100361f9441c87e307a2030c61287ba86bf067435f818d07060dc41af835d0a7e007c77882d48d7f) (ReplayFast.packedGroup 6 0x2134433471780021ce438b8cee938f00dc06447398002337238bc25b1989088638b8221198a09c45e3471799721ce45db42678e2e099a4c8c03b15de3d2432445b18a223a642d844998a2212624b7c133025a24824a1c2791b4524de49b8c7f1b7a0ba46d94937926e321416d8db6926f0bd416e8c7c91ff0b7447acdb117e209e46e447258e4a097c1368c908e4b2e841308bac8e371c9438d45b18b623b02407cedb0caa213a133c80f04ce09fc6934267979e099c5f2486790ce34fa45cd0371171232e5f0825f1a6d230600c800d019122e669582611ac522b6413826118e922a632a87169133226455888a904e62cac16c8b3891532c7416c8b189133401444c8afd04f22ba244cc2d904fe2caa43ec5a1047921c623689ec90df21bc4388c8905ca372a438c2f105b2321a437cd3b1f76319a060c019001a0302436d07310d3394c2c3481b90362fe2433cdf104ce36a2432c09f0d95218e16e8aea90c305c401c813890bb09e458d482b857a2f3a11fc23f04b620aa42dc151119521662c78b8e837706ec69d485784f2358a42ac25f18c9214e17e8c8904b631fa428ce1b19420bf46ae484f8c26185c2d090d0909b21346ba825b1b8d21361308f6c9097159450548459bb238641398d5c8f5f21143d78c98908b0b6416d8c6e907308bc744482d87a211a474f482b90520bc463d8267192120a681a8da4904f320c63d827318c92086631865518c120761a1812d09ae264240dcc2304e62f5a10ac2490301082e10588ff1999082e1058d03040e330a105c20b042a32f217bc2f719fa32fc1788c5685ef206c65e82f718a9206e17582ed1895205e40b821f044a350a40bcddd043635823fcc7f9220d204e2368a0f02661cf45c68f2c902305ec0ba814d0385203e38b8d451b5e0994600435b86b60c82402d07507750c760c1831c9007200c4028d2f04da2f5a402c27f04ce2fb2401cc231aea09946e347ff942209b413f8d2a8feb38e436547e58fca1fd46ea82d91a8d1fd617982dd1a711fc65f982dd18051f966f18d3b05ce372a0abc157073a3c423f1c369026623643ecce571d710f562a6802f07a90cde19b88f31cd223da19bc7d913a20cdc4f147d9865e39a44eb47c3949229c433c8a728c1b184c306468f804a1a3a146c561051a15a23dec26101de026474782c68f771abc24e91008f731f2441447b7826604b4488446380162d2a199c46306651ed609889608f630d0c0988611195115662ac85571d811ebe1788d4c8f530d0c7c247a5801a022a3d0c5090eb11e7e0228ee08f2f3f440e0479585263d3c0c0478f852a34b40c0421796de085c6f5478d89c622623c4c3971e2106ae0d5810d03851e1e1dc893a8ecf1534247c5a9091d154e1088fdc85070a0c0c0454781520a5a25ac56b0a8e089c31e858483df0834183856f03dd04ee3b38ae3096a2d943b38ae3090211f425984a702762c5c2b2864f0c3904ee25a8ad702762b2417a8b06896b2c1c3c3876715c61e2456484b5156601041458f4905ea2c5a25ac76715c611f47898b01153a03d425a8b110ece2b8c3c387891592057c1128b0d0aa610dc58982f50caa2c5a25aca9d0ece2b8c3c48ac902be129c25a817b160208943c6878f045e2acc3c3876715c63a242e2828d161a2c4c21b88f48f1f1e1c3c782db16091e3e2408483096612d419182d48f1b1d9c571855b0f0e01041458e8c8f0f1d9c571847d090642545848787160d1e2623e848321291e1e1768ac8807b00f480a4785a1ce2a1c22f8a988b130ff42c447678ece2c1a3bbc04d01de01aa14bc29703011d9e17582f105e62c245648b170ed21d9c5594769807e385a3b3c3730caa060413f8b12827711f4241803902e204ea3a9c4a720991d1e36b85d88e830fec219889d0b462302397c25d183909ae12c82610ad22e7a134c2690e5e2f941358bf68e5f0a041368da684d330046d782691bd91c9683b902b04be36ea38dd0771bbd1c5e38b827104f2097c69a47178e262f7412d8bee8e2709841398bcc8e2309c413c8afa8e173a2c82c8ec08ddf0bcc85746c18d82297236dc2ef069a2dca36cc4c9139d1b3e235846911b51b0688d8a8685df1d9c1778b2318da0bcc65746bf8d7e349440846bf9a962e42177c76716460bac1778c768697071c1a58e288d7716b47f38e91048918b631686da8d4324dc5fd45e1915a178469d825f1a55178613882651b4916d6286905a8b1300ac6ff455380563f0a1c1c035070501be285806e8a6f133488a45158a9a43a21dbc3b71a11026613080988a0f133484f450388521782276c28f1f590296052906885a73d4c16941fb9ea607ea272c3712145136626e8942881f103c1f0449389a62db223fc0831ef51196316908686830cf41a04449808a04e2221c6270aee3f4221dc50910cd107e0a484ea853700dc784427d84fa0a6c0c04395806e027c08880c0871f0ec416243838aa61b3c0e3434b8a9e38ca1a2c3530b6908861398279176506ee6b1827917a506960dd81a521ae083410a8d42837706ec5008219044236120ddcd1b1a2e089c69141a5840a082c3a94177974a2ec416e8ba282cf153c7e5410185ca2192067c2c51d2a07ba038c0cf02ee01c40808371034a059c40d41a580e205dc06781011dae068433a882083430dc40b3c5cf0bba36b2080c8410756)) (q (ReplayFast.packedGroup 6 0x60217fc2ff082731dc80f890885ff23b417f899a87a723b44c589b121e626b20e6c37b06fa265a003c1cd000d0f1e0568184878b15ac1e28472861b0c9419c89d4830f0634073818683af2a741e68f2900e107360e681d683ff02c446641d7831a061e1d283970f32120c83080711402251429785c904aa05540ff8187018e0ebc40141cd890a06dc06c8a0f084506a64348192830f28044a2852f0b9209540ff80c70ec106163ec819282c3183c3b9400787561b440038679031a0e941d4890506f630ac0998485027a0e5c650400787561b4433c818d074a0ea4003405397420ec45d4400787561b441b484cd025e06a4003833b00a6183c28384130e5a075c35c8193015202c44fe83731ea9014e266812f0a1a32444fe80b103261acc767872702c2122c75c805f079e28d42cf84df165d001e266812f0a2e143423d82ff028e0dd4197862106f61a1429b86a70d520f9425283c50aa20f4c376877d171a0c3486981cd032e139c30380530ae2061c0c2866b000e14ac2ea83c68353121409e812f074a28e419d814706ea18841bd86a70d521bb43be8b8d19320e5c86984e718b207ac33581a9208d1b4636889250266246c41688131232220c862860f1caa117c22b891c8da306341d283a906d232bc0998a3b105a1b4451b88131162431430790c708be115c51e46d1828e0dd419785370da21aa42198fa0947728ec1d282ff0c1e194464c4caf831a0e941d48cae993f0dcc64f4caf8266291417f83750c1e1aa42c68a851d72431453c4a2394460aec4fb435b829a147c27181b7207e0d6c0c48f3a9953246c3f189188d6f26ec80f8a448d1f0ff4347448381c62fba211c14d09c63abc45c90db08450d6e0a684e30c521adc4468ccb0906049c1ad43a9873a0ea263bc183099a0da463b4b9382a218a45c94375899a0dd2342c147065e1a1264cc18d072e3bda648c3731eb531f62d1905e865b0aec19644018e9216fa1f4c3e908ba100263bc49f1d76236263ac3e914ed14de2868ef51cee14da5aac39b0ce116ee27b85ba812302441cd84c116a90d8e1cd818d06c531be2a4806c852b0a543db8298985f30bc67e4c6b852a417414c429784ce0a5a617c3b919c930ae192890491d3121409e83a5038230944748133064a3152612c12f06763152611c2bb077530861b487bb830623643dd87728be717cc0388eb0865b0cb41dd4c01a03e24125fec33b21112fee46183ab17f3403c5fc867714fe2a525fcca93152f19e454b4bf1857e1b0a5f7c14d22091316262819297db0dac0c04be58efe26d2214c4290b752f76004910a97af1e640c044ff816206021aec4ff06b92f3627b865e8a7b14f40104bc781ea338a044c03701110e2e1c583bc978319e44be49b78cf226da5dbc45900e12ebe3b7897c94ff2ebc33c8a7e975f29a433a8a6a975b04b419d8ca0974f1e6450f4ba39d9a130a3a7c73f1d9e1d3a5cbcebb07d529fe535867b152d29f6055819294af04f440c49c99392230c52b49c994fe29f21b7c36f13912a060558b9a94ff29fc33c8a8094ff29f433d872b14fd2e4e85d888c86b302941ac4b9186aa2da605285008e172714385904521312d9e28f90b9221d0e8e1028d8c85273d3c14983a287e3179c1f84b598076413a3dbc0411dc11ed63db87b511c12d365c7865c88ab06dc22a445781b611d422b49d1971e1fda22bc39708ad23c64e8833b064a23c24e8c9d1065223ca5a5cca11aba0b946fc44578bde115a583cc891bc60ba46e548f786820cec19c88f694232c1c80147ff8cf219ec43d47618ffe36ec50882651ac511562f780db08ea11543b084ff21952cfe5a5867514b6294459f8a689697294c5358a5d167f11a42024b39a12e278a583c67b0cee27da57ec8c11f252ace559820504122c1a1b0c4f906c12bee776873084c7335457e826315f52bf657e8d68966b2e4c0c04b3396562c8c13986ee96570b6416e8f9c90ab2e7442a8c6696472f4469c82791aa92c6e58d8f9a963b3e647cb4b1b90520b6c11f4b178bc22c5c3f24b198b9a3edc766804705863c7a58bc2d905ba232a589c041162341247a4865c961b044c65f4b0b8012004c0644b09809e15b47b34b0796de098c5b440278056009a507c3cd141d2c1635682ca960308bc2bb872095fb335412e8d4095f7370412d8de895f332fc66b825b19c911461e583cd08a201c2140c113078509a6134818084ef2be41408bf504ee303a140c28104ea377a57ccdd7181609e47094aed87960f34038847515d916462f485910c01271e04f89c695db17bc2284aeb8c262a72571cac90a852b5e1508236936730545fc826f17ad26a615283bc8db3174c4d480fd1365142e28586d895a317fc2b986029593144430a865e95672acc6be825b1b012ace13782631af5283e1e58a0f00e12a762f78071202129d62e78f7c915b060c0a28b35032910ee234843a8e5f22b43978c88915b414c397c8ad05da1cba456cc8b05ae321a413c11b054e17fa397c2db1b9909a61348827115a097c39748ad904e371413a8bee904f09dc13c826117d508fe413823f115a319a539c13d2136380a538c47d2205283e23a84529173003c00e813e905322e44144a0189c623f45c78f03102927b600a8009027d275e6e58d4904e637f2414c8291a75273e01f804116e5219e26e85b0909b) (ReplayFast.packedGroup 6 0xd7a167c05307562a6419d8369000e2fec28883a5031a32641cb8799075212bc0a98181148616c47c0837b1c1a195442241d78a6614fc0eb424986e606020acc07f02b1062e1e583cd176d05e60a681b702f102161bc86c280f30b74670405380a601e426d85110c321aac7db89bf1b120f2402380850c521e341618f1f14e50216355812b010a062c3c0867911aa20bc0aa418b810a1e040aa86790fe505567db83c9169d021630c81251db61e04186818b20c60da430c8edb1f6e0f24355812b0a2226fc876865b09b2021458c859f058605543ce418b9f6e0f243f68b4e80f3014c003818b0cf20da412483b5073e18a478b87c9059e060c1d287e700f227ca1dac2cf031609243b7867906d224844b782d1972e10b2167c3b50317092431483a50f8e26d4435836903061dbc54a837d087a247c78b89f100f30ce43c6860f1402054427181cd059e0b4444681c31392143c0c5812b00f205ea21ec369219e108e28789c88493092433c8249076a1cac1b481831392142452085d10d7a2e348408199030202a410543b5939226dc3f487eb1dd202d43fc86d884930e94211843d076a28742e78c9106e60924635443d90d61f1c4a24423947e070409e8422876b0dac4da8a3f13e20de41da442d8676124a211c819123d0cbe1bc8946858301c423a8450830f2a74375413788ba1ac2042c181058202ac26283ba80a702140298007065e04dc0c38679033a1ee41c24187865e061c3124137865e108c0a686ab026a067409b841288471894197879909062fbc066867906d20dec50e8a89057e23ec37c86a31b9e27221f9c61715d50cbe1ef832f074a07147528679147d0cbe19783df833a0f7c355432f874a071433c891f065e0dec1f94413831a0e5c830878887e70e5c67f43c19f6e0f2435586190a2226fc58c881e810b014c003808507820d943a643c187821aac28f847d031a144428084251f6e0f3c09583f3082602b471d8eb30325104e0ce8e8110be0e121f9c19d1d021e8c1c243c1833a3a041e043dfa1360e12070c135026e0382042c6251d02272454a83a5010a290475283df038902162368e81010a24841efc48317de2e9c54580cd057e37ca042c50f0e9e3be2029c053000e02141bac19d06e9021633c8085033e0f7a042c3f30cf20634042891e87e7056c09e837b072e2eb21efcbe5147d014e28f80071d020f7c029847d0a2218643558125036e036426c865f0cb60204148811686eb1aac7db80470a2211f41c2801d06ea426a029c9c90e6e2484269833b027a0da44b783f31e72290475283931dca041464f84ff00a50fce3548b8d032602c464f8a1e87bf1f9c54a83c190ee0e1635586190a2211f428f818d0cb62a9458c4375829a06dc068851f031a115406a85010a7a10ba18fc14d036e3c6a0d7c7c920521dd20d6c45300e102160db81ac800f0da40d78679035e001c2868133063e26e40c18c7706fa2df446c89230f76290c5c6860f0dea32445108a830fc629dc19689f503e6168c042823a865b0ce4611431f800e04cc0c683970f32288418f873709062fbc46d8a8d019a0afc05581930d6a1a8c6e78a82863f001c24283a512460ea409e8a4306f62eb20d7c007075614341d28a99098e04cc1b481af137a0fac3598b8d0e4e1cf424585230d821e141e8881314f6429c46f41af8756001c54c83690266131c2868799072e28940d78523063e1cdc24190c311bd0c7e1d5800702661214493813d06762eb41d88c88835f0e5c00383ab0e7a1cfc5c68ecf032602ac46f81af0efe249c1ba8a4685ff0dec1be899884af0ee470640a789c23cca03bc3f3150d001e053800705fe19e403b837d030604cc1b4901f0f76236430786af171a1e346488e6f0dea27f451c843d01621f8c24e876b146a0f3c2cf82c31c860c3461189d48417173c7b5407784ae01dc3148e650f1a183c0e682cf0cf214344d5813306d20ce426486a4839b05443148391063d01de03b825682ab12f41e040778cf2080c271850d090a0e943f787ed039a265c0998369140217240aa860f065a3f4426084b3097212f41c284c913560f040e1817900ee41646bc820a8783020423b90f8870b18841b481330a1a12343b9872309e21df41c2866a865b17244cb81cd0406167c4d584c9091a1cb437e832d131e0dcc126829482ab324432481550b3e26bc05881851355095e7ea8485074a3c5c12b81c30fb622e433c87ef1289095e76d8f170982138c2d0807f092e08f40bd8f4b0cf2173c3f7884e814f0bfc00383ab014d05861a78351063d029e1ef86290f1a399430783c10306104c263836902c21e3203cc0730212043c03c8ed90322095c21680a6882729e409983690e890f061e089ba87bf0da435b83c10306131c271901f0ee620c4417860f14021fdc2e482550bc616ea1e0c133136220b440989ad112e11dc1e043d980fe38da1e9c6270c46172a1dac5d117160cb217fc007075612141d282ff038204f41da86291cca0f4c1be83d90c1e3b6c64886491d12165c1ef857d05e61b6c42843d986fa30821e9c485027a0e940e08c250cf223aa1dac8e906fa0f6433c8c0085ff0ed43148e6505fe060c63b8ca885ff0ed43148e6505fe0f4a1dac41311d10bfe24283a50b423b6c09e81330c1e0bfc314879718aa0ebc1da8c5918ae0dcc1a788210002))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc37f82c7049e3f121a4c05504620d221c1c561039e2b8a1a3c973068e25721b5c40d1d150da601585490eee3d947f24349806e044480042ff88620e0a167c107089d0a2e84286d706f9082e07782c683cf00bc13c843705fe39fc05d41a38abe3c2a0cbc4cd093d062652c8a6707a2293a032c88112160194479418792ea0f444b6415b98a2312c1398c60800300046304159977a09c465f4143806e23ba08fc27917750396138885681c30b645f940d7824e3e4a06ac007015602c445a408d96ee1e0a033c4371c4d018e23e80d480c3018444d806711650186031806113b1014e09783c680433b3c790400780a62fb40c3808d0ede008406b80070cee014c0c0881d0162446a046c3ab01ae067c831808c81af061c010815b000e0e9433b80d70cde130464c836a81af014c0c080070cee0da44dd8021025a056c00383a51932050c3d486a9171a064c0588a84811b001c01084d70cee2ff44dd407782a6062477b40538756014c003867b0cee00841a4820b21da1e640548511137622b45fd4021830e001c33b836908461dbc070842301ca0e7c46e802100ee01fc0f9823510ee21e426e851107b2271409a815880432374010807785162a52010c87910ee01dc51185cf004211dc2c882cf0bfd008628880770762001c0f3911b0a1e13744fb834702a229e438584d50a2213740c180210256065c35786b31cde1c5438781a30942128c320860f1cb20f3c72e84030ab2205a03bc00710f221dc88d850f0a2227dc1a383bb01020f6c23b804b023e0ddc232807701ae023208fc183023e202440243bb800e21e443b81e72236143c28884dd13ee0d1c53c870b09aa0eec1bb846500ee43b47c78181011a076405880d71eee2f3a1ddc183000e0eec37986f50dee39bc5c687150346065c251812b19ee19020f3c51109ba11f44fb85810b0629e404083db08ee012c82f842103ce18042e784b70dd20ab43a8811a81c3108c070876f1375108e1d5800701c2108c52285d10d7a2e340c186b7152a1444876911b20e60602197c08120f503961cf8007065e054421183ab10ee21e488d836905161a5454a8a8f08fa13742328e6d0bde03942a188f904aa10a2211c0e106d50cbe070836b07560da435b8a45152a0cbc28882bf076b43b40c0436b875626ea070c0070cee0382172cb6f01d230e2070c187073e2f5c68f80e10e6e2372070c0ab076a2a5426e82590b6202ac1da8a95057e039c43c887706d609645f7842301c2031c5fb8bcf17421954172826706a22fca213c18d0f11108e241807117de137428880e11d850f762d6804f07ab15bc0f886d70bad07fe05581fe876b001c1b48d70873f001c33b818707562492198c50d08450cbe0038331065d0e4613c88d286fb15bc2ec416589fa05921bdc33d20dd0d7e1d288f686bb09e438941d78796075a180c28910c90bfe21b83d485a3188c306429b82060a6a148c02b0a290a2e265800683fb230c4b041e380863bfa0ccc4710a05061e33d800680a718dc02941799dd2177c2f280b500e22e3a0b2c4f7089504a63b4829081ff0a2c06340d59c720f72046ca9d03fa061a03bc1350251008626e80d4800f059402983a5000e137401080770ede14448768181011a039c05581c3033205e41c880fe833301dc1d2808d01ce070c003805300421dbc28890ed030202ac0b284dd0b620da42848679137a060c0cc8b8d0e7a1e8453d8c1113f2031c0ec8bb282f326e41be8a9881ff2b7c7048bbe811b001c1d2805300421dbc28890ed03023e3c232836900ee05940a884dd08fa0e440468679205e1ffc4de88df03062a1c84086af02d203fc54880dd01ca061a07fc86d0936133c7828a7b019a11dc2c88186811b001c02980210ede144487681811f1e11941b4807710e626e454c8a9d03060df454190810d5e2e3473786f5011a0cb40668ed513e9039628d863321490356072877880ef05940108cb700a601dc33c88db000e14448768181057e21cc43a8ee5019a063424180e1151a04a4541846102ae43340258c7480ef00840b28cb7031a147c003847d00a60b443b780fe8043001c02980770042035417f85110cf243b452188db13720da40c0818317e10356010807702ca001c26e80530a3e19e452188db064a14441bd90ed0302382405583971819008603b800700a60084288867921da290c4dc8a210306174435e8b8d21022a0a010c0770cc6059400384dd00a6147c0a6818d036e03440bc863501aa3ed409a80210ffe21ca03bc0530602078c1d589bd148e237c1b4807683c70c040b2800708fa014c28f818d06ba2a6407fc8df0a221404212850900a61e645f78483144a033454880ab057e119c50280ff0936078a1aec007061b06341cd9061033a3f22180c165000e014c18083ab137a291c0c185d10d7a14448768b8d03024204543430189ba147c0a6818d036e235c06881790c6a03547da887b1dc50b4602983ab153104de2138136800f001c0298a9307562a5a0b2c05307564024168867905a2059402989b906d204b428c850f15050b460b283ab00a62a644de8369025a0b420b2c3ab00a6059480442cf8bc6380a0b2c3a500a6001c5fd851121da06040c6847d0a3e140416784d3025a0cec1b48c99072e0ea4257814302a605947c086a90c1e3efc5c686e706020d740c9827f0caa) (q (ReplayFast.packedGroup 6 0x2ec5fb8269086e1f145a682511d1102ee01180b70bfa16843db40b78282006c01185ff0bfa0dac6f380b71bda375c05d8bf7086e24f44b98335129e0e247fe8970828302dc00d8dd703ce17f42ff8ded004602ec5fb8141086e10346f341e7868e24f20a0c55b1d1615d46f3866d086e3fe4360867712e502ee05b85fd0f6e008a05bc0230bfa17fc00d8ded1bde080c2d18233045e3a2c5b78d811bce02dc1e180bb17ee10dc4b989710cea05044ba40bb8226024a05bc01b004617f42d1822f1b0208cc5b782030bfe37bc05b8dec812701043b180c70186369c12c80930d7502de7458de70b5202dc5fb843712e6257433d8970816f1d8c6d383dd0cc60e7c7fc843f185e044c23c406ba05e21e4420867710e9000e05b80030175006e00d85fc804b0094035401b80462d94461802303ce17fc23b8e8b08ea101c073858100360df432e86190c1e123c1dc838686fb008c2ad85a70aea15dc3368ff907720df2247cc0b04ee2dec70a8e13207a383c01280bb0a9a1a7c0f4848e880f168c461801b03ce039c011822f1d16101c1bec37d16f5101e1dc85ff03ce11d42c0865d0cc2183c288838792ba256c4af806f03f90df660582771c2a40f46c68025210a1a6c05d41e7870e079c20685fe85170a2c59e8b87171211cc5c08b630b5215341be8765091d0e1e0118e8b03cf006c134840703ce0ef4249829d110e0e1c112849c841b228c45286751141079e0f3859f00463a2c203801b04d2127c7458485053e126c106449f893e2cf45c38b7b17020ee421b88b4893f12841dc8257053a12720f3c4070046006c13481e70bfd0a66242829f00e2128a0f3c55b039e0a64038849f07ea10340f38485053e0834251c0f517c6302c10783b9054617c459c41e783ce0ee444441e79816384c0f38e0e8943226c45a82252079127e2ad8e8b0b4e15dc106849b093a08941dc889a893b363481e820f1139126e07a8be31816083c3c342998ab610fc2388e8b0b4e15dc106828b110e089414c420d967a2e1c5b18b7b170208341dc843713b5101e2d08406892f2cf407c80b8880f006c1348407077a124c448888f0cea3b5c449449385461212145c0f5183e30741458be2890b119459e80eb1681101e00d80230b463a2c14c83b90b0225744ad888912ca18ec330851103fa0f4420380f5182d0a666058b7b207a03d44454269853209a2239d0fd1679119607780f51731095e1d88256803717f400d8b650045015e045808f09c6015a00dc5fd0036008c3b18023008217fc0838ee1045e0ad200dc023008241b400d844f8186026c15a44298452083c6cc438796c607ee1068b7a83df08946c6415796d62e245b182c50dc61b7c36a8e8721c102765c48b7b16c607bc5ba401b8046010421480c70186027400980190036026c21e82030046073c125815703f60e1c22781c3185d113e444844f03862d4a229c0ef16a5113e11290ac887b10f45c282251c2110f6114822716f510a6011804120da030c009809b085217f415b824b070e1e1c10f4429804608bc2fe43a396d62e1c04c8b40843f2dec61e8e130f7a36e20afcdc3170a38bc3de8c448047008c0af827d008609f41c7802382be34f40118b6f043e375a0afc02304fa057c21483a31a3a10b61068d5a874708641d144298bfa0d242ff442188422d741148d6a8843087410d8b8482bf008c0af8b5d044a356a0afc023043608645bd4043821e3392011c5ff04fa057c0118b6f006e1e3c04f80428047008c2ff438f806e1082062c38f1b25008e0af878f04fa027c0118b89006e010e08880c28047057c13e8023022604445a9402382be1e3c13e809f018a09640618023006e010c5ae8b87069616a42a78682818b0604062803708472d741398b86880715ac31f83b90b0a1ab416244019b2a071c36486e1058a0ee46c643db8b521a0a1ecc3cb176d0da61fe836882bf17f413e815f0bfd0f1e7168d6d01f600a403583f507f60fe471443bb81f603bc621420b820a333a065c105078501a60f180cb00d1057e0af820b00d2112a1cfc56f0e8e3f9a034c44f030209cc034428b8b520a2a105c04f03c609640658d3d1bde00a41a586c703be3f7a065c25907760e7c1e38c491ade082c01480cb06950f1e84286d303be1b2436f8167041630ca1ddce311ada4214014870506950e7e12c839f1ace35bc2a685a9210a1004369439f84b21e3c014834b0d8e1b240ef86e1210a0e3c1518e2282bf057c0f1842d089601363c7809f087a359c6198d5b00560132169c4291a39057e12c815f0776078c3c7809f07b6078c04f82d31bce375c1ec80c3007e0bc464542d3873e0f1c14e842282bf1e3c0af829f1a39057e12c81e30f1e00a41a586c90dc20b4c2018d8080d32c34063404d809a03bc1dc82cb0dc61a44034815f0d9631b2227c0c702263442225c98d19c910f60c082731c260bc43658cac885b041c06344299b0209cc6cd43bb9b0234746cd8c350776059a211cc41187230fc0e380cb071d10867c4878e88070e3c1518d9287b734f46b38d5b186603bc015820b009a1b8c348806902be31b465f803f0226030a1ecc113185a0f1c672439f805238a47078de71882153c1dc839e878f071c1ddc6c90dc2082a1cfc0ef04850b4e14f878e832315540e9805515420a7c01b819105a50b1e0758f34849f) (ReplayFast.packedGroup 6 0x81e11b802280df006c00380230406081c1198041018e096414280cf1f16008c06382850b4616842cd82b50bf201042c0801b000e197430780c30cc20064288813f1cd61874304866f0ae21cbc2f783bb116e22cc0378624819f033c5b74207871e081a10bc3f31bd1081e11a8022838f153c2fc81e317122e041ed81c68283050467240ef88462dba043c1c71701008e01183d50c0603bc14c80ef07aa17f410b8023080e023c04384df1ec6114c13e40ef87aa17f410b8207093e006c00387fb01de177c2f28b4c81df17f42e980ee87ab085c10383d5089d101e1de84e308a6101a227c217040e006c00385ff1186055a14cc1150785055e2cf858102ad085e14c85fd0bda085a1cdc03b208901466f68d811bd6375c61c854500a10e3e1c7827c8533081c14c85ed04210a6601185ff082a14f410bc2070423230c28140238422008c24f849a81df197430c8603000e15444ef905f08ea04cc4ec89db22222772015cded16de37ac6f380298a8a0ff40158b088047008c30182110ba6081c24f801b000e1974307802920be230c23a89d90ff6140c4f189db13ba0c3c24489de805308440118207042e2d8c6cc802901de228c31f8d8c81df360407780f5186a2f8c04d8041018500a66c0801b000e1e3c01480ef054e30d210bc02310160e6c10380230532006c24f8217041a19741de905d092609a21cdc01b093e081c10884b3042d0cde74b81c8853337b45b78deb0a8a013c6eb863f1789085e00389e10ff6226c281830f13b6204c4ef42118bfa008e1088207042e008c2fc8d970036001c5b18d8101f612740144211840e008c5b18d81042e17e46cb80fb042100a66c08d9b05a600a468e42118ae617e424f865d1e56169c14c88c3042241741cd429991421e2c1068599113d085e46185ff0b02081c00d80070532167c0abc15708ea085a14cc023040e084428180930cba14f426086311b1a416472f83368047081c011829907ab12743c789a90036001c3fd84968533008c2cf8581040e006c00385ff053211d446182168533008c10388c302ad085e4ec89db13ba197430c860f00de277a0abcee90cba18642a840238046085c2ad820702ae0a642fc88c30737006c003839b0b8a139c4ed4299840e17fc23b85751186024e33685028047008c10b82070036001c04985f902ae0f7444d879b0419055e3db82168127024c01182170ab6081c24f801b000e055c1348299077a0a8c232838d04190a663fd8503113614f42cc829882af085c58a82850082113a049c023042e081c00d8007170e2dec04985f90172055c134847307ba15f444d824f077a0a8c5a041578036001c0208b1504b20a14067c2c50dbe3a1c7c583a281272e242b7809304d211cc87580cf16820c241518b7e81272c5412c828502ad008e0498217004617e43db80f1904e09a2011cded040e006c00385ff01e22fdc01188c313b503c608387630569024e5b78217040e024c1ea83bd0bf237a45b782af187203c42f6820c87ab17e43db82128127013c6f68def0b52165c6f2809304d22fdc1518c3901d2083433183d480d309f403485fe8ba337b42a78def0bfe041c0648c3904b21a247f145978b5219a41ea439b893e006c00389e10ff6140c79589db0c5e169c2cc847713ba117c716402980523bf210bc207118608463c7849f0036001c3fd85031e5617c44ed862f0b4e16644ee8211113611dc21642118a06001c34a839b130d015e32186451c9a015a107c2170422083c5c241ef9b0207bc5b1442d854a17fa103c207085a165c5b18d811b1a089c5b28d988b2f10b40f78d80885b081c2cb81fa8427006c0038ded16de37a45fb80f7086a22d20fdc213041e07ea109cb6f0426375a103c2071b02347410c8d8c840f081c2168d3c840f081c1028dd6804b013c01245978076411432e458397c6302c1098b3c8afb2e1c21a8b3c8ae3297452c867514b5157e2f38b4c8ab322f445f867511751546264800713be27844ed8813113514f63368f2b0ae914be221864f09be023a295c20913fe3632104c52b0412399c6ad452b96ba081c5bd45238d8a442228cc59709c62e8a028c63f00a1145e16c82f1192d14567328a01011d141e1a0835f067e2452281ca11167113f62738e2d09fa307227fc4590ce611e227ec4331c51139e83384350862305a26cc0410ec6031c0618da704b2026c2d5868b1871126e2f485ef0bc6126a26ac1c119c9126e0388b4c892f15cc2d084970935132e0138b6e85cb0b945fb44a5860e37321f9c0f11871006e32e849f00360fcc25244c99fd624ea24dc49b0cb9131613e8111047112f63eb86790f81129600d85ed094912ce20383bc894b230c251cff90943128433d8679130512864bf86771301127e0e781d30f1d12762b987b71dc209a4008849689371e3c6358706892f074c2db8b4c87130e24061448f87fa256a229c1cf0bde01c42f183bd054a09a482e86490c96165c7664407854a1e3a1eec1e7092d0e2601b8234870f0e1c10282111ad50e1e68e821d1b310df66878ccf1e6a30b21b5ce2718823cd46ca4347982e03ac62043358c7e39ca128cfc70779079e07d80f51831050e1dd8b8301e62d020a0c453185902ee0a1823c816f00ec8064023886e10d46f3836b1bd1006e011801b016e37b42ff85fd0b420dac6f3858f039e))) (q (ReplayFast.packedGroup 6 0x15dc0e8878f045e156c03682c108ee00ac2d3406d8bfa008c3c7822f00da41945ee824a80db1e3c0208f8b0bfa008c3c7822f008217fc1a485770036001c0e8818b056e01b40a081c3073a442c125406d917622fc01580358cea22f2015c6610b762d32012c71d08860802011c0230406006c00380251b3636040158637006a01b46cc8237010e09a45f1894904f230d40378686810f36642a2823704760ef41e18d8d1b02080c0434035805618dc0128d9b1b02006c0038023040600d413e8be304f201b46cc806f07221a1c6cb8c35199e06ac062406f8a8a01ba036c02b0b42008a015c0251b36360400d80070046080c036802b04d209f45f18279012a36642a28d8d129218fc61a868700df1b8c370869d0e92162c2c283f500de3f1204acd9b1b022f8c13c827d0036001c101823316c603d416686e10e920144777843700de365c2068d94810f043c1588d7d012a098415784031b3900ae03680251b36006c00380230406021c01586030bfa044411b82b1077a0abc04acd811afa098461a867f013100ae0128d810046080c1198d1d05a60ef401581e30801021e0128b6300da366c6c08023040608d41e183bd010e044c08285ff186a1ef41528d7c810f008c02080251b36360410182b11afa1ef47c58c3480db00946c08d9b0036001c011806d006a09a413e8be3046636642fe8d8d054e18fc61a80eb117a31f40378a5a806b00946cd8d810036001c0118203006a36642a282070ec635f413085ab060500d60368037004a366c6c0801b000e008c10182330b36168c68e82d30a9e021c073824307c600d46ca4087804601b4119838e80db008c11d802516c6366c6c0801b000e008c101806d04fa2f8c07a82790b460b34370874900a201be21b8e8b1b2901b6011802516c608d4020806d0136082c061406d804a366c6c08023040630d43de87631af901462e185270b8d010e24282e4806309644c8402f826631b2015c42d0f1d00a6267843a804b230c00d8023040600c4134827d0086039c63e80290c6e16843b685fd1d16009408a810b19ca01b40158e2f188e31bc714402b84f20df2012c0e700560a9c01240298086039c018827d0036001c0118203005208cc301811502163f34037806d06fa001c13b8279016202e471740298046014411d40258052001c043836b059a00bc37186e10d221a6404e802507fa38bc04a8c44813b2e141638b40810f11cc13c80b11c5e162471440299836307459e8029182d01a6340806880a3008c018804318fa09f474580f10bf20b04028826908ea0294073801b000e080c16586e30daa02b40c082030cba17747b08a711cd602740279085010e38c2056c06908e609e48428e3080d32cf48428c1e80a309f400d8007093e37b46eb8bf71bce10dc2b8865d061e419473584a51451010e0188023008601440344067800e22ec4408625025e3952028c27d0406019c76d85650bfa09a415385b70036001c24f806d00a23b343c980ad106d01467328f1700a1019e2fe82690c060a9c033406d983630745cc8fab0a8a01b2033c27d0036001c7e6806f00ce0d1c03a80eb015a311461e80b98c7e296a03acc1b17323eac6374067916a22f481e863f1c5e019c60d406f9bda375c6f58bf7066a379a034c043053101460e282690bfa16dc301801b000e127c23c83810abd010e01880230b42168c13e823300a2077402185f90036001c1018e8b08f210fc034828b117622f445a8675207a22fc832837a80d337b45b780691bdd010e13e801b000e084c1ee865d02ba010a028c023006209f411985a30036080c0c080510bf2035423c8c1d167a307c21f80698b520e7a028c27d0466006c003821307ba3a64021c4fd116900c600d80070046080c02880e718fa01bc12c8031050a3a2c0218603059e0444015815f066e3cd45a040438046014463e806f00623a2c142825901ce006c00382030466010c2fc8069020a339416686e30dc21b543a480751a22013c043cfdb03e101d65c38b6b170202e42d5854d08621702034c05100de00c414280230b42010c2fc823318fa3a2c12c80e70036001c101865d0cc214447358069043e0b3437186df0daa3a1c1d1804f03e207b42928529060e0c0c70040699bda2dbc61c8da71bd2379c3aa87010521010e2ff8107056900c6028802300ea01440378259004631f4073801b000e080c1fc80310206041c06782cd0dc639e473e8691010e013c1e381671ad20a446b3403180a201bc0118c7d07f21e3c05f80bd04b2039c00d8007093e080c507806900fe044408785ff0b6e010c16686e31cf2164c1018e03027a00c41a58cbe80d331f41fc80e70036001c10180690bf2033c16686e31cf21a44043804f078e059c6198d691ace10c41274087810e2d72067cded1a7a2dbc6f48de707f60bfa034c5ff019e01a45c381c716b9033e69e85d116dd01be5898051004601bc03ac4c50c0501be028878f15da027c24f80230b26166c46080cf00ea060410180ef00d201ba067c5b70a860a9432e85dd1b1501be22585fe80a3006c0038023040601bc10383bb04b20a140678fbd00a20b1437186df0daa3a1c1ea8755188e31147f8856d000a07c21eacdc30aa630da067c0410036001c7c58041019e0f5419bc33702bd0f566f684d90ada37aa1ddc06f1626081a14cc23b0045) (q (ReplayFast.packedGroup 6 0x6c2e685af03a6140c76685f70bea0a942f785e9171e01b432384f9095e138c2648ef70382001c7e98d0c80d3006c02485f5012a173c0c085f704c617bc05e8fd28093006c024807b00d102e661c80ed1bd101ee0e980ef0ce20f3415183d880eb2fdc0798c1880d301a400d80490b66074c05c85610c0201ec07382c108ee3a2c46180eb040601d40f88f3d1d9a00ec78b80c3193207040af40758036012403480b900f6039c3008287118603ac10184771d1606040ee81110216057403a41dd8036012403480b900f6039c46180eb04061d8c0ee40eb850e15840c084ed03ca00ec0fd80eb099106ce1e1838b037d057e5de8b531a1e333c3478d0a80f702e4024801b00f601a41438561047600ec74641598ae21b0433b8679150501d65f18075182d01ee6d080690172012400d82870ac2079401d81fb00f502e603482370171030e25784bf0186191a084c15909a902e66d080b8817f113405240b980d20254300801b0b9e060402485030e9a02e4073847508ee02fc2648007066203ac4ed89e113b2277c4ee805f0162133c38640eb800e08244ed40bf8b66074c2e682c11d9a180423a810705720d5c16888f90afe12ac25884b70c8e194c1ac40b980d2025403dc5030e9a1542034c049003601ec871806901ce230c3b18b61040616840ee4069803601ec024828721c601a40f7820a80d3006c024807b050e17ec15880b9074a438c0f38181017e080c03481e31ff502fe0f7820c8173438c2fd81e716c216840a1408781f203ac621407b918601ec0d98049010e006c2d981d30aaa17ec2288ecd0b1e150c2d0809d171e0b4427c80bf003616cc0e98a010ca202e408481c106ae06d205fc01b0b66074c28a407b8366006c02481d30b7a01ac2fd85cf0822060405f85930b4623e4564815f00f6084c251815d000e2fec60b8c0b0ae206241e88b3f0c762942109c01b040b173c762415f83a6006c03588f91592173c0c08213094605740038c19182e15c42ac846d031102fe00d85cf030206cc281815f017e05745fb8be3040a2f5210bceeb07e2169a0afc5030036173c024815f0427027c4e6420f95e22c7c1388abe836706cc2958da1010d082e0c0801b010e0e942fd85a1018e079c034888701622272043c59f003617ec2d0874d017a276c043906b13be28344ec41e78416083c6f481e71705083e07b80f916dd06ce46181b284172fdc0f38b3c836714ac11a850280df173c06381b2809301bc00d820b003601bc02490390401022e2d0859f0115082e01d81f083f7083c0fd8d80841302c40344207803608062e78f9483ff379c2198de883f7083c2148b628093230c02441ef83f607ba0f8c5cf1621078e46886390cea07fa0b3c3dd16de2fdc07b8de881c70a3c0634049803601bc0e7816700920b040774049803601bc0b382b5039e173c3368181141201c407181c30091059e037801b056a059c07381c7040601040ee8233021618020eec5cf0302128c0ae800700d32fdc0348be28083173c020842a838f006c2e781810ac213b40f28503007605742c14167803601bc15a81670b9e060415981c70466077430041c78566006c03782b50b9e06040e381dd835601220e3c01b036206ce2e78181094605740038bf7167a079c2ac41b18082445a0b3c01b09da140c0afc5cf0302128c0ae800717ee0af42ac415d8946055e00380b10ae1050e2ac80070945032e088860080df032c3ca806f056a040c11a4141949e117453040f1820a2be2065c06f0f2a0ad404d8388818715fc5c7406f81861e5403780cb056903be504866c819f173c00d40c38186006a062c55d2105030e0568794817f043c05cccab197d021e28180bd0b3e27844ed846913b101be00d82b5010e0a4c05c82c101ba041c30085550b92173c0c082631fa602f4774806f21e102f600384c88173021c149801b015b173c063409d90b2197a04ac3871b023ec46f5408780360ad42e781811e9e026c04381031399021e1048ab31a3901be3fe867b100101b65c7865e807b01b44f5874d08d611844f389ef07da43e426f803d0ef501b633c887080cf31742df404d887a37ac6eb822b16dd00d62108d3d16de088c6f5401b9186006a013c2a90779008e5b78c391bae379c6f5863f004d006e00d802305560a84134878f008217747278b108057050c10b8b6e8037008c2fe85ff005609a413e855b053e019c0c5801b08ee008c13e822f0aee156c2d3826903a200d200dc02304d209f4117829f0aee006c00381d100da010c026406d845e105401d8f58809b156401ac06d0e0d00ae01585ff006a041c08980230bfa0d240f1806f0bba1d8c04f829d03623df410181810d9603bc787804d09a901be01185fd0036001c2ff8f2b0aee00d423b85a702ae00ac3b18113069201bc0d9817f09aa32fc10d8b5280df00ac01181d10bfa17fc7958577006a11dc2d382c104962c2c036c24d169900d601a802b004617f47958067853e062c0e8829d0be100d6015809f004617f42ff834908b6006c01a85a30cba1984061860f09ee144423c803f053e116445381c50282019a01ac5fd1e5600ac011801b000e17f42ff829f0316027c1a4857703a2031c5ee80c3049a092c01f862d0a86120401a8141038a070c0a8851f08122a8c2d34035917622fc32e8613006900ae01185fd0bfe) (ReplayFast.packedGroup 6 0x2b2015c043001200ac300845b0316008c31b8013007a074400d85cd0b9e1724100874d03023b3401a87950c4a2f6c7e888a1053a02f443f81311d3d00ae0118009002600f400d8579055617dc2f680c300560ef47f480350b5e042a011c009002600f40e8801b004608b402d818b00ba01b41e980c680db3c5c73280ba80bb006c01e81d100260024011805b031607dc11687950b66012202dc649045a07d40e885f70542030c2b187951e2e39940444023803600f40e88013001207dc0118601031617342e483c1012a284c25584df20d613fa011c03d03ee074400d85f705420aac06185af03590026009803d03a2006c2bb8555004617d42fd818b00ba00242d3806d01e600ac27681911542105c20582b7062e0c642e788f90302120457984c28013006c2fa818b0046155401e8577002607442cf800900aa023c550808b0f1a00ec01b87950b660a742a1860b10b5002600d85fb0056017400d85f50316008c01e801303a2173c2e4811d0302216404e84f900121e347ca81c507520422004c03d03a2006c2fa818b0aaa172404e84f90b9e0604011811d00ba004c125800900b6072450081f1053a07140da810881073ffc3ca405d807a406400d8023007a004c2fa818b1e4e15542bb85c903a223e424080830b4e2b242fd805d0496002400a805b07fe13841df8413037d020e0e88f25013a017412584f500b614640d94023802600f40e8801b0462008c2fa85fb0b42062c015806d81de050a011c03d046208bc009801b077a0a741c687950bf616842d1802b0b9e068c0c0807b04c6008c01783fb119219d4462402f81062dba011c8c70d9e233a009c06d141e006c01180cf09da00f40e880cb00261804088803501de0842009c06d141e033c011803d03a2006c2bb802f0ede092c3368009002618ac2e580c8805f032c00d8555004601b410b85fb007a15dc50780cf09da074410888c30b9e23e40c08ac903b234f46b78c331ad20aec22084a315fa00bc52f40cb80da283c00d803d03a203bc036801b0046033c276803d02a6180423b8111034600d40af85cf0e9a060426480cb000e38ac03d89e50cd20a7470f415f819e01b4140860082a7283c00d8023019e00f408ec57703a2173c2e48b8f11f22c2c6c3824a812b2e3c5e6406d80da00f415085ed003617d401180cf09da173c4618181012a140a036c03d05560a8400d85f50af216bc5078023019e13b40e885cd0b9e230c509806d030212bc27184f9036a059a04ac0950069033e0a9818b007a074400d80ef019d032e264800713b627641e889de817b00d406580bd03a60ec458240cf9186054c0c58023007a033c08e860103ce1e5414e847503ce1e54052818117b62b04107815f0a0605740f1415f803616cc01e81d10e9a192450086530a02063409e815e83cf3e5400d41e58b92012208ec0cf0302230c0a9818b004600f40e8801b0aee17ec08d811d15de2a843ca820f158215542d9862d0a8607942d38081082e102c75581c083cb16cc42c8d8683c72fdc10e8bd483931e540c081e51cf6002401d824b009a025a0a9c023007a006c2fb811b05422d643ca40cb899630e205ece23187e0da45bf4023817a00f401181530462032a0a9c01b0046054c79e823c82a7008c06780bd141e080c073803d03a2006c2bb822f0aaa16842d185fb11860fe408a85b30e62150c14e8ac901d6054c7158c411c4a379c70f8441059619a436f87330bb504560c0803d0aee0fe408a807a82830504234845f1495045601e81d1003603bc47c8ac902a603ae00384a081072dac12d8b5c80f7359c0758de68047033c05e8a0f007a006c4618023045a08c40418601022a2f0c617801b03023d3c2d9803d00f607dc0c4c01b0b9a00f40e8854300922b240e44023803602f406788c30302283c10180e7023617ec23b823d1d16008c04b807b031107260a9815d182d062600d85b31d1600f40e881f7053a0e0c024825702a638ac7138e0f1c3e18fc069c66914dd025e01180d30392025c31f83b9160a074a0a9c18902a60776529867514a1074e2a4858b0b0a0ff42b58b888393072460b40979c2a302c04b8db8839338ac04b8dbe838f391c0e041ad9efe01b205ec03d0542006c2fa81ad017a08f20d6c01b007a17dc15085cf03023cf47a7822d0235059e0e08af882bf070426a8c57076e1ed2024cb8f0c9100f601e85ed009103ce03a8415008502e607987cc810f137c1f7407580ea021c05c40d39b86097c60d403d918600f2034c9d913d219e44f3403d8036173c0248069054e006c01e815f05361e5201ec181009217bc03885e9003616bc01e80d30217073c0b340d38036060401e80490bea07ec03482af0bee042c07380d302b23a6469981ad038e0ec4165815d0dc62f8c60d8b3d0daa07220e3c1ff17ed06b67108c150866387a0a9c15907a229fc0c4403d803601242fa81fb0bde01a415385f70f2a098c11c85031fa600f40788fe880d3006c2e78069003601242d785f7018617a40e7815302cf2e3c50c415380d2006c0a9815f807641220a9c069003601240e385f50475042e00d814301c6059a034c01b009217d411b806881e7001c41f40ed82a64362075c25b1b7d030e1e583cd035901d603a8b98817b006c2e781810f2a031c04ac10f15f101a6024801b0bea025403485ef00e2)))) (q (q (ReplayFast.packedGroup 6 0x63487687590a02046439e842501562e343788157025612541e78e3b14b5020e04183750f220312041c143205e210c18f407580da01d404181930cea001c4098a6880eb020c03a819302ce1e640368007107a20ec010811917de14844a280cd14be025c4ef41678106204c0c94097857a37ca041c67500da001c52d89c9098e01d40c9806d004214240038835106e1e645f78521128a04640668a5502ce276a03ac06d032601d400380831e1a1cec0b4846d0042204c5f78483019a062a03ac1931392039c036800700ea025c099873d1caa2e343078157192204620c9c02100da064c0cd80070e6e189426381330f32148408c88b701620db40d44193833601b43318193176a0664312419b80da001c0c988b4833304cc41641938e6e00820c8cc910301062e0038a5f13923c1c5264189863e22fa0a9c455117d038e8888b2107d1037600f83c9189d01ee0a681b701a2147c071902901b901b64c280208057189c7644021804201ec46181c506dd008603d800711860714010802b09a604b40c4802718aa04f4288814302a63c843548b8d21da055c08c402b8042001c461811c8043230c03d8189031606441ef812d09a6001c0e2813d00da3244307802b1026437c51680210e7d00ae00389c9145200ac7494191800e071445787930f222d3c52b418b80f6001c46187ab1102031448888131219062603d88c3038a3a920b3c46701560af45024165827a2d220abc36d14f901ee68f8007118605940c484d3025a01ec01381531e421aa45c681670a2243b408c836d02ae064a0b3c50909a63c84767873f1df21aa45c68147025a001c5fd8e930a6e05643078433192242740c9407b918606242698509000e0dd40c58f211d9e1cfc77c8191107a272441d807b0b0e43140b38a5e832314242698f211d9e1cfc77c86a9171a1a9c1948147025a144c003847b1d2614dc3078c91218a04641b68193016229743e1862107ed062e461816503120dd40968007104a208c5168a29105a289c862860f1caa117c0b38a2a8313230c00387ab0f5a047402d8b4f12222434416890b218a183c72a845f121e059e06d83f103322e3a0b2c8c319cd058e1b6800882bf167c82f4153946619d4518411d922a19d448b41158406141a067c279019d042e19e89c2804f4354013410985d6145a081c4e1065d03f613c876681ef13ec0b2403d918600f2079c54103ad03c658c86aa81df03dc3a040e382a206ba06ec7c906b5034e1798852819f09ac1ae40cb800e1392063c367065903160ce838481870dcc53a40bd9e9a232a05dc5a50a4502de32a85cd0b922bea056c94f129a03f44a8409d88d222ca04bc8b50f42292204aca650cea298a049c7cf000e2102046ca2f000e2552044c935000e269a024c2790091021e4d180071265020e2638fee80f741e44e4407588de11b4524406f83060232036c0c715020602034cb7110190176394872d0e321ae421c84ef0335016e09586ab0f69016626b812d0686111202ac72b112101060c18145008101366ef899317e9012613f8d3e80872adc1328ae68083133420c812f02c500f64d08007126100d644a8007110900be4ce8007125900ae1948a28804f270c4834025964a1c44561402396a22f1c5dd401b828a060c286812f1d7a3bd2009c12f1f463bd2004c013007a002400d829f004a1e5401b809b02063cfa009c03d0012004c156802b20ca006c01384ed053e008c01785030b9e06040ec8d3d057a03c40a1402f807a00ac00d8013004e13b4004829f0046173c0c080c7020a03640bf81668057006c009802709da00f400482a9053e008c156805903a21c84125852d0a7215ec01a85f101261d342e79017030200bc0438068804f002401e829f0f2a00961038013801200f400d829f002600941168795006e445a012c009007a0ab41548023004a004c0fb829f03a2006c013823d0aaa17ec22885f100dd009e101803d045e006c2b08009007a074433885cf0b9206c4035814302b206042a18383015e18147898beb1836305c60f8fab039616b41e2402590fa006c01e81d103ee08bc0f2801103e1008e01e80270011004e01e8009053e008c06e80710552074400d80130be2158482a4013807a002414f8023004e037403881f705520ab400d85cf0b920604009823d0c02010474c8477021a0e9c0c44013807a0024013829f00260374038801b0b9e07cc1568b010b4604543ca4023820608b43ca4013807a002406e807103ee074400d85a103c9002600d805b003600f40e880130046002402180250b9e00ac0c0850302b20af40578bf6808700ac0a140098026006c056803d0012009402440098036016c01280230012004c0218ed7009a0832024c08316b2006a012c03d0046002400981d10036009411685cf0056060402483bd0286056405780c7077a01d45ed89b317ee17dc7d582bf01a6307a024c5cf053a031c3ca4025807a008c004801303a2006c2e780250056050c0638042805717b40c580ee804b0094071823c804b17242e78043030207dc101823d04a20ef40c58601053a0e0c2078096804700f40098009004600ac02a8049004a2e52024c01b007a004c004802300562d6402e818b0f2a16cc0e880c500923b34297405d80aa0a8454f871d172a02dc3ca402f805e2ffc1fe807a8057006c015805b8026) (q (ReplayFast.packedGroup 6 0x6be15a834f0571031e003800f02aa25ec37986a7018e065c49f81cb11c506b626f859f08ee057c2c885cd0b9207ca076c0ed035d037e06f81ac84db23d46fa826d18050966003867912e906865e081fc82cf09640b3406384b2018a0c0c1a103010a0612c89cc84fb09644e3427784b2219a135c2591a2509a6403818084cf0a540c0426384b21d4212bc2590855094612c8afc8187030c0c0424f84b21fd2126c259217d092e12c884a8483096441c423784b216c2060c259018108ce12c88c0846309641ca422d84b2423a115c2591319088e12c8706843f09642b3421d84b2090210dc2591415085e12c8a06842709647a4420d84b2415a105c2591f21082612c8f08840f09647ca420384b23d2a100c2591d8d07fe12c856883f7096436541f784b21a5a0fac2890301062612681808193096406440b986ce23ea024c81b009202e209cca9f0271029e0c48d291a6e0b7469540118022029a05bc011016d07ce0088a1283e300445a641ef802227420f3c01114e503c600880f083cb004442741e380223b320edc011101d075e00887f883ab004421341d3802217c20e8c01111f1072e00889448393004487841bf802214d20dcc011073106d600890d08367004470141b1802216720d7c0111db106b60088b8e835300442a141a3869e0d3458d4139849617f2023c139027a011c72c419d91e20c9c19c833f120504064cf8007125d012e7238ee51f7d00ce025810105e200ca080cd0705fa32f204ac19d020202520cecc5318aa0b64625404b8096318a0cdc34106be278a0cac19510c62bfa0cac2d905e62cb20c9c1951561059e2f0801700520bd41798e350326059c63341998332304c1738c0483330b641798c08832b097c57441939c6a0b5463f8c85001a0bcc8248c64831712a46144189831236f416c8db683130bcc1738db282d32ad457282711605034e13385e10caa005c06982f510a9059e12f8b9c82af1c6c0a9826104da1fc208fc11f19c503ce1748d06819f03cc0a982db019e31ea0a9c94317cd03ce392826104da0b6c5f940e5991209e45d240dd81ca1c6a062c71b01ba0b6c06240bd817a03cc6fe82e91c3903ce05e82f505b6382a072c0dd05ba37d4613825f1b9103766e88c0704be36d2062c725190502f66598c9b05ba329a05ccd75103609c46f84093964637441388c06811708fc50182f5105101d61398ad280e3401455e406b95ce1c4455640698fca2ccc4eb80e518260b9c5e940599aa235dc16e8d5e805722ac5b94029962e2c7200ec01100562e3a00bc0bd1eae351a007c059118601d441180711086005c0e781d50f7e00843ef8149001e20ec2638133003a211c75b837709d60b8c730401d8f7e04cc01087df143620d2007c00f118601643df801700421f7c03a882300e2210c0e781d50c321e040358069108d003e46180590f7e005c01087df00ea208c0388843003a003c0e881d50272016c0e0802918a60c2c6264075918601640388843002e073c00e800f03aa1f243d584d30f7e04e402d80210a121f7c0e08cf518a6312c1b282d90f6501c64618059002e19d41d5884680d7270409583eb06ca1afa02cc0170cf619e400387d50e561f42014c8c30f561efc0148059108500a646187bf003a003c09c87ab0b6a1aac41d4017918602e2008c071079a14fc2a08533002e076c2f9867120ca0ddc76b80930022001c0108825106e20cc3f0801f829200a2008c0110fa619ec3e04017918601ac008c3cb00e241fc00b80930022005c03880b51092001c3eb40118cf2004400b87e100421f02008c01109a6005c1e486790f263edc41e88371e1a01d43e04011802e00443d680070f4d005e00880f3037e0efa008c01f0022005c06e87db02ea022c7e8401f803e0ecc0dc8093004212f200fc1c3034201c428d9029002214fc00f853306e20b5474680dd018a002209bc1471e4504d652c800712e104be4c380071251018e03184a282332b14803404b80963152084c7690fb9040e234897481bf165485e40c5992a042417682d718d100ae26f802a814f272c75a4097899a123204accbb05b632f2041c0150f49018e031800880eb1cfc767873d171a1cec7378183025e05143c190b7032901b687a8e5b0a15018e1b6818080970bcc625402180ea0c340c68083004201d426e8063009601b428f800714de13442888a7121da109408c80ab14ba3c3439e8b8d0de2055c09583a11c75020e03a804b00da0084003809700e20c34041407587560254025806d000e01d204ac04b00da0084003809502a617ac5aa40958756001c010806d0096018c05384d114d622fc04a8dd30c22410465b87230b1a033451981690ee2187c2c08a5d1e0a04dc1f3810314a5029e53788d71179025e18681528107211c0c44063809601b400380631d0221244238b4f00eb29ac4098a5c80c70084025806d000e3a0439b88be809701b4010851f000e198c33a80750a22137404180e7012e012c8768063023216c40ac80ab08da031423880a717b2076428140c58cc601d4010806d0096001c33a851121da04641b6800902b213742d8851f0106039c031847d031a140404a80a517de033406f8df31152367a025c02100ea144404b804b029a3edc35583c9026a104a04bc007004201b4331867500ea020c26e847d0a22147c284911303ba) (ReplayFast.packedGroup 6 0x8e12586550e3601c407280990aca073c01180f10b720722011c24b0caa084c38d807101ca026401d821d039e02cc01186570a0216e406f8143022e02fc09040f18cae1402072cabb10ba2cda059c24b0caa039410e8203039e070405981e5094502ce003802114b2244c05880b281cb195412582030e3603c425684e309ba0dc41a78eb5094603ac807813301ca329a078c24b0caa1c6c04c83710406084c01d817b029a12ec8488175114e195c0e1907f16d103be11d80e9854217f2073c60301ee17f2059c12d1749026632a8098814f04cc807409984960d5438d4067821e034a02cc33d065600b2028ca2f129626547ec86b30e4e063c516402d945e00844a5402b917600844444005800e0cf419d88e48007000c16e802d16e604f401580051d4a04940134005838a2dcc09e802d00060b74015818d14e214442318005032a2cac0c68f790132036c772802680570704663400584022dca001c02d000600140159123021e32ea015c0590056019c0138005000600b450b8b7300520d3c18d8cbb053e071c430402b800a00b45b98051005502660c5864880cf00b40028b7300a305c465d404f822a066a002c02d000a000c5b98a1700ce0144027405986e2285a027c05916b61f9407d8225142e00a408d829f054e34646ab804f1fbe0d3c0ef8d4d0dbe0eb41654067805a001402c8b5b0fca03ec11280031ab22dcc0079123033a00a459185b300ce353c7a380f11675019e21980ef047a2272002c02d16b600146188a1716e6000c028819d01d2019c5ad87e5164608942fd823d0c9237ec4514067942e2dcc0018051005a2c8c0018a17032a2dcc0288b1d06aa196423a8b6880a30c040948f9a800b000c00289cf020e0822002c02d16b61f941128003000a285c0ce829f1a3208d41a78d4d06360c244e980b11271001601489cf04ad000e50b8003033a07d405387e516e600b464e8d550302001419c822516b6019c16480e700a1019e36f8e8701323ef46184005942e07d405387e51ab232746aa854b000a346464e8d5500ce1d5c0f48e870dca02641628c31075a0aa46a64005993a35542d580670eae07a40ef8e870dca09141628005064a07b2033cc9d1c923552028c1d71975000e64e8547005a32746aa81811ab22dcc3f280031aae01446a98067016607a437282c901ce03d465d81d716b502ce2d48d590a962dcc2e080fd086a353c0f0805880cf0ee43f24051993a35542d4854b00ce12d2001c02d000635646a9863d0fca089c0c0864907722b5c4f140038fca00b464e8d55030235645b983b90c7617e402c843501f201443ae875f03d21cd474186e50cfa000c1668021044a32ec7fa8b5a805b08140ce81b1193a1bbc16c82f316e63754016854f030208647e786cd1d06043414782430356001c0598c3a851f03d467d81d716f106ae2a782191f9e1b34741802d0302090c00383ad000633ec70284350356381a086c54f04323f3c3668e83005a039c1218007000602cc67d843518760434703420585e60b640d88a17193a1bbc3f281f5014e086410285ab0a9e16fa102c54f0eae1d6c7438e7901323f2c61d8fbd16f106c616c82f30362273c3f2827304b6382c1028db683b7196c288825083630b64179828f1ba906760cc81da83171554007818b05a22a940f181b10352192c40a857720a20672147c27103310a2e57a8b2905b22cc2144c7af16950a1e82c839b02f5052e7df89010295022633c8088850b2b5456e82d915b5085e26e83131cba3b0a0edcbd105ba2f820ebc171038906fe23a8a60833f070c04a41979252015449d41039df23b4409b409da02611b404e40c780aa258a05ac98900aa2782056c9af00aa2962046c00f03b50156046876f01d602b404680550c520544063816109c61e3438e8007049219543848241127e0ce44144055815a023402a80070cf219ec3b781030f1a183c05a871f12fa25b403682588207001c4c140c786460c82046c0ad00aa031c1d2808d000e003c33c89591d6e0d340df40c780aa001c1d2808d0cf6255a056c055015a031c05ac67b000e02d43b7878112ad02d600780b4818f02b402a83a5001e02343b780b582aa03aa056c0ad033e001c1d281c111c625ec09e833b02623152056c055000e003c33c867b018e25644ab8ee9016a075c2e980ac818f001c02a8679018e1414263876f11ce0cec76f81970262183c354858d09161dbc00380eb030e18a416140c7975e254a05cc2170c99021600781ca80ab0924042872b050a0c940638679010a01541bc800f02aa02e4003800f06ca06b40e5896d1282040c15d868c850b031c33c8085000e0a1c26982850a0a065c09890c90d52183c2c6848b0e5643140c34287810a1cac0638679000e239a142c0b9010a069e00781548173031c00383ab034102161d580ea80ab0d94063867b06f20a1405c80850de61bec2748e6f0e864234066828700aa069c3ac80070e5625ac731897680ab0a1c063867b00a90a1e0638679000e224c0638379050a02e43798e6f211a033437d874306ca02142748679034e1d64143800712f10a1e0038e6312d90a16063867b057e0a1415f8055800e0152142c0070cf2224a063c3ab018e001c4c0414987a235ca063c6210cc60c940a4837901d6031c73786ed0efa38fc846831109e203340f5866b0ba6))) (q (q (ReplayFast.packedGroup 6 0x15c1a8809b10220a04069405786a2035c14b40398caa3efc124835101820a5a00ac039039a005400c80850492087400c86130c2e195432b808509c6003c47e813903de2a7412a81af0bfe041c14b40158032138c00a814f00e605ec4f684911f6d00e61b8803909c623f400c8085001e20440e686190cae185c30981ef011227b454e8255072e199201cc371003202141cd8039012a05bc43780ad09c623f4007803b033e3c041cb848303aa216c144807d006e3fcc1d88083011e1c0c0d282bd0bf609a201cc019010a0e6c27188fd001e05b40b880391c2e0a1402b864f0c46074430b81b4815b006400781788113006432a8619010a138c4089059038605f40918f930442092202ec96712960dfc495402f800e0d940178a4d144e0354529403d826a008401e401f807a0cc400f8088807b001c1b289c9020228a406a8a5c803f001c058846900ba00f45168a6b06fe007a02ec36502660f4402e8eb88113001c4d18a67015a060c09987d90195015602a808880cf09644ae40198492192404284e30f1a2054328862300321e7c71a8627001e069c0e8825100d100663ed817b16ca2dcc1a882d50492019c00c80bb02ce022a03cc00b17920d4403c40bd81de02f2051c00b01e20d4405140c781e6031c63182db19f5031e16e82f518a501e603c80c704f2047c5dc82dd1795031e67c8d1505ba3412043c0c7010d01e6678807919c5011602282968143053406c81b701a203b408b407781420372023c1c100ee326425780468143055c38d80e705ba09e413640999d4a0d345b382d51ee6028404c40f399e603cc62a40ef81de098449b40fb89c6053414340f591c2008448940518aae046c12486550cae0a5c41480f51c72014402c876f11ae009a02cc0eb01660d0c02c8cb701f503d61248655052e12a428f84bb0a3a146c593811d01d6168c03f817d02b2044c0a08af704b62c3a028c2490caa183c07a84a909760464028811d00fe07ec0bd40518492147408c80a90b26128c07584b90976003c1a8834f02c20a2c12a81b3201e04cc1288051159a0c14567411991320d4408c40f58caa04dc14b82490cae19542ab811b001e0d4412a80f50b2606cc09d813d054241c209bc2490cae19542ab811b001e04dc0dc825501d6128c2c981b3201e04cc09d82a1046a01fc08781e702b504ee2ff8475172104de12486570caa155c414811d03f6048608d823f05b63e6c305821f17d2187208ec1c10e2d046e23e90b0822b049c1a6810d9ea23ad2085c0eb01ee03ec3d880b281fb071462a40fb823a244a07cc1c500650016002896506862382078c0bd01ca09e4077c0f1160d028e005871b014603ba07ac0f510dd0396072817681ef070401940f581263ee40dd8b2304f20b6c3e5409384e209cc60782d9012503860708bce81e303c417a82db1ba903c664982dd190d03be13682f50e4a31ea073c71b01ba1fc413088ff02a503960728c0905b6304a072c2f505d23012051c00b0146039c392826101ca309a073c00b014623d45cf80e585ea1c6a051c25f04f237240518c830e360b746da81270e7201142438449027e05cc72c40a385ea36ea04dc0a301360a5a021c13b0086096c12f8aac81bf2784003893e81ab060c74d40c5800e016a05dc4c1095a0a04135817a813b11b44ae409781aa2224057895c811f070c011c02313c1020e872846f216500ae01588be807700ac45f8007112500d6062820f04ea09ec573402b8056001c33c888e8057023c312803b118622ec33181430056070c44480350266020c4578a1b1169020e271871f02fe1c24041888c811f230c3c8866302aa050a01dc8c30f22198c0a181551186220433181430c4a04c404b8edb0c92226c2cf833f011e00ec0b240979186183c01588c31102189404b8365112a0b8444440979186220431281311176141426986630286037c30780970e5a0f940728895028a2db48638ca5067e116c02f889b0176027445a40e5918600aa06fc65d193a058c44440c5818a083a06dc1690326099412d8ab8819f06740cc8bd2818b2adc1378aac817f319c12e8c648133036c29d842e807f00dc01f817480e311dc7514065899a04da030ca51000e25aa01dc06100c9008e010893a8023320412f8baa8017195403880110046092c1b282030c1e195400580c501ea03c41b880bf004e29b40598965134a09dc0c190ff14d1002e32b86550426002c10e81f706a60d3473582371d0a1d4c11780e68023008c125821d040615940e785bd0022033c072860b03ee08bc0fc81a90132195c735847d007608da04cc5650b7a008c101824b0022033c30581cf01ca08740fb81f9035208bc18a86570c9e129c01dc4a9068a17f2008c099069e008c07a85bd01e2084c06f803b043a080c2b281cf06e2009c13b8253002203bc05f8965048228c453480b314de04cc4d2837f18f103d61a8821d069e2d7a078c21d01e208bc07440df83d6039406f80f186a2008c1a7833d06560d9418d8371021600b44a58277132a0c7451640e58b7a008c12582030aca033c0fb834d1d0a039411b8e6a81cb084c10e803b2071037e1a8802303d60d9404c8371069e0c6c0138277017e25945368a3114d202cc0998309083e269205fc007064a255a059c965004229b204cc5bd00e308740e781e48047008c32a86570d25) (ReplayFast.packedGroup 6 0x1a010c06d05f620b2000c0010069007e000836080370004031401980022cd200bc00102c500560008266802700040de40118002088a006c00116ad002e0008ac0801300043ca400780020022002c00103e1000e32e80018006003c0008561000e00140e940079186001c0018001193a121c106800b0932230c103815917f203ac00a8013028610740ee83d1001a0042009c00300023274243820d001612644618bf902b23cf405780130d410056075800300023274243820d001612644618bf91e7a29b4308800d02ba2ec2009c001193a230c0ac80af0006121c106800b09323cf415f900f094600344098bb10c2229b2008c003193a121c1068f3d00360044646400184920dc4001800b003600040ff801300ee049c7c780208027005400140018026000c00584870036028c24c80ff001a006400040138006002c00d8017014602f4001821b0a621dbc00940178006002c00d811503b601da00ac00b03b5004e11982d4801b001c00f4005801e0d3405b40038492006c1b28003001a0dc400282970bc2010c06d80d30caa19640958029002e0d341a981150c760bcc50a850101d60574251815914de29b405989a515562abc212850f0cce0fac0c184f2800b001432b8013002a1da412740158006001432b8013002a006c32a8829001a04840ba85570456180a00ad123006e043c08482628027001432a823322460dc4001800d15c2008430d80130222020403f8ad10b4e180a009c51d097612a4006801b02fa2a6c85480510a050016119912306e2000c00680250cb200142e68013095212dc5708f93042e020423f8a9b0421004e0128659000604a4009803f0fba098a009c003001a0dc41198025000a128c07589c1201e04cc0ac912301520d9408780151ae2061472f8060800b147409486db021a2dca001c3710036008c4148003023a001436e813d22460d8c0928058800b008c00d811d1052068c11f884d00260ebc002812d01e9009600d81db0115008e00182010cb21954001904b16e603dc36d80f9002608cc04c8105012203ac085900e8007006c06d85e1052e0dc406986550cb204f400181251f06009c7cf804e8043006c7c98045027d006e00d8248803f128c07580a68037006c005801f0caa0084012806b04fe09cc55b402186e20eac00d8655000e002c00f80eb09460d3c024865706a20084011813b007602ac0168093057a2c8c5e98bdf0a060c143348b5f146500b6070804c8047006c005801f06a22262010c01b0caa0d44005801f1132006c32b83550a0217bc052401b86e2006a00fc3710036007c04f81fa803f19540058371069e004c1d5801f0aae17f430182a104621d2c11c8502803f0dc4005801f0caa0d3c00983ab0046195c08d9123004243745c8402381d6128c8078133159601d45634021822611d456c8b90803f003c23e86550c36185432b801f1eee12a454e813b2245006e1a780130042006c141835100460834063402380361d8c01080790505008600d8283069e0084126822d051a011c07490b480430084054801b05060d3c0ae86711d6a082c051402180360d443b180e48037092400d83510b9a2dcc0ed806880370d3c1a88b73001e074c1808159094602c406740139d6e001e01c800d0036001c07a802300420d94019813d0f6a299c07e877f005a051c0098249016200f2011c00d000e1ed401789630046019c020815f0caa4312011c023005e001c4b1800d003603d4015804b12b611bc22390c68097258c28284cd13f6252c04e81028047001c00687b5003603d409e8023067e03f400d8007004600bc4b1850512c6003407a800f0efe115c0d6894b12be0ccc4ad4041905a256a003c00d027a006c003802f008204c419d804b19120ec41ce8ca080970034020833b0096001c264813d005e04c402980550cf2141426689591912019415d86a9193a057c2c681870915015600680fc80a70cec0988007001a31540e28c89057632740af89711a0225a2025c00d00820cec003802f026204f476d865500963154006813d1db6195465385a1038a42a463e8ba512e20f8421b8ca280973b6c30781311caa116c3b64041800e238c33c88e6805f06844bd401b803600e4046800d027a070412481d9005e021c02a87b518961714123820718b62e6c630843700cd00be006813d06ca00bc0628c54803700e4046800d027a0d9406f812f032e015401789df003623ca01cc00d024900be01c802e8067001c0048913025a0cfc19480df145e3b6c4fd8709149e136c533800714b21954029802b0eda038c0df402f800e00bc0e080410066016c32a815b049100be003802e8083070417b4039807217140038009048e016c7db804b13be23cc0118987016a1434263806f0382060c2da814500822e6c0668c5106ee3e9402f81171d6e00aa025c007067e03d40e08c51044e089462f8b65168500e60068008805f03d419f8022803f027c06440199e7a0f5c854401582d605440b784c1097e12bc0db88c305de00345b986db13823ad41a884a3003e034c045802f0226405c20d400d89c6021400c800d02a20a1c01c80150c3219541b88351069a0a5c5c980d71fed003600a8019010a3efc1a8800d208a19541248233052d00e601c8015003201ec0db814a807302141b880190caa186400a80fb09c600e41c982490096)) (q (ReplayFast.packedGroup 4 0x6a001c8c30a22006c1da40018002163c001800f0012001c1b6800480130024000858f0006003c01180048013230c000859f001e25744ad8963000e055401081fc800b327400280188003230c00980030e56003c0088007002e0d9c264815503b2000402d813d017e31cc633827504522e7413e8b448003230c00780110006001c00a85c90b9a078c00b836702aa07f43958013099207642de84e303e6191c2f4860f0c02116c00e8001012e20ac0154001918600440018007002e0d9c00a85bd001e05540fe85c90b9a138c0f985e903c6191c307860108b6007400480010016194c38e872b002613240ec895d014201c423a800d00ba256c1ac8148803b230c4ae80a922461014038895a8027001c46185a10006003c00a801d06ce0db40aa80b90396016c09e801304de09d405f8c73173a448c13e9017035a2d142478c708027319c16f82f904f6321c649801304663efa00ec5a10023327400a40038022000c00ac5fd001e0072001c0110006003c2d0858f002a00160c48004803b17a42f1800480233274001c8c30e56003c01884870006081c79e8561041a16840aa85c90396078c00b8007005e0d9c4ae87b50022025c13a81ad191e2d1c2478c8c8023230c5538bab15520f444ad82c31ede0072001c00f00060794008402386ce) (ReplayFast.packedGroup 0 0x20eac0018005042a064406183b51cd6007a002c8c30756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25101 : (runProg 6 (evenMask 217) (s25101,get4 s25101 0) p25101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h93 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4302,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,Z5453,Z986,Z986⟩,⟨Z1859,(R Z6978 u88 88),Z1859,Z1859⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7701,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z185,Z4741,Z185,Z185⟩,⟨Z1115,(R Z5827 u102 102),Z1115,Z1115⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7220,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3320⟩,⟨⟨(R Z379 u16 16),Z4965,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1333 26),(R Z6402 u88 88),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7356 u16 16) u92 92),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3632⟩,⟨⟨Z618,(R (R Z5186 u78 78) u112 112),Z618,Z618⟩,⟨(R u93 (R u87 Z1600 87) 93),Z6849,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2628,(R Z7503 u88 88),Z2628,Z2628⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4368,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R Z5500 u112 112),Z1004,Z1004⟩,⟨Z1888,Z7010,Z1888,Z1888⟩,⟨(R u43 Z3018 43),Z7770,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4794 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1187 87),(R Z5992 u92 92),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2223 43),(R Z7249 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3392⟩,⟨⟨(R Z405 u88 88),Z5046,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1410 u92 92),(R Z6460 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u64 Z2452 64),Z7405,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3688⟩,⟨⟨(R Z746 u16 16),Z5271,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,(R Z6905 u88 88),Z1617,Z1617⟩,⟨(R u120 Z2672 120),Z7564,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4572 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5697,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2006,Z7138,Z2006,Z2006⟩,Z3076⟩,⟨⟨(R Z294 u78 78),(R Z4868 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,Z6068,Z1218,Z1218⟩,⟨(R u107 Z2240 107),(R Z7300 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3464⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5087 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1428 26),Z6739,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2520 113),(R Z7428 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3761⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z5317,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6925 u16 16),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2757 u56 56),Z7599,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4648 u102 102),Z158,Z158⟩,⟨Z1099,(R Z5769 u112 112),Z1099,Z1099⟩,⟨Z2053,(R Z7184 u16 16),Z2053,Z2053⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R u87 Z343 87),(R Z4911 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1313 26),(R Z6280 u16 16),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2277 107),(R (R Z7332 u16 16) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3546⟩,⟨⟨(R Z586 u16 16),(R Z5151 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u93 Z1517 93) u125 125),(R Z6794 u88 88),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u113 Z2555 113),(R Z7448 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3817⟩,⟨⟨(R Z930 u90 90),(R Z5377 u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1779 u102 102),Z6944,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2816 120),(R (R Z7649 u88 88) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z5467,Z992,Z992⟩,⟨Z1869,Z6990,Z1869,Z1869⟩,⟨(R u113 Z2921 113),Z7725,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z189,(R Z4758 u78 78),Z189,Z189⟩,⟨Z1129,(R Z5838 u112 112),Z1129,Z1129⟩,⟨Z2176,(R (R Z7228 u88 88) u92 92),Z2176,Z2176⟩,Z3327⟩,⟨⟨Z384,Z5001,Z384,Z384⟩,⟨Z1365,Z6414,Z1365,Z1365⟩,⟨(R u45 Z2333 45),(R Z7362 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3641⟩,⟨⟨(R u109 Z657 109),(R Z5203 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1605,Z6853,Z1605,Z1605⟩,⟨Z2652,Z7514,Z2652,Z2652⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4494 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5664 u102 102),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R Z7055 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u107 Z3035 107),Z7778,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z247,(R Z4808 u112 112),Z247,Z247⟩,⟨(R u87 Z1191 87),Z6036,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2227 107),(R Z7255 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3433⟩,⟨⟨Z455,(R Z5057 u78 78),Z455,Z455⟩,⟨(R u26 Z1416 26),Z6504,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u49 Z2495 49),Z7412,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3712⟩,⟨⟨Z755,Z5279,Z755,Z755⟩,⟨Z1627,Z6909,Z1627,Z1627⟩,⟨(R u49 Z2682 49),(R Z7570 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4588,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5753 u102 102),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2021,Z7142,Z2021,Z2021⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4875,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1225 u23 23) u56 56),Z6182,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u43 Z2244 43),(R Z7307 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3489⟩,⟨⟨(R u43 Z531 43),(R Z5101 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1432,(R Z6754 u92 92),Z1432,Z1432⟩,⟨(R u49 Z2525 49),(R Z7434 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5321,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6929 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7628,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z162,Z4672,Z162,Z162⟩,⟨Z1103,Z5776,Z1103,Z1103⟩,⟨Z2060,Z7191,Z2060,Z2060⟩,(R u64 Z3220 64)⟩,⟨⟨Z354,Z4925,Z354,Z354⟩,⟨(R u26 Z1317 26),(R Z6304 u88 88),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2301 45),(R (R Z7336 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3569⟩,⟨⟨(R Z591 u16 16),(R (R Z5160 u78 78) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1531 26),(R Z6806 u88 88),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨Z2575,Z7455,Z2575,Z2575⟩,Z3825⟩,⟨⟨(R Z934 u90 90),Z5389,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1789 43),(R Z6961 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7654 u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z5480,Z996,Z996⟩,⟨Z1879,(R Z6998 u92 92),Z1879,Z1879⟩,⟨(R u26 Z2962 26),(R Z7736 u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z193,(R Z4765 u78 78),Z193,Z193⟩,⟨Z1141,Z5851,Z1141,Z1141⟩,⟨Z2201,(R Z7234 u88 88),Z2201,Z2201⟩,Z3353⟩,⟨⟨Z392,Z5015,Z392,Z392⟩,⟨Z1385,Z6430,Z1385,Z1385⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7366 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5219,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z6870,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u120 Z2660 120),(R Z7526 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,Z5669,Z1025,Z1025⟩,⟨Z1955,Z7071,Z1955,Z1955⟩,⟨(R u107 Z3044 107),Z7791,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z267,Z4848,Z267,Z267⟩,⟨(R (R u87 Z1195 87) u88 88),Z6044,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2232 107),Z7270,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3452⟩,⟨⟨(R u26 Z475 26),(R Z5067 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1420,(R Z6540 u92 92),Z1420,Z1420⟩,⟨(R u113 Z2508 113),Z7417,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩,⟨⟨Z774,(R Z5291 u102 102),Z774,Z774⟩,⟨(R u64 Z1634 64),Z6915,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2713 113),(R Z7576 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4604 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z5758,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2043,(R (R Z7176 u16 16) u88 88),Z2043,Z2043⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z328,(R Z4882 u102 102),Z328,Z328⟩,⟨(R u93 Z1292 93),Z6200,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2248 43),(R Z7315 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3498⟩,⟨⟨(R u107 Z548 107),(R Z5131 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1497 93),(R (R Z6769 u16 16) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z7438,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5353,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z6935,Z1742,Z1742⟩,⟨(R u126 Z2778 126),(R Z7639 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z167,Z4692,Z167,Z167⟩,⟨Z1107,(R (R Z5791 u102 102) u112 112),Z1107,Z1107⟩,⟨(R u120 Z2081 120),Z7195,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z360,Z4940,Z360,Z360⟩,⟨(R u26 Z1321 26),Z6314,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2311 45),(R (R Z7341 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3613⟩,⟨⟨Z602,(R (R (R Z5167 u78 78) u102 102) u112 112),Z602,Z602⟩,⟨(R u126 (R u93 Z1549 93) 126),(R Z6823 u88 88),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨(R u49 Z2591 49),Z7459,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3859⟩,⟨⟨(R Z959 u23 23),(R Z5403 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),Z6969,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u87 Z2828 87),(R Z7663 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R Z5489 u112 112),Z1000,Z1000⟩,⟨Z1884,Z7003,Z1884,Z1884⟩,⟨(R u126 Z2984 126),(R Z7744 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4784,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),(R Z5867 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2206,Z7240,Z2206,Z2206⟩,Z3373⟩,⟨⟨Z401,Z5028,Z401,Z401⟩,⟨Z1404,(R Z6452 u88 88),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7400,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3675⟩,⟨⟨(R Z695 u16 16),Z5255,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6892,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u120 Z2666 120),Z7534,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R Z5682 u102 102) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,(R Z7109 u88 88),Z1965,Z1965⟩,(R u64 Z3063 64)⟩,⟨⟨Z272,Z4862,Z272,Z272⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6056 u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2236 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3458⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5076 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1424 26),(R Z6556 u92 92),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2513 113),(R Z7423 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩,⟨⟨Z809,(R Z5304 u112 112),Z809,Z809⟩,⟨(R u64 Z1643 64),(R Z6921 u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2726 113),(R Z7588 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4628 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5763 u102 102) u112 112),Z1095,Z1095⟩,⟨Z2048,(R Z7180 u16 16),Z2048,Z2048⟩,(R u126 Z3204 126)⟩,⟨⟨(R u87 Z334 87),Z4893,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1309 26),(R (R Z6248 u16 16) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2270 107),(R Z7325 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3517⟩,⟨⟨(R u107 Z558 107),(R Z5137 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1506 93),(R Z6781 u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2551 113),Z7442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3811⟩,⟨⟨(R u26 Z894 26),Z5373,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1756,Z6940,Z1756,Z1756⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7644 u88 88) u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,Z4196⟩⟩,⟨⟨⟨Z178,(R Z4708 u112 112),Z178,Z178⟩,⟨Z1111,(R Z5810 u112 112),Z1111,Z1111⟩,⟨(R (R Z2097 u102 102) u112 112),Z7207,(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,(R u64 Z3274 64)⟩,⟨⟨Z369,Z4954,Z369,Z369⟩,⟨(R u26 Z1325 26),Z6332,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2317 109),(R Z7349 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3617⟩,⟨⟨(R Z614 u92 92),(R Z5177 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1578,Z6837,Z1578,Z1578⟩,⟨(R u113 Z2614 113),Z7484,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3868⟩,⟨⟨Z971,Z5416,Z971,Z971⟩,⟨Z1849,(R Z6974 u88 88),Z1849,Z1849⟩,⟨(R u120 Z2872 120),(R Z7689 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4304,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,Z5464,Z989,Z989⟩,⟨Z1861,(R Z6980 u88 88),Z1861,Z1861⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7703,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z186,Z4750,Z186,Z186⟩,⟨Z1126,(R (R Z5829 u102 102) u112 112),Z1126,Z1126⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7223,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3322⟩,⟨⟨Z380,Z4992,Z380,Z380⟩,⟨Z1360,(R Z6404 u88 88),Z1360,Z1360⟩,⟨Z2329,(R (R Z7357 u16 16) u92 92),Z2329,Z2329⟩,Z3633⟩,⟨⟨(R u45 Z622 45),(R Z5191 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1601 93),Z6850,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2648,(R Z7506 u88 88),Z2648,Z2648⟩,Z3890⟩⟩,⟨⟨⟨Z35,Z4474,Z35,Z35⟩,⟨Z1005,(R Z5502 u112 112),Z1005,Z1005⟩,⟨Z1889,Z7012,Z1889,Z1889⟩,⟨(R u107 Z3028 107),Z7773,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z232 65),Z4796,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1188 87),Z6006,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2224 43),(R Z7250 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R Z5048 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),(R Z6476 u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),Z7406,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3707⟩,⟨⟨(R Z747 u16 16),(R Z5272 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1618 87),Z6906,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u120 Z2673 120),(R Z7567 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5699 u112 112),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2017,Z7139,Z2017,Z2017⟩,Z3080⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4870,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1222 u23 23),Z6086,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2241 107),(R Z7302 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3465⟩,⟨⟨Z512,(R Z5092 u78 78),Z512,Z512⟩,⟨(R u26 Z1429 26),(R Z6748 u16 16),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2521 113),(R Z7429 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z5318,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z6926 u16 16),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2758 u56 56) u62 62),Z7600,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z159,Z4652,Z159,Z159⟩,⟨Z1100,Z5771,Z1100,Z1100⟩,⟨Z2054,(R Z7186 u16 16),Z2054,Z2054⟩,Z3211⟩,⟨⟨(R u87 Z346 87),(R (R Z4916 u78 78) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1314 26),Z6298,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2278 107),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3547⟩,⟨⟨(R Z587 u16 16),(R (R Z5152 u78 78) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u93 Z1518 93) u125 125),Z6797,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u113 Z2556 113),(R Z7449 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3818⟩,⟨⟨(R Z931 u90 90),Z5379,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1780 u102 102),Z6950,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7650 u88 88) u92 92),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4330,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R Z5468 u112 112),Z993,Z993⟩,⟨Z1873,(R Z6992 u92 92),Z1873,Z1873⟩,⟨(R u113 Z2928 113),Z7728,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z190,(R (R Z4760 u78 78) u102 102),Z190,Z190⟩,⟨Z1138,Z5842,Z1138,Z1138⟩,⟨Z2177,(R Z7229 u88 88),Z2177,Z2177⟩,Z3328⟩,⟨⟨Z386,Z5012,Z386,Z386⟩,⟨Z1371,Z6416,Z1371,Z1371⟩,⟨(R u45 Z2334 45),(R Z7363 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3651⟩,⟨⟨(R u109 Z659 109),Z5207,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1606 87),Z6857,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2653 u56 56),Z7519,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4496 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z5665,Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R (R Z7056 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u107 Z3037 107),Z7779,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z261,Z4810,Z261,Z261⟩,⟨(R u87 Z1192 87),Z6041,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2228 107),Z7258,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3434⟩,⟨⟨Z459,(R Z5063 u78 78),Z459,Z459⟩,⟨(R u26 Z1417 26),Z6520,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u49 Z2505 49),(R Z7413 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3713⟩,⟨⟨Z758,(R Z5280 u112 112),Z758,Z758⟩,⟨(R u64 Z1629 64),Z6910,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2688 49),(R Z7572 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4082⟩⟩,⟨⟨⟨Z87,(R Z4592 u102 102),Z87,Z87⟩,⟨(R u87 Z1071 87),Z5754,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2025,(R Z7173 u16 16),Z2025,Z2025⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4877 u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6188 u88 88),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2245 43),(R (R Z7308 u16 16) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3491⟩,⟨⟨(R u107 Z542 107),(R Z5128 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1433,Z6758,Z1433,Z1433⟩,⟨(R u49 Z2527 49),Z7435,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5322 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6930 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 Z2769 126),(R (R Z7633 u88 88) u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z164,(R Z4674 u112 112),Z164,Z164⟩,⟨Z1104,Z5778,Z1104,Z1104⟩,⟨Z2062,(R Z7192 u92 92),Z2062,Z2062⟩,Z3237⟩,⟨⟨Z356,(R Z4932 u112 112),Z356,Z356⟩,⟨(R u26 Z1318 26),Z6306,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2307 45),(R (R Z7337 u16 16) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3570⟩,⟨⟨Z592,(R Z5162 u78 78),Z592,Z592⟩,⟨Z1533,Z6809,Z1533,Z1533⟩,⟨(R u49 Z2576 49),Z7456,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3830⟩,⟨⟨Z936,(R (R Z5392 u102 102) u112 112),Z936,Z936⟩,⟨Z1807,Z6962,Z1807,Z1807⟩,⟨(R u120 Z2821 120),(R Z7655 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4340 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R (R Z5483 u102 102) u112 112),Z997,Z997⟩,⟨Z1880,(R Z6999 u92 92),Z1880,Z1880⟩,⟨(R u126 Z2973 126),(R Z7737 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z194,(R Z4767 u78 78),Z194,Z194⟩,⟨(R Z1142 u88 88),(R Z5854 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2202,(R Z7236 u88 88),Z2202,Z2202⟩,Z3357⟩,⟨⟨Z394,(R Z5016 u112 112),Z394,Z394⟩,⟨Z1400,Z6434,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7386 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3671⟩,⟨⟨(R Z692 u16 16),Z5221,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1610 93),Z6871,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u120 Z2661 120),Z7531,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4556,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z5671,Z1031,Z1031⟩,⟨Z1956,Z7073,Z1956,Z1956⟩,(R u107 Z3045 107)⟩,⟨⟨Z268,Z4859,Z268,Z268⟩,⟨(R (R u87 Z1196 87) u88 88),Z6050,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2233 107),Z7288,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3454⟩,⟨⟨(R u26 Z478 26),(R (R Z5068 u78 78) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1421,(R Z6544 u92 92),Z1421,Z1421⟩,⟨(R u113 Z2509 113),Z7418,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩,⟨⟨Z775,Z5292,Z775,Z775⟩,⟨Z1636,(R Z6917 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2714 113),(R Z7578 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4612,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5760,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2044,(R Z7177 u16 16),Z2044,Z2044⟩,(R u126 Z3201 126)⟩,⟨⟨(R u87 Z329 87),Z4883,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u93 Z1293 93),Z6220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2249 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3500⟩,⟨⟨(R u107 Z551 107),(R Z5132 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1498 93),(R Z6770 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),Z7439,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5355 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z6936 u92 92),Z1749,Z1749⟩,⟨Z2787,(R Z7640 u88 88),Z2787,Z2787⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4698 u112 112),Z172,Z172⟩,⟨Z1108,(R Z5795 u102 102),Z1108,Z1108⟩,⟨Z2082,Z7197,Z2082,Z2082⟩,(R Z3262 u128 128)⟩,⟨⟨Z363,Z4942,Z363,Z363⟩,⟨(R u26 Z1322 26),Z6316,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2312 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3614⟩,⟨⟨Z604,(R (R Z5169 u78 78) u102 102),Z604,Z604⟩,⟨(R u126 (R u93 Z1554 93) 126),(R Z6824 u88 88),(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨(R u113 Z2602 113),Z7461,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3860⟩,⟨⟨(R u87 Z967 87),Z5407,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1833,(R Z6971 u88 88),Z1833,Z1833⟩,⟨(R u87 Z2833 87),(R Z7665 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4352 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,Z5493,Z1001,Z1001⟩,⟨Z1885,Z7004,Z1885,Z1885⟩,⟨(R u126 Z2989 126),(R Z7746 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4789,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5972,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2212 43),Z7244,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3375⟩,⟨⟨(R Z402 u88 88),(R Z5035 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1407 u92 92),(R (R Z6454 u88 88) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7401 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3679⟩,⟨⟨Z696,Z5257,Z696,Z696⟩,⟨(R u93 Z1614 93),(R Z6901 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u120 Z2667 120),Z7535,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5686 u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1967,Z7126,Z1967,Z1967⟩,(R u64 Z3065 64)⟩,⟨⟨Z273,(R Z4863 u112 112),Z273,Z273⟩,⟨Z1212,(R Z6062 u92 92),Z1212,Z1212⟩,⟨(R u107 Z2237 107),(R Z7296 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3460⟩,⟨⟨(R Z507 u78 78),(R Z5078 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1425 26),(R Z6715 u16 16),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2515 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨Z811,(R Z5306 u112 112),Z811,Z811⟩,⟨(R Z1646 u16 16),(R (R Z6922 u16 16) u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2731 u125 125),(R Z7593 u92 92),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4632 u102 102) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R Z5765 u102 102),Z1096,Z1096⟩,⟨Z2049,(R Z7181 u16 16),Z2049,Z2049⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z335,(R Z4895 u112 112),Z335,Z335⟩,⟨(R u26 Z1310 26),(R Z6252 u16 16),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2271 107),(R Z7327 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3519⟩,⟨⟨Z565,(R Z5148 u78 78),Z565,Z565⟩,⟨(R u93 Z1509 93),Z6782,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2552 113),(R Z7444 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3813⟩,⟨⟨Z906,(R Z5374 u102 102),Z906,Z906⟩,⟨Z1771,Z6941,Z1771,Z1771⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7646 u88 88) u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,Z4206⟩⟩,⟨⟨⟨Z179,Z4726,Z179,Z179⟩,⟨Z1112,Z5815,Z1112,Z1112⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7215 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3283 64)⟩,⟨⟨Z372,Z4956,Z372,Z372⟩,⟨(R u26 Z1326 26),Z6334,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2319 109),(R Z7351 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3618⟩,⟨⟨(R Z615 u92 92),(R (R Z5178 u78 78) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1579,(R Z6839 u92 92),Z1579,Z1579⟩,⟨(R u113 Z2616 113),(R Z7489 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩,⟨⟨(R u87 Z979 87),Z5444,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1850,(R Z6975 u88 88),Z1850,Z1850⟩,⟨(R u120 Z2878 120),(R Z7692 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4312,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R Z5465 u102 102),Z990,Z990⟩,⟨Z1862,(R Z6982 u92 92),Z1862,Z1862⟩,⟨Z2893,Z7710,Z2893,Z2893⟩⟩,⟨⟨Z187,(R Z4751 u78 78),Z187,Z187⟩,⟨Z1127,(R (R Z5831 u102 102) u112 112),Z1127,Z1127⟩,⟨Z2155,Z7225,Z2155,Z2155⟩,Z3325⟩,⟨⟨Z381,(R Z4997 u112 112),Z381,Z381⟩,⟨Z1361,Z6406,Z1361,Z1361⟩,⟨(R u45 Z2330 45),(R (R Z7358 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3635⟩,⟨⟨(R u45 Z625 45),Z5193,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1602 93),Z6851,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2650 u56 56),(R Z7507 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4476,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z5507,Z1006,Z1006⟩,⟨Z1890,Z7016,Z1890,Z1890⟩,⟨(R u107 Z3031 107),Z7776,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z239 65),Z4798,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),Z6008,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2225 43),(R Z7251 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3399⟩,⟨⟨(R u65 Z437 65),(R Z5050 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1414 26),(R Z6478 u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u49 Z2490 49),Z7408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨(R Z748 u16 16),Z5274,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R Z6907 u92 92),Z1625,Z1625⟩,⟨Z2674,(R (R Z7568 u88 88) u92 92),Z2674,Z2674⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4580,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1065 u23 23),(R Z5701 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,Z7140,Z2018,Z2018⟩,Z3092⟩,⟨⟨(R Z296 u102 102),(R Z4871 u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1223 u23 23) u56 56),Z6088,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2242,(R Z7303 u16 16),Z2242,Z2242⟩,Z3467⟩,⟨⟨(R u43 Z519 43),(R (R Z5097 u78 78) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,Z6749,Z1430,Z1430⟩,⟨(R u49 Z2523 49),(R Z7430 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R Z5319 u102 102),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6927 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2759 u62 62),Z7601,(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨Z160,(R Z4656 u112 112),Z160,Z160⟩,⟨Z1101,Z5773,Z1101,Z1101⟩,⟨Z2056,Z7189,Z2056,Z2056⟩,(R u64 Z3213 64)⟩,⟨⟨Z348,(R Z4918 u78 78),Z348,Z348⟩,⟨(R u26 Z1315 26),Z6300,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2299 45),(R (R Z7334 u16 16) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3551⟩,⟨⟨(R Z588 u16 16),(R Z5154 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1519,Z6800,Z1519,Z1519⟩,⟨(R u113 Z2557 113),(R Z7451 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3820⟩,⟨⟨Z932,Z5381,Z932,Z932⟩,⟨(R Z1782 u102 102),(R Z6959 u88 88),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2818 120),(R Z7652 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4224 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z5470,Z994,Z994⟩,⟨Z1875,(R Z6993 u92 92),Z1875,Z1875⟩,⟨(R Z2942 u125 125),(R Z7733 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z191,(R Z4762 u78 78),Z191,Z191⟩,⟨Z1139,(R Z5844 u112 112),Z1139,Z1139⟩,⟨Z2178,(R Z7231 u88 88),Z2178,Z2178⟩,Z3339⟩,⟨⟨Z388,(R Z5013 u102 102),Z388,Z388⟩,⟨Z1383,Z6422,Z1383,Z1383⟩,⟨(R u45 Z2336 45),(R Z7364 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3653⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5212,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u87 Z1607 87),Z6863,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2654 u56 56),(R Z7522 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4504,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5666,Z1018,Z1018⟩,⟨(R u109 Z1936 109),(R Z7059 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u107 Z3041 107),Z7783,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z262,Z4812,Z262,Z262⟩,⟨(R u87 Z1193 87),Z6042,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2229 107),Z7261,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3439⟩,⟨⟨(R u26 Z471 26),(R Z5064 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1418,Z6526,Z1418,Z1418⟩,⟨(R u113 Z2506 113),Z7414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩,⟨⟨Z772,Z5284,Z772,Z772⟩,⟨Z1630,Z6913,Z1630,Z1630⟩,⟨(R u49 Z2694 49),(R Z7573 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1072 87),Z5755,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2026,(R Z7174 u16 16),Z2026,Z2026⟩,(R Z3102 u92 92)⟩,⟨⟨Z300,(R (R Z4878 u102 102) u112 112),Z300,Z300⟩,⟨(R Z1227 u56 56),Z6192,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2246 43),(R (R Z7310 u16 16) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3495⟩,⟨⟨(R u107 Z545 107),(R Z5129 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1493 93),(R Z6766 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),Z7436,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5324,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6933,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7634 u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨Z165,(R Z4676 u112 112),Z165,Z165⟩,⟨Z1105,(R Z5780 u112 112),Z1105,Z1105⟩,⟨Z2064,Z7193,Z2064,Z2064⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z357,Z4936,Z357,Z357⟩,⟨(R u26 Z1319 26),(R Z6310 u92 92),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2308 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3572⟩,⟨⟨Z593,(R Z5164 u78 78),Z593,Z593⟩,⟨(R u26 Z1536 26),Z6812,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2579 49),Z7457,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩,⟨⟨(R Z957 u23 23),(R Z5396 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1815 107),Z6963,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7656 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R Z4234 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z5485 u102 102),Z998,Z998⟩,⟨Z1882,Z7001,Z1882,Z1882⟩,⟨(R u126 Z2978 126),(R Z7738 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R Z5856 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2203,(R Z7238 u92 92),Z2203,Z2203⟩,Z3359⟩,⟨⟨Z397,Z5018,Z397,Z397⟩,⟨Z1401,Z6436,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3672⟩,⟨⟨(R Z693 u16 16),Z5248,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1611 93),Z6872,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2663,Z7532,Z2663,Z2663⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4558 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5675 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1959,Z7086,Z1959,Z1959⟩,Z3047⟩,⟨⟨Z270,(R Z4860 u102 102),Z270,Z270⟩,⟨(R (R u87 Z1197 87) u88 88),Z6052,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2234 107),(R Z7293 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3455⟩,⟨⟨Z489,(R Z5072 u78 78),Z489,Z489⟩,⟨Z1422,(R Z6552 u92 92),Z1422,Z1422⟩,⟨(R u113 Z2511 113),Z7419,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩,⟨⟨Z776,(R Z5298 u112 112),Z776,Z776⟩,⟨(R u64 Z1638 64),(R Z6919 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2719 113),Z7584,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5761 u102 102),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2046,(R (R Z7178 u16 16) u92 92),Z2046,Z2046⟩,(R u126 Z3202 126)⟩,⟨⟨Z331,(R Z4889 u112 112),Z331,Z331⟩,⟨(R Z1304 u90 90),(R Z6236 u16 16),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2250 43),(R (R Z7322 u16 16) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3501⟩,⟨⟨(R u107 Z556 107),(R (R Z5133 u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1500 93),(R Z6773 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2549 113),Z7440,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5358 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z6937,Z1754,Z1754⟩,⟨Z2801,(R Z7641 u88 88),Z2801,Z2801⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z173,(R Z4700 u112 112),Z173,Z173⟩,⟨Z1109,(R Z5802 u112 112),Z1109,Z1109⟩,⟨(R u120 Z2085 120),Z7198,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u64 Z3270 64)⟩,⟨⟨Z365,(R Z4944 u102 102),Z365,Z365⟩,⟨(R u26 Z1323 26),Z6320,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2313 109),(R Z7344 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3615⟩,⟨⟨(R Z612 u92 92),(R (R Z5171 u78 78) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u126 Z1560 126),Z6830,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2603 113),Z7464,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩,⟨⟨(R u87 Z968 87),(R Z5409 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1837,(R (R Z6972 u88 88) u92 92),Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R Z7683 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4360,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R Z5494 u112 112),Z1002,Z1002⟩,⟨Z1886,Z7005,Z1886,Z1886⟩,⟨(R Z2996 u90 90),(R Z7764 u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4791 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1185 87),Z5978,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2214 43),Z7246,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3378⟩,⟨⟨(R Z403 u88 88),Z5041,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1408 u92 92),(R (R Z6456 u88 88) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7402,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3680⟩,⟨⟨(R Z697 u16 16),Z5268,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1615 87),Z6902,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2669,Z7536,Z2669,Z2669⟩,(R Z4030 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5692,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1969,(R Z7128 u92 92),Z1969,Z1969⟩,Z3067⟩,⟨⟨Z276,Z4865,Z276,Z276⟩,⟨Z1213,(R Z6064 u92 92),Z1213,Z1213⟩,⟨(R u107 Z2238 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3462⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5080 u78 78) u102 102),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),Z6722,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u113 Z2517 113),(R Z7425 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨Z820,Z5311,Z820,Z820⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6923 u16 16),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2734,(R Z7595 u92 92),Z2734,Z2734⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4640 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,(R Z5767 u102 102),Z1097,Z1097⟩,⟨Z2050,(R Z7182 u16 16),Z2050,Z2050⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R u87 Z336 87),(R Z4897 u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1311 26),(R (R Z6256 u16 16) u92 92),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2272 107),(R Z7328 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3521⟩,⟨⟨Z573,(R (R Z5149 u78 78) u102 102),Z573,Z573⟩,⟨(R (R u93 Z1515 93) u125 125),Z6784,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u113 Z2553 113),(R Z7445 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3814⟩,⟨⟨Z921,Z5375,Z921,Z921⟩,⟨Z1772,Z6942,Z1772,Z1772⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7647 u88 88) u92 92),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩,Z4208⟩⟩,⟨⟨⟨Z182,Z4728,Z182,Z182⟩,⟨Z1113,(R (R Z5823 u102 102) u112 112),Z1113,Z1113⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7216,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨(R Z375 u16 16),Z4960,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1327 26),Z6336,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2322 109),(R (R Z7353 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3619⟩,⟨⟨(R Z616 u92 92),(R Z5182 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1582,(R Z6842 u92 92),Z1582,Z1582⟩,⟨(R u113 Z2617 113),Z7492,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩,⟨⟨(R u87 Z980 87),(R Z5449 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1853,(R Z6976 u88 88),Z1853,Z1853⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7693 u92 92),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R Z4294 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,Z5466,Z991,Z991⟩,⟨Z1863,Z6988,Z1863,Z1863⟩,⟨(R u49 Z2902 49),Z7721,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z188,(R Z4752 u78 78),Z188,Z188⟩,⟨Z1128,(R Z5836 u102 102),Z1128,Z1128⟩,⟨Z2175,(R Z7227 u88 88),Z2175,Z2175⟩,Z3326⟩,⟨⟨Z383,Z4999,Z383,Z383⟩,⟨Z1362,(R Z6410 u92 92),Z1362,Z1362⟩,⟨(R u45 Z2331 45),(R (R Z7360 u16 16) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3639⟩,⟨⟨(R u45 Z627 45),Z5198,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1603 87),Z6852,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2651 u56 56),(R Z7509 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,Z5663,Z1007,Z1007⟩,⟨(R u45 Z1892 45),Z7032,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z3033 107),Z7777,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z244,Z4803,Z244,Z244⟩,⟨(R u87 Z1190 87),Z6034,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),(R Z7253 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3432⟩,⟨⟨(R u65 Z440 65),Z5055,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1415 26),(R Z6480 u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u49 Z2491 49),(R Z7411 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3710⟩,⟨⟨(R Z749 u16 16),Z5276,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1626,Z6908,Z1626,Z1626⟩,⟨Z2678,(R Z7569 u88 88),Z2678,Z2678⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4586,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1067 u29 29),Z5706,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2020,Z7141,Z2020,Z2020⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4873,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1224 u23 23) u56 56),Z6176,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2243 43),(R Z7305 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3488⟩,⟨⟨(R u43 Z522 43),(R Z5099 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1431,(R Z6752 u88 88),Z1431,Z1431⟩,⟨(R u49 Z2524 49),(R Z7432 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5320,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6928 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7608,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z161,Z4664,Z161,Z161⟩,⟨Z1102,(R Z5774 u112 112),Z1102,Z1102⟩,⟨Z2058,(R Z7190 u88 88),Z2058,Z2058⟩,(R u64 Z3215 64)⟩,⟨⟨Z353,(R Z4920 u78 78),Z353,Z353⟩,⟨(R u26 Z1316 26),(R Z6302 u88 88),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2300 45),(R (R Z7335 u16 16) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3564⟩,⟨⟨(R Z590 u16 16),(R Z5156 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1530 26),Z6801,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2558 113),Z7454,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩,⟨⟨(R Z933 u90 90),(R Z5385 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1784,Z6960,Z1784,Z1784⟩,⟨(R u120 Z2819 120),(R Z7653 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z5472,Z995,Z995⟩,⟨Z1876,(R Z6997 u92 92),Z1876,Z1876⟩,⟨Z2946,(R Z7734 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z192,(R (R Z4763 u78 78) u112 112),Z192,Z192⟩,⟨Z1140,(R Z5846 u112 112),Z1140,Z1140⟩,⟨Z2200,(R Z7233 u88 88),Z2200,Z2200⟩,Z3351⟩,⟨⟨Z390,Z5014,Z390,Z390⟩,⟨Z1384,Z6428,Z1384,Z1384⟩,⟨(R u45 Z2338 45),(R Z7365 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3654⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5217 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1608,Z6869,Z1608,Z1608⟩,⟨(R u120 Z2659 120),(R Z7525 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,(R Z5667 u112 112),Z1019,Z1019⟩,⟨(R Z1939 u102 102),(R Z7062 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u107 Z3042 107),Z7787,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z263,Z4839,Z263,Z263⟩,⟨(R u87 Z1194 87),Z6043,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),Z7263,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3451⟩,⟨⟨Z472,(R (R Z5065 u78 78) u102 102),Z472,Z472⟩,⟨Z1419,(R Z6538 u92 92),Z1419,Z1419⟩,⟨(R u113 Z2507 113),Z7415,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩,⟨⟨Z773,(R (R Z5287 u102 102) u112 112),Z773,Z773⟩,⟨(R u64 Z1632 64),Z6914,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2708 113),(R Z7574 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4600,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z5756 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2032,(R Z7175 u16 16),Z2032,Z2032⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z309,(R Z4880 u102 102),Z309,Z309⟩,⟨Z1254,(R Z6196 u92 92),Z1254,Z1254⟩,⟨(R u43 Z2247 43),(R Z7311 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3496⟩,⟨⟨(R u107 Z547 107),(R (R Z5130 u78 78) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1494 93),(R (R Z6767 u16 16) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),Z7437,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5326,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R Z6934 u88 88),Z1731,Z1731⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7635 u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨Z166,Z4684,Z166,Z166⟩,⟨Z1106,Z5787,Z1106,Z1106⟩,⟨Z2067,Z7194,Z2067,Z2067⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z359,Z4937,Z359,Z359⟩,⟨(R u26 Z1320 26),(R Z6312 u92 92),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2310 45),(R (R Z7339 u16 16) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3575⟩,⟨⟨Z596,(R (R Z5166 u78 78) u102 102),Z596,Z596⟩,⟨(R u93 Z1547 93),(R Z6820 u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2588 49),Z7458,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3858⟩,⟨⟨(R Z958 u23 23),(R Z5398 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1818 107),Z6967,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7657 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(R Z4236 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4348,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z5487 u102 102),Z999,Z999⟩,⟨Z1883,Z7002,Z1883,Z1883⟩,⟨(R u126 Z2983 126),(R Z7739 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4783,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),Z5861,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2204,Z7239,Z2204,Z2204⟩,Z3372⟩,⟨⟨(R Z400 u88 88),Z5020,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1403,Z6442,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7399 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3674⟩,⟨⟨(R Z694 u16 16),(R Z5253 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6885 u16 16),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u120 Z2665 120),Z7533,(R u120 Z2665 120),(R u120 Z2665 120)⟩,(R Z4020 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4560 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5679,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,Z7098,Z1962,Z1962⟩,Z3052⟩,⟨⟨Z271,Z4861,Z271,Z271⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6054 u88 88),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2235 107),(R Z7294 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3456⟩,⟨⟨Z500,(R Z5073 u78 78),Z500,Z500⟩,⟨Z1423,(R Z6554 u92 92),Z1423,Z1423⟩,⟨(R u113 Z2512 113),Z7421,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩,⟨⟨Z808,Z5302,Z808,Z808⟩,⟨(R u64 Z1640 64),(R (R Z6920 u16 16) u88 88),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2720 113),Z7586,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4624 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R Z5762 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2047,(R Z7179 u16 16),Z2047,Z2047⟩,(R u126 Z3203 126)⟩,⟨⟨(R u87 Z332 87),Z4891,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1308 26),(R Z6242 u16 16),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2252 43),(R Z7323 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3506⟩,⟨⟨(R u107 Z557 107),(R Z5135 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1503 93),Z6779,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2550 113),Z7441,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3810⟩,⟨⟨Z883,Z5360,Z883,Z883⟩,⟨Z1755,Z6938,Z1755,Z1755⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7643 u88 88) u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4706 u112 112),Z176,Z176⟩,⟨Z1110,(R Z5808 u112 112),Z1110,Z1110⟩,⟨(R u120 Z2094 120),Z7200,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u64 Z3271 64)⟩,⟨⟨Z366,Z4949,Z366,Z366⟩,⟨(R u26 Z1324 26),Z6328,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2315 109),(R Z7347 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3616⟩,⟨⟨Z613,(R Z5175 u78 78),Z613,Z613⟩,⟨Z1572,Z6833,Z1572,Z1572⟩,⟨(R u113 Z2605 113),Z7477,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩,⟨⟨(R u87 Z969 87),(R Z5411 u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1838,(R Z6973 u88 88),Z1838,Z1838⟩,⟨(R u120 Z2869 120),(R Z7688 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4366,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z5498,Z1003,Z1003⟩,⟨Z1887,Z7006,Z1887,Z1887⟩,⟨(R u43 Z3009 43),Z7769,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z226 65),Z4792,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1186 87),(R Z5984 u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2216 43),(R Z7248 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3380⟩,⟨⟨(R Z404 u88 88),(R Z5042 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1409 u92 92),(R Z6458 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7403,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3684⟩,⟨⟨Z724,(R Z5269 u102 102),Z724,Z724⟩,⟨(R u87 Z1616 87),Z6904,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u120 Z2671 120),Z7544,(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4570 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z5693 u112 112),Z1042,Z1042⟩,⟨Z1996,Z7137,Z1996,Z1996⟩,(R u64 Z3070 64)⟩,⟨⟨Z285,Z4867,Z285,Z285⟩,⟨Z1215,Z6066,Z1215,Z1215⟩,⟨(R u107 Z2239 107),(R Z7298 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3463⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5083 u78 78) u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1427 26),Z6725,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2518 113),(R Z7426 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3760⟩,⟨⟨(R (R Z825 u78 78) u112 112),Z5315,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6924 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7598,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4646 u102 102),Z141,Z141⟩,⟨Z1098,Z5768,Z1098,Z1098⟩,⟨Z2051,(R Z7183 u16 16),Z2051,Z2051⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R u87 Z340 87),Z4902,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1312 26),(R Z6264 u16 16),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2276 107),(R Z7330 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3545⟩,⟨⟨Z579,(R Z5150 u78 78),Z579,Z579⟩,⟨(R (R u93 Z1516 93) u125 125),Z6788,(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u113 Z2554 113),(R Z7447 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3816⟩,⟨⟨Z922,Z5376,Z922,Z922⟩,⟨(R Z1778 u102 102),Z6943,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2815 120),(R (R Z7648 u88 88) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4214⟩⟩,⟨⟨⟨Z184,Z4735,Z184,Z184⟩,⟨Z1114,(R Z5825 u102 102),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7217 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3318⟩,⟨⟨(R Z377 u16 16),(R Z4961 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1330 26),Z6342,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 Z2326 109),(R (R Z7354 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨(R Z617 u92 92),(R (R Z5184 u78 78) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1591,Z6848,Z1591,Z1591⟩,⟨Z2626,(R (R Z7502 u88 88) u92 92),Z2626,Z2626⟩,Z3881⟩,⟨⟨Z982,Z5451,Z982,Z982⟩,⟨Z1858,(R Z6977 u88 88),Z1858,Z1858⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7695 u92 92),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,(R Z4296 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25101 ok25101)
