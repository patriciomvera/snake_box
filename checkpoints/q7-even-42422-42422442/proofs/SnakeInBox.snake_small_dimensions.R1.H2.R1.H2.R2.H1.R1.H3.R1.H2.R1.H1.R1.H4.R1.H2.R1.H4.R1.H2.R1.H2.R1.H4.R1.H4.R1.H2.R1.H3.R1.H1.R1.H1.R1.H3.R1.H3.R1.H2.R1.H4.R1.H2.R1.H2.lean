import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s30389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 9371954882630858309662) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 130851011411976) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 134151559610406) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490069641) (lf 1135014319756378152) (lf 13490069641) (lf 13490069641)) (node (lf 4228210727) (lf 9372062992111659581512) (lf 4228210727) (lf 4228210727)) (node (lf 14027432081) (lf 127552744914956) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028083) (lf 8560118010396182773810) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44533509398543) (lf 7526983229984559317008) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515689) (lf 116008409235476) (lf 1515689) (lf 1515689)) (node (lf 1007643) (lf 90170691289124) (lf 1007643) (lf 1007643)) (lf 14020088513050138345532)) (node (node (lf 10551960965571011592206) (lf 1116987273641295900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 1099005867393450088) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 15570567272) (lf 1892515) (lf 1892515)) (lf 3375425))) (node (node (node (lf 1597587) (lf 1008885487811190800) (lf 1597587) (lf 1597587)) (node (lf 15771984011) (lf 9150512894450206359592) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132620) (lf 936836692819181580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 7674692304856976687146) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 1135019269370642508) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 9371900865823608832078) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771141) (lf 846754799298150414) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800691) (lf 8560136028093227171896) (lf 8523800691) (lf 8523800691))) (node (node (lf 114909770817677) (lf 9150359758868735950864) (lf 114909770817677) (lf 114909770817677)) (node (lf 16845791403) (lf 134155385176180) (lf 16845791403) (lf 16845791403)) (node (lf 9224371956932425629850) (lf 936839992696242214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902398014)) (node (node (lf 303139) (lf 954876376337989660) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 828752495148138532) (lf 6778560549) (lf 6778560549)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 116559171977244) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 9298059827641410191404) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 6936741460621285212172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1044932977064558640) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1135023662652096579) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094107685) (lf 1004392885984198664) (lf 4094107685) (lf 4094107685)) (node (lf 974871) (lf 10738630676) (lf 974871) (lf 974871)) (node (lf 13872496543862660726840) (lf 7674728343549600366652) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14295408773) (lf 9298113855443775946768) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 122606686961702) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 103364830920752) (lf 16980353237) (lf 16980353237)) (lf 3375377)) (node (node (lf 1026913085091496068) (lf 7822176178857304195102) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 6272631650169745866760) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 954852741804097566) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884109) (lf 9298167914032467279916) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 8707664920497642422284) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973810384) (lf 936853181466918960) (lf 15973810384) (lf 15973810384))) (node (node (lf 113809185431687) (lf 1144050657881211000) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819308711) (lf 846753701330124812) (lf 12819308711) (lf 12819308711)) (node (lf 8120901705) (lf 6789203541226405904404) (lf 8120901705) (lf 8120901705)) (node (lf 8523833459) (lf 134153572876356) (lf 8523833459) (lf 8523833459))) (node (node (lf 118759605043336) (lf 1134993975837704220) (lf 118759605043336) (lf 118759605043336)) (node (lf 175926021685296) (lf 134154579509296) (lf 175926021685296) (lf 175926021685296)) (node (lf 123709622460577) (lf 12349341752) (lf 123709622460577) (lf 123709622460577)) (lf 3178789)) (node (node (lf 31338833174537) (lf 9298059819944828796958) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772278987) (lf 882780298319101960) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 846767993437683750) (lf 136904835915945) (lf 136904835915945)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 7379472340983537303592) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323589) (lf 6936615359831718608908) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 936842186350526506) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 1144008874291871788) (lf 1006739467) (lf 1006739467)) (node (lf 7449436175) (lf 8265096220299510841420) (lf 7449436175) (lf 7449436175)) (node (lf 15101206673) (lf 134149814779916) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028053) (lf 103366038880306) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44533509398537) (lf 9297870661063897497616) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819341491) (lf 122606553661476) (lf 12819341491) (lf 12819341491)) (node (lf 1810635) (lf 855774099891798052) (lf 1810635) (lf 1810635)) (lf 139105067180221)) (node (node (lf 88521357615247) (lf 927851479636181020) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412634141899923931268) (lf 15839518828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 747687701318516772) (lf 1990851) (lf 1990851)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 1116971880478695440) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 9371900844932887904296) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028331806735) (lf 6272631652368769122316) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 8560145027595900534826) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 1144026468625399884) (lf 42334217707533) (lf 42334217707533)) (node (lf 1990835) (lf 9298276019115222040654) (lf 1990835) (lf 1990835)) (node (lf 134704470204565) (lf 7674692289463813898254) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 8560172056890246201400) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155233932) (lf 7822320286348798918672) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1126004373065121946) (lf 1004396186398179364) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389402717) (lf 11141382182) (lf 8389402717) (lf 8389402717)) (lf 1148555360443678942)) (node (node (lf 1351843) (lf 1144027563506122780) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 87970057420808) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1044925280483147812) (lf 15638241445) (lf 15638241445)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 123151745310748) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 9150503889449974857772) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 93467883945996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 855785088431358000) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401546) (lf 1117015860944044067) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852204069) (lf 1044957718224109576) (lf 7852204069) (lf 7852204069)) (node (lf 2023641) (lf 6789140490831622602772) (lf 2023641) (lf 2023641)) (node (lf 136905641238713) (lf 8560226102284798001212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805747849) (lf 9371954874934276915216) (lf 10805747849) (lf 10805747849)) (node (lf 1040447) (lf 122606955397162) (lf 1040447) (lf 1040447)) (node (lf 778319) (lf 127554087092272) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 11342766215) (lf 9371702681051725103134) (lf 11342766215) (lf 11342766215)) (node (lf 119311039013001) (lf 747672308155727880) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 9002857874867945439268) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 9740205152083120300036) (lf 1116982328389730334) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062952877763674252) (lf 9372080991117006307372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912858316945) (lf 101164465455116) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577896691) (lf 1044942872669356080) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 774698303697944592) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16577454259) (lf 1004407179904008204) (lf 16577454259) (lf 16577454259)) (node (lf 1777877) (lf 6936804515414115024916) (lf 1777877) (lf 1777877)) (node (lf 16980599019) (lf 134154378182736) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579283) (lf 918826688060915740) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 1044957721042681906) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 1062952876890751036) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326245)) (node (node (lf 26940786647049) (lf 9298077834343338311710) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 8560090965708674318344) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 8560090982201348735014) (lf 15638241449) (lf 15638241449)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 8264916056523206393896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323533) (lf 6272559594774731063308) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 11408900138) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 1144024269602144328) (lf 11476770955) (lf 11476770955)) (node (lf 401453) (lf 9150593979034708475980) (lf 401453) (lf 401453)) (node (lf 1728707) (lf 846764700405825550) (lf 1728707) (lf 1728707)) (node (lf 1135043461982863588) (lf 114361155321906) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035389090457605734408) (lf 8264898028930557345808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12685041819) (lf 116010826072120) (lf 12685041819) (lf 12685041819)) (node (lf 2056415) (lf 1062939682751217700) (lf 2056415) (lf 2056415)) (lf 1139548161054703836)) (node (node (lf 999903581619609754) (lf 1135017065582231580) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5302198343) (lf 5239505895649074839560) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 765702099828031524) (lf 7315726437) (lf 7315726437)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 92369915805724) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 9298275998224501112872) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 8707601870102859120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484301) (lf 107763548586026) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136196747268) (lf 1135020368882270286) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825623061) (lf 9371954912317672259668) (lf 3825623061) (lf 3825623061)) (node (lf 9003002017000365523092) (lf 134149948997646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 8781695115361749106744) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 8265060158517142978576) (lf 12013707411) (lf 12013707411)) (node (lf 499757) (lf 950362886474530852) (lf 499757) (lf 499757)) (node (lf 6241820701) (lf 882798996190953514) (lf 6241820701) (lf 6241820701)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 1144030862041055260) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 855771899257929736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 6789203550022498926628) (lf 16443547845) (lf 16443547845)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 136352529055772) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 9150512896649229615148) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 855760899175481356) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960233) (lf 12348489776) (lf 16040960233) (lf 16040960233))) (node (node (lf 2080514063) (lf 1135030259721961507) (lf 2080514063) (lf 2080514063)) (node (lf 7852236821) (lf 116009215295500) (lf 7852236821) (lf 7852236821)) (node (lf 2023647) (lf 765693303735009300) (lf 2023647) (lf 2023647)) (node (lf 1121531563521802424) (lf 129754989428796) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 756691601501437980) (lf 14563844233) (lf 14563844233)) (node (lf 2089151) (lf 14966669354) (lf 2089151) (lf 2089151)) (node (lf 1827023) (lf 846774597218435122) (lf 1827023) (lf 1827023)) (lf 3473693)) (node (node (lf 1384489) (lf 7822194193255813709854) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 765686706665242632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 114360215797796) (lf 66527500509225) (lf 66527500509225)) (lf 3195235))) (node (node (node (lf 13490004103) (lf 1144003926154002462) (lf 13490004103) (lf 13490004103)) (node (lf 3288686607) (lf 7822347338732888768584) (lf 3288686607) (lf 3288686607)) (node (lf 15101206735) (lf 9002857861673805905932) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 13959299120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394321764486) (lf 954842291477118992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135252279705766) (lf 950340894765252622) (lf 135252279705766) (lf 135252279705766)) (node (lf 16711885001) (lf 9002857866071852417044) (lf 16711885001) (lf 16711885001)) (node (lf 2089211) (lf 134156257230956) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 1116985074618007580) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 1062965522885083192) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 12751994942) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 57727112224777) (lf 9150512888952648220702) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 7674692286165279014920) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016073) (lf 101166210285606) (lf 16712016073) (lf 16712016073)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 900827137522073616) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9150485872852442087464) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 81373255860236) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 6936804527508742930474) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 1117004865827602467) (lf 13624270987) (lf 13624270987)) (node (lf 401425) (lf 9372062994310682837068) (lf 401425) (lf 401425)) (node (lf 64327135043605) (lf 10738581518) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 129754318340146) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114908697059465) (lf 7527046280379342618640) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819259563) (lf 127557510103144) (lf 12819259563) (lf 12819259563)) (node (lf 1728667) (lf 91270202916902) (lf 1728667) (lf 1728667)) (lf 9335178535360133824700)) (node (node (lf 15100813471) (lf 1008918473160097820) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 76974940848136) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 8560054952304818077732) (lf 7852630117) (lf 7852630117)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 109964249595932) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 7600959372857044434988) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 91268860657676) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 9003056036550084984874) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 1008922871206674499) (lf 112711552835723) (lf 112711552835723)) (node (lf 7852236851) (lf 9298276029010826690656) (lf 7852236851) (lf 7852236851)) (node (lf 974931) (lf 828750302298963988) (lf 974931) (lf 974931)) (node (lf 66528306077753) (lf 134152767569976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946329093) (lf 8265069165716397735952) (lf 1946329093) (lf 1946329093)) (node (lf 8389107757) (lf 1071972720797663268) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1098971778305130538) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 125905692598437) (lf 1135043453861691420) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 1062937482117349384) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 6936804524210208047140) (lf 7449944167) (lf 7449944167)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 139651063988252) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 9150539918246993887276) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 1062926485121531916) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 1044938474622779440) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5301854223) (lf 1144037463741677664) (lf 5301854223) (lf 5301854223)) (node (lf 11363716799950965997588) (lf 1004393985764278284) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 5973385289) (lf 828743699055116308) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 134153170223166) (lf 2056315) (lf 2056315))) (node (node (lf 14564139169) (lf 927828389891653660) (lf 14564139169) (lf 14564139169)) (node (lf 4094107697) (lf 122608163455024) (lf 4094107697) (lf 4094107697)) (node (lf 12986944728738600517712) (lf 846777895753318456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 57727112241189) (lf 9371720695450234617886) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 93467615510536) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757233557544) (lf 130852890460196) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3211625))) (node (node (node (lf 110510650499205) (lf 954870334661230632) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449485351) (lf 9298113886230101524552) (lf 7449485351) (lf 7449485351)) (node (lf 14027432137) (lf 8707745985290935238668) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 15838576688) (lf 8389599349) (lf 8389599349))) (node (node (lf 26939175854093) (lf 1143993478645252112) (lf 26939175854093) (lf 26939175854093)) (node (lf 466985) (lf 950362884998135822) (lf 466985) (lf 466985)) (node (lf 1007709) (lf 129752305074196) (lf 1007709) (lf 1007709)) (lf 68727329366077)) (node (node (lf 10478164998020038606860) (lf 918828887084204060) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747322053) (lf 14161510460) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 13959954512) (lf 1876131) (lf 1876131)) (lf 3424565)) (node (node (lf 57728185999369) (lf 9298113863140357341214) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 107761266884616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 9298275992726942973982) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 134149546344456) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 801734195516145706) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261177481) (lf 918841537910636588) (lf 110512261177481) (lf 110512261177481)) (node (lf 2886000655) (lf 9372081006510169096264) (lf 2886000655) (lf 2886000655)) (node (lf 15101206729) (lf 9003074034455920082956) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320661) (lf 9002839868166017318962) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175837705) (lf 7822131135164449013776) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622825) (lf 1062965520469164052) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608356753915930) (lf 801730904363253796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088509751603462204)) (node (node (lf 10551960982613777399830) (lf 1135001672419213340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 15570985064) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 15839002732) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 1008913528579162128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 8265096200508301541416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854107422429315212) (lf 1044923083876270092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 8560136020396645777450) (lf 15906726061) (lf 15906726061))) (node (node (lf 42333143932939) (lf 1144026463994478627) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 9150593980134220103758) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 936826793187737614) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800679) (lf 9002857885863061717048) (lf 8523800679) (lf 8523800679))) (node (node (lf 114909770817673) (lf 9297933711458680799248) (lf 114909770817673) (lf 114909770817673)) (node (lf 855787295240175770) (lf 1728672) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 1044926383753330726) (lf 1810525) (lf 1810525)) (lf 14093884496544365527102)) (node (node (lf 319523) (lf 1008919572671741980) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 738678308946083848) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 846766893926055972) (lf 15906709733) (lf 15906709733)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 116561319460892) (lf 13221601413) (lf 13221601413)) (node (lf 59927477755949) (lf 9371846803936382615596) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191291231262545068174) (lf 7231889365801174908940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 1062947375842476080) (lf 8523735119) (lf 8523735119))) (node (node (lf 774698310208405636) (lf 1135023667417153620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094107669) (lf 1004393985495842824) (lf 4094107669) (lf 4094107669)) (node (lf 1777875) (lf 6272631656766815633428) (lf 1777875) (lf 1777875)) (node (lf 13872496542763149099064) (lf 8560172059089269456956) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 116558232961156) (lf 9371900831738748370960) (lf 116558232961156) (lf 116558232961156)) (node (lf 16912982188) (lf 1004403883113906214) (lf 16912982188) (lf 16912982188)) (node (lf 16980353229) (lf 104464342564912) (lf 16980353229) (lf 16980353229)) (lf 3408145)) (node (node (lf 1026915284114751620) (lf 8264898036627138740254) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 738665108900970504) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 7674692301558441803812) (lf 15638257831) (lf 15638257831)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 954870333990141982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 9371954890327439704108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858317001) (lf 97865930522636) (lf 114912858317001) (lf 114912858317001)) (node (lf 15839592656) (lf 1044939574134423600) (lf 15839592656) (lf 15839592656))) (node (node (lf 113810124972175) (lf 1144052856904466556) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577454265) (lf 950362884863918092) (lf 16577454265) (lf 16577454265)) (node (lf 15101272277) (lf 6936777493816350752788) (lf 15101272277) (lf 15101272277)) (node (lf 8523833451) (lf 127557308317776) (lf 8523833451) (lf 8523833451))) (node (node (lf 118759605141640) (lf 1144001175226662940) (lf 118759605141640) (lf 118759605141640)) (node (lf 175926021652528) (lf 1728560) (lf 175926021652528) (lf 175926021652528)) (node (lf 1013431976714764496) (lf 882808891795603516) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195173)) (node (node (lf 57728185999399) (lf 9371846796239801221150) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 936823494652854280) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 855775192826642470) (lf 128108608430249) (lf 128108608430249)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 7527046293573482151976) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 7674485122781442850828) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 1044928579018031146) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 918844288233209928) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567661961230) (lf 9150539935839179931724) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8265082710607389065360) (lf 765699907113009166) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905641205973) (lf 8560172053591711318066) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035389073414974177288) (lf 9371657637358869921808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819341483) (lf 14161281072) (lf 12819341483) (lf 12819341483)) (node (lf 2056413) (lf 882795697656070180) (lf 2056413) (lf 2056413)) (lf 139104664527037)) (node (node (lf 105014166282395) (lf 954873077803057180) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670170696942895236) (lf 15973736558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 6789149506826970382372) (lf 1990819) (lf 1990819)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 1116999919636250640) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 9150593959243499175976) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 738667307924226060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 104465013653546) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217805837) (lf 954876383787122766) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 9372062995410194464846) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406084) (lf 103363622961166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040055) (lf 107764488110136) (lf 2040055) (lf 2040055))) (node (node (lf 936836693155233928) (lf 9150485859658302554128) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126003272882405530) (lf 116009482977316) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321693) (lf 93469226172458) (lf 6510321693) (lf 6510321693)) (lf 1148555360443547838)) (node (node (lf 1368227) (lf 1008922871206674460) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 801728703729385480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1062939679261065252) (lf 16443613413) (lf 16443613413)) (lf 3539279))) (node (node (node (lf 7231862348606289805445) (lf 123158389325852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 9298077842039919706156) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 801717702841729036) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 1044936275599491120) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891447050372) (lf 1117015863829921888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852204053) (lf 14161084424) (lf 7852204053) (lf 7852204053)) (node (lf 1728711) (lf 6936714443421567451156) (lf 1728711) (lf 1728711)) (node (lf 136905641107641) (lf 114361826410556) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416458901) (lf 9298275985030361579536) (lf 12416458901) (lf 12416458901)) (node (lf 8523341855) (lf 1004406082405629994) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 129753110380592) (lf 1040479) (lf 1040479)) (lf 3375389)) (node (node (lf 15503532199) (lf 7379472335485979164702) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769540) (lf 6567788562548890320904) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 103365099356196) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 9731907719) (lf 1116999920575774750) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763625100) (lf 7822338331533634011208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085573321) (lf 7231970430594467725324) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 1062957271447273520) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600770206283894702214) (lf 900799095143366672) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577355943) (lf 1098994316951322636) (lf 16577355943) (lf 16577355943)) (node (lf 15101272265) (lf 9002839851673342902292) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 129757942218856) (lf 2072827) (lf 2072827))) (node (node (lf 10671579275) (lf 927833887449874460) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 14966734898) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 1098981673909780540) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162407)) (node (node (lf 57727649128485) (lf 9371864810638310735902) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 8560117987306438590472) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899593) (lf 97867675353126) (lf 136904835899593) (lf 136904835899593)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 89619861569552) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 9150359772062875484200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 666609713886167052) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 8560090984400371990570) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 927853686511222860) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9298167931624653324364) (lf 3288702993) (lf 3288702993)) (node (lf 1990867) (lf 936836692953399310) (lf 1990867) (lf 1990867)) (node (lf 1135043461982863572) (lf 8781695112063214223410) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 79724190736521) (lf 9150341744470226436112) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873331) (lf 122607895838776) (lf 16845873331) (lf 16845873331)) (node (lf 1826971) (lf 1098968479770247204) (lf 1826971) (lf 1826971)) (lf 1139548161054703804)) (node (node (lf 999903581619609742) (lf 1144024264971190300) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13893181639) (lf 720652915320127496) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 6789167521225479897124) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 94568939094044) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 9372062974519473537064) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 9002749775282748817420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 8560226092389193351210) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017453136398098436) (lf 1144027568137027662) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7852204083) (lf 9298276022413756923988) (lf 7852204083) (lf 7852204083)) (node (lf 729159) (lf 747685509006147604) (lf 729159) (lf 729159)) (node (lf 2089207) (lf 9003056044246666379320) (lf 2089207) (lf 2089207))) (node (node (lf 945853788618653843) (lf 9150503874056812068880) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 499741) (lf 1004406082002976804) (lf 499741) (lf 499741)) (node (lf 8389369933) (lf 936842191719497770) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 3020234789) (lf 1117015860944044060) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147973) (lf 882793497022201864) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 6936777502612443775012) (lf 16443547813) (lf 16443547813)) (lf 3424597))) (node (node (node (lf 11208302727) (lf 138549404860444) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 9298086849239174463532) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 882782497342357516) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960209) (lf 855787287454646320) (lf 16040960209) (lf 16040960209))) (node (node (lf 43432789811215) (lf 1135030259721961539) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852040213) (lf 950349690724188172) (lf 7852040213) (lf 7852040213)) (node (lf 2023623) (lf 6789167512429386874900) (lf 2023623) (lf 2023623)) (node (lf 9187586568371679461560) (lf 134153036005436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139157) (lf 774706000279355420) (lf 14564139157) (lf 14564139157)) (node (lf 17114325151) (lf 116010825220144) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 1044932980823097394) (lf 2089183) (lf 2089183)) (lf 3490077)) (node (node (lf 26940786663461) (lf 8264916051025648255006) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 7231889363602151653384) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757368004648) (lf 127554355527716) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 1144021518340046878) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449485355) (lf 9150512912042392404040) (lf 7449485355) (lf 7449485355)) (node (lf 123709085573265) (lf 103363488743436) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 1099005860212703280) (lf 2007157) (lf 2007157))) (node (node (lf 927828394254614662) (lf 1008885487810871312) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135252682408102) (lf 122606285078542) (lf 135252682408102) (lf 135252682408102)) (node (lf 1777865) (lf 103364025614356) (lf 1777865) (lf 1777865)) (node (lf 2056435) (lf 134156391448686) (lf 2056435) (lf 2056435))) (node (node (lf 10478020865789331144716) (lf 1134999473395925020) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681079912863791333380) (lf 14966784056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1062957274937262148) (lf 1925349) (lf 1925349)) (lf 3522863)) (node (node (lf 31339370061833) (lf 9298086841542593069086) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 8560136001704948105224) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016041) (lf 8560136018197622521894) (lf 16712016041) (lf 16712016041)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 918841536031588368) (lf 1335435) (lf 1335435)) (node (lf 10994736873683535806474) (lf 7822338313941447966760) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132676) (lf 765699906978791436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 8560118005998136262698) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 1117004868713644108) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 9372081008709192351820) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632900) (lf 91268994875406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 130853829984306) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817679) (lf 7600833256674315042832) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819194011) (lf 127558315409512) (lf 12819194011) (lf 12819194011)) (node (lf 2056395) (lf 828753601639153702) (lf 2056395) (lf 2056395)) (lf 1139544861982818492)) (node (node (lf 123705863954577) (lf 1117004865827602460) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893165191) (lf 720654014831771656) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 8707628904894762926116) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 112161125400604) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 7822320301741961707564) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 765688905688498188) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 127554758180906) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 1008922877850550356) (lf 95117487743109) (lf 95117487743109)) (node (lf 3422855189) (lf 9372063005305799114848) (lf 3422855189) (lf 3422855189)) (node (lf 778263) (lf 846764700808478740) (lf 778263) (lf 778263)) (node (lf 13872496543863466164312) (lf 7674701321951836094524) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5704491029) (lf 9150512881256066826256) (lf 5704491029) (lf 5704491029)) (node (lf 8389107741) (lf 14161313828) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 11409817642) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 774711505958748292) (lf 1144050653250650140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119311039013061) (lf 1098966279136378888) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 8560118002699601379364) (lf 7047274535) (lf 7047274535)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 900827138461597726) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9298113870836938735660) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 1098955282677366796) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973843176) (lf 1062952873400696880) (lf 15973843176) (lf 15973843176))) (node (node (lf 87420906365067) (lf 1135043456478969976) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819308723) (lf 116007872364556) (lf 12819308723) (lf 12819308723)) (node (lf 8120901717) (lf 846758097833033748) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 114362363281476) (lf 8523849851) (lf 8523849851))) (node (node (lf 101165808386184) (lf 954849988058529820) (lf 101165808386184) (lf 101165808386184)) (node (lf 1441185969646010416) (lf 127558314950704) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1585320401457348696) (lf 1044936279357980728) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473695)) (node (node (lf 31339370061863) (lf 7822320294045380313118) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893214411) (lf 828737101985349640) (lf 13893214411) (lf 13893214411)) (node (lf 16712016103) (lf 134151425392676) (lf 16712016103) (lf 16712016103)) (lf 3309929))) (node (node (node (lf 11342520453) (lf 1008898681950502947) (lf 11342520453) (lf 11342520453)) (node (lf 4228259855) (lf 9371900862525073948744) (lf 4228259855) (lf 4228259855)) (node (lf 114912724066449) (lf 8781532961585907662860) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121131109) (lf 15972810800) (lf 8121131109) (lf 8121131109))) (node (node (lf 44531361898509) (lf 6198817656675055681552) (lf 44531361898509) (lf 44531361898509)) (node (lf 991289) (lf 1071979316391034894) (lf 991289) (lf 991289)) (node (lf 761883) (lf 134150351650836) (lf 761883) (lf 761883)) (lf 14020088513050675347548)) (node (node (lf 10478164998020038557708) (lf 927836086473162780) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125907840344261) (lf 14966816828) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 1062977066146562152) (lf 1925351) (lf 1925351)) (lf 3506485)) (node (node (lf 101716168335525) (lf 9371900839435329765406) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082885) (lf 114358336749576) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 9003056034351061729318) (lf 7449976939) (lf 7449976939)) (lf 3391869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 9372062969021915398174) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 720654015100207116) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 828755793683021866) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490266249) (lf 1116987276527599660) (lf 13490266249) (lf 13490266249)) (node (lf 7449436199) (lf 7822347340931912024140) (lf 7449436199) (lf 7449436199)) (node (lf 123709085524113) (lf 129751768203276) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664576213) (lf 101167015591986) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 8264852992934283558928) (lf 44531361882121) (lf 44531361882121)) (node (lf 2039993) (lf 14161182740) (lf 2039993) (lf 2039993)) (node (lf 1827037) (lf 828752502127525924) (lf 1827037) (lf 1827037)) (lf 139105067245805)) (node (node (lf 10551960982613777399822) (lf 1144008871808172060) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 15571083368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 15973220462) (lf 1925315) (lf 1925315)) (lf 3440961))) (node (node (node (lf 872488965) (lf 1116971880478433296) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9150539916047970631720) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1062937482385784844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 8707709972986590625834) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957921293) (lf 1144026466477916236) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378164161560985618) (lf 9298167932724164952142) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 121510330671253) (lf 9529851918) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 103366441533496) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 9371720687753653223440) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126004373065187498) (lf 1826976) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1062940782262845478) (lf 6510321749) (lf 6510321749)) (lf 14093884494345342271550)) (node (node (lf 352291) (lf 1117005965339246620) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 747685508200841224) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 855774093315014692) (lf 16443580645) (lf 16443580645)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 123151745048604) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 7600977387255553949740) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 8707628891700623392780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 11945787440) (lf 17114718443) (lf 17114718443))) (node (node (lf 918813498284261508) (lf 1144030864524427348) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852236857) (lf 122604673695752) (lf 7852236857) (lf 7852236857)) (node (lf 1827033) (lf 738671705970737172) (lf 1827033) (lf 1827033)) (node (lf 136905775554793) (lf 8707746011679214305340) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080563219) (lf 9150593946049359642640) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 1044957720237375526) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 107762877497392) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3440913)) (node (node (lf 1368103) (lf 9150341752166807830558) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 8560136017098110894116) (lf 16040911047) (lf 16040911047)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 1008895937332641822) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 9298276000423524368428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085573325) (lf 8560117989505461846028) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 12751192112) (lf 1990771) (lf 1990771))) (node (node (lf 113810124955787) (lf 711647907975233552) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577405095) (lf 1004406080392364044) (lf 16577405095) (lf 16577405095)) (node (lf 14564368585) (lf 9002812830075578630164) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 129756331606096) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 774711497837576220) (lf 1269787) (lf 1269787)) (node (lf 175925887434800) (lf 1826864) (lf 175925887434800) (lf 175925887434800)) (node (lf 8302034753247350751392) (lf 936852087324147772) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227941)) (node (node (lf 57727112241161) (lf 7822338308443889827870) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 1044909887320358920) (lf 15772246155) (lf 15772246155)) (node (lf 16712016101) (lf 1044926379994775590) (lf 16712016101) (lf 16712016101)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 7600833269868454576168) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960662733) (lf 78074720927756) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 1062942977795948586) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 927851487487967304) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661928462) (lf 9298113888429124780108) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 696403) (lf 87970460073998) (lf 696403) (lf 696403)) (node (lf 139104664461525) (lf 107764085456946) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035389090457605750796) (lf 6346436645261274316816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819341467) (lf 14966587440) (lf 12819341467) (lf 12819341467)) (node (lf 1810587) (lf 936838893184614436) (lf 1810587) (lf 1810587)) (lf 139104664395965)) (node (node (lf 105014166282383) (lf 1008916274136809500) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172895966150788) (lf 16376291444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 89620801110044) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 9298167911833444024360) (lf 59926672416811) (lf 59926672416811)) (node (lf 100948774286038799349235726) (lf 6789140486433576091660) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 7674728333653995716650) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 1008919579315667022) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094107699) (lf 9150593983432754987092) (lf 4094107699) (lf 4094107699)) (node (lf 8117540287063797563540) (lf 8560145012202737745934) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 8560226100085774745656) (lf 17114783987) (lf 17114783987))) (node (node (lf 936836693155217544) (lf 9371846788543219826704) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126004372394033306) (lf 122606552743972) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241820749) (lf 801734202898137130) (lf 6241820749) (lf 6241820749)) (lf 1148555359906676926)) (node (node (lf 1400995) (lf 1117009263874179100) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 828750301493657608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1098968476816900132) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 1006706695) (lf 136347495194652) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 9371864818334892130348) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523156041) (lf 828739301008605196) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 1062950674377408560) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401540) (lf 1117015860944044099) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4093943829) (lf 14966390792) (lf 4093943829) (lf 4093943829)) (node (lf 2023635) (lf 9002749779680795328532) (lf 2023635) (lf 2023635)) (node (lf 1121531563521933528) (lf 127555966140476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563942549) (lf 9372062961325334003728) (lf 14563942549) (lf 14563942549)) (node (lf 8523341855) (lf 1071979318270083114) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 134151156957232) (lf 778271) (lf 778271)) (lf 3391773)) (node (node (lf 15503515783) (lf 7527046288075924013086) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 8560036922513145774088) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 104464611000356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 1134996726899245086) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288686631) (lf 9150503904843137646664) (lf 3288686631) (lf 3288686631)) (node (lf 14027448521) (lf 7674692288364302270476) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 13153894448) (lf 16443662515) (lf 16443662515))) (node (node (lf 927820697673220230) (lf 918813493921284112) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 104465954128038) (lf 14161117196) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711950553) (lf 101165002326036) (lf 16711950553) (lf 16711950553)) (node (lf 17114816755) (lf 130857453863016) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302683) (lf 954855485616750620) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 950363987328352312) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 12617777212) (lf 843877) (lf 843877)) (lf 3162411)) (node (node (lf 31338833158153) (lf 7822347315643144585246) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 101164197019656) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 6936804525309719674918) (lf 136904835899561) (lf 136904835899561)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 107212047613968) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 9297933724652820332584) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121509793800333) (lf 6936642381429482881036) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 8707664936990316838954) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403045515) (lf 954875282128011340) (lf 10403045515) (lf 10403045515)) (node (lf 401449) (lf 9371954907919625748556) (lf 401449) (lf 401449)) (node (lf 1728659) (lf 1044923084010487822) (lf 1728659) (lf 1728659)) (node (lf 1117027414004498644) (lf 9003056040948131495986) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88520417992845) (lf 9371702673355143708688) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684976283) (lf 122608298491966) (lf 12684976283) (lf 12684976283)) (node (lf 1728715) (lf 11007164452) (lf 1728715) (lf 1728715)) (lf 1139548161054572732)) (node (node (lf 999903581552459918) (lf 927853678659469340) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503794375) (lf 630578717843881992) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 6936741473815424745508) (lf 7047258181) (lf 7047258181)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 107213926793244) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898317) (lf 9372080988917983051816) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967755) (lf 90169349013516) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906480301) (lf 114360618450986) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743115) (lf 1008922871206674467) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094058533) (lf 9372062998708729348180) (lf 4094058533) (lf 4094058533)) (node (lf 974937) (lf 765699907515662356) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 129754720993336) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 9371864802941729341456) (lf 1220629) (lf 1220629)) (node (lf 1024061) (lf 1044957720103157796) (lf 1024061) (lf 1024061)) (node (lf 6241755165) (lf 1044928582776586282) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 1135030259721961500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 936836692550746120) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 9002812838871671652388) (lf 15369543845) (lf 15369543845)) (lf 3473749))) (node (node (node (lf 13355786375) (lf 138551552344092) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059277) (lf 9371873825534146887724) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 936825693676109836) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040927441) (lf 882808885621522480) (lf 16040927441) (lf 16040927441))) (node (node (lf 5301739535) (lf 1135030264486920288) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966112292) (lf 1004392886252634124) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1108007568621060294) (lf 8707628896098669903892) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1121531562716496056) (lf 114361960628286) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416458889) (lf 900806791724777500) (lf 12416458889) (lf 12416458889)) (node (lf 17114325151) (lf 122607894986800) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 1098976176351641650) (lf 1826975) (lf 1826975)) (lf 3522845)) (node (node (lf 31338833174565) (lf 9150359766565317345310) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 7674611221371986198536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 8781713118765142343716) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342691))) (node (node (node (lf 9731907717) (lf 774711505823563816) (lf 9731907717) (lf 9731907717)) (node (lf 4228259879) (lf 8265096218100487585864) (lf 4228259879) (lf 4228259879)) (node (lf 14027448465) (lf 104463000387596) (lf 14027448465) (lf 14027448465)) (node (lf 8121131123) (lf 15570108464) (lf 8121131123) (lf 8121131123))) (node (node (lf 1187857) (lf 1116971880478375952) (lf 1187857) (lf 1187857)) (node (lf 135252682358950) (lf 1004396184921784334) (lf 135252682358950) (lf 135252682358950)) (node (lf 2040025) (lf 104463537258516) (lf 2040025) (lf 2040025)) (lf 2056427)) (node (node (lf 10478164980977407000588) (lf 1144006672784883740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 950363987596787772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 13154648132) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 57728186064937) (lf 8265096195010743402526) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 103363220307976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 104464745218086) (lf 15638012073) (lf 15638012073)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 1008885487810928656) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 8265060171711282511912) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 87970325856268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 8707691958588081111082) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624500363) (lf 1117004865827602499) (lf 13624500363) (lf 13624500363)) (node (lf 26941055115281) (lf 9150539936938691559502) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 8560054940210190172174) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 134152364916786) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520417976457) (lf 7822194185559232315408) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845889707) (lf 129756533358700) (lf 16845889707) (lf 16845889707)) (node (lf 1663131) (lf 846768000148668454) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 15100813457) (lf 1135019264605519900) (lf 15100813457) (lf 15100813457)) (node (lf 15503777927) (lf 639585917098639368) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 9002776810074652622884) (lf 7315693605) (lf 7315693605)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 112163272884252) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 6567806579146423091212) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 129753781469226) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787525) (lf 1117009268907638868) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852154917) (lf 9372081019704308629600) (lf 7852154917) (lf 7852154917)) (node (lf 974919) (lf 1044923084413141012) (lf 974919) (lf 974919)) (node (lf 13872496543863466164280) (lf 8707718990081450033212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5704425477) (lf 8265096187314162008080) (lf 5704425477) (lf 5704425477)) (node (lf 4094009373) (lf 14966620196) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 97867272699952) (lf 16980386013) (lf 16980386013)) (lf 3293453)) (node (node (lf 1026915284316102818) (lf 1144052852273938460) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 10738532360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 8707691955289546227748) (lf 16040927463) (lf 16040927463)) (lf 3391835))) (node (node (node (lf 891803995215036551) (lf 918841536971112478) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 130304812884133) (lf 9371900847131911159852) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 9395634188) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 1098981670956531760) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 113809185431691) (lf 1135043458626453624) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416606375) (lf 122604942131212) (lf 12416606375) (lf 12416606375)) (node (lf 6510288969) (lf 1062930883168043028) (lf 6510288969) (lf 6510288969)) (node (lf 8389615731) (lf 129755526299716) (lf 8389615731) (lf 8389615731))) (node (node (lf 118757994430600) (lf 1008893184392282140) (lf 118757994430600) (lf 118757994430600)) (node (lf 1441185969646010416) (lf 129756532932656) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1585320401457348688) (lf 1071957877122252856) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490079)) (node (node (lf 26940786663433) (lf 8265042151815214858270) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 846751500763267080) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 93469628776486) (lf 15638257865) (lf 15638257865)) (lf 3342697))) (node (node (node (lf 13490004101) (lf 1008898681950724136) (lf 13490004101) (lf 13490004101)) (node (lf 7449600049) (lf 9150593976835685220424) (lf 7449600049) (lf 7449600049)) (node (lf 15101206733) (lf 107761535320076) (lf 15101206733) (lf 15101206733)) (node (lf 8121131093) (lf 16375513136) (lf 8121131093) (lf 8121131093))) (node (node (lf 26939175854089) (lf 6346391609265000529936) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 1098994317085540366) (lf 8120639529) (lf 8120639529)) (node (lf 1007691) (lf 747687708834709540) (lf 1007691) (lf 1007691)) (lf 14020088513050675347516)) (node (node (lf 1302559) (lf 954857684640038940) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 14966833214) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1071984265401319528) (lf 1990887) (lf 1990887)) (lf 3522869)) (node (node (lf 92919941079177) (lf 9150593953745941037086) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323595) (lf 9003056017858387312648) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 127554489745446) (lf 7315742795) (lf 7315742795)) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9372080983420424912926) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301381) (lf 639588116121894924) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 846770192460939306) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454313395251101828) (lf 1135001675037114412) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228210703) (lf 9150512914241415659596) (lf 4228210703) (lf 4228210703)) (node (lf 14027399313) (lf 130851279847436) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028069) (lf 9002857882564526833714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44533509398541) (lf 9150296708473952649232) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711622825) (lf 14966489108) (lf 16711622825) (lf 16711622825)) (node (lf 1810643) (lf 846766900637040676) (lf 1810643) (lf 1810643)) (lf 139105067245757)) (node (node (lf 10551960982613777367054) (lf 918844280247222300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 1099008065611399276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 16375873652) (lf 1925283) (lf 1925283)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 1116982327450206224) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 9298113868637915480104) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 10738565132) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 103365502009386) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143965709) (lf 1144026463994478659) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466515) (lf 9371954909019137376334) (lf 1466515) (lf 1466515)) (node (lf 134705007206549) (lf 101164599672846) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114800375) (lf 104465953177656) (lf 17114800375) (lf 17114800375))) (node (node (lf 936828446616682632) (lf 7527172381168909221904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126004373065187482) (lf 1004393987374891044) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321741) (lf 1098969579281874982) (lf 6510321741) (lf 6510321741)) (lf 115457101795695841518534718)) (node (node (lf 417827) (lf 1135020364117164060) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 765699906710355976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 936838887815643172) (lf 15638241477) (lf 15638241477)) (lf 3408207))) (node (node (node (lf 13221666949) (lf 123156241842204) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 8265060173910305767468) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 9002776796880513089548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 846777889042399280) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046280383705464964) (lf 1144030866671910996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825508373) (lf 1004403881100640264) (lf 3825508373) (lf 3825508373)) (node (lf 1777863) (lf 6567779561946705330196) (lf 1777863) (lf 1777863)) (node (lf 136905775554745) (lf 107764756545596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2080563207) (lf 9298167898639304491024) (lf 2080563207) (lf 2080563207)) (node (lf 516127) (lf 14966636582) (lf 516127) (lf 516127)) (node (lf 794719) (lf 114359947362352) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 10847144904496058220550) (lf 9297915704756752678942) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 90169080578056) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 8707709969688055742500) (lf 16040911015) (lf 16040911015)) (lf 3473761))) (node (node (node (lf 9740205152083120300038) (lf 1008913529518686238) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062944631225090188) (lf 9372062976718496792620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 8707691942095406694412) (lf 14027448525) (lf 14027448525)) (node (lf 7852679219) (lf 936856480001851440) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124955783) (lf 756683904920027152) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819259559) (lf 950363984375562252) (lf 12819259559) (lf 12819259559)) (node (lf 16711885013) (lf 97866467393556) (lf 16711885013) (lf 16711885013)) (node (lf 16980599027) (lf 130855843250256) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080612379) (lf 900812289282998300) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 1044951123972915250) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 1044938478381236284) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309861)) (node (node (lf 31339370061861) (lf 9150503881753393463326) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 9127198728) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 11140464678) (lf 15638241481) (lf 15638241481)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 828755251310133384) (lf 7822194198753371848744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510062301325) (lf 6051198665889813790732) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 1098971775351783466) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 1117002671837872200) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 9371900864724097204300) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 828750301896310798) (lf 1745107) (lf 1745107)) (node (lf 9298276040563618513108) (lf 8560226096787239862322) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035389090457605750792) (lf 7822176171160722800656) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685041835) (lf 122607493185586) (lf 12685041835) (lf 12685041835)) (node (lf 1827019) (lf 1044925284241702948) (lf 1827019) (lf 1827019)) (lf 139104127525053)) (node (node (lf 999887088878043278) (lf 1117002666804314140) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 16376389748) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 91270471270436) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 107212987154460) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 9371954888128416448552) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 6936714439023520940044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 8560172049193664806954) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098442) (lf 1117005970372755534) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3825623077) (lf 9298167936022699835476) (lf 3825623077) (lf 3825623077)) (node (lf 9003002018649834406036) (lf 114358739402766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023667) (lf 114361557975096) (lf 2023667) (lf 2023667))) (node (node (lf 10403094675) (lf 7822338300747308433424) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1004403882979688484) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 828755800662409258) (lf 8389369941) (lf 8389369941)) (lf 1148553160883421374)) (node (node (lf 1466531) (lf 1135023662652096540) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 846764700003172360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 11006246948) (lf 15906676901) (lf 15906676901)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 136350381572124) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059301) (lf 8265069181109560524844) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 846753699786522636) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 1098979471933243440) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1171471) (lf 1117015865977405536) (lf 1171471) (lf 1171471)) (node (lf 7852236837) (lf 950340894631034892) (lf 7852236837) (lf 7852236837)) (node (lf 1827015) (lf 90169885884436) (lf 1827015) (lf 1827015)) (node (lf 1121531563521933496) (lf 9003074060844199149628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416360585) (lf 9372080975723843518480) (lf 12416360585) (lf 12416360585)) (node (lf 1564831) (lf 14161362986) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 1310768) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 1035920284480454790) (lf 7600833264370896437278) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560226109437932765320) (lf 91268592222216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 107763145932836) (lf 1908841) (lf 1908841)) (lf 3162467))) (node (node (node (lf 11342520455) (lf 1135014319085289502) (lf 11342520455) (lf 11342520455)) (node (lf 4228259883) (lf 9298077857433082495048) (lf 4228259883) (lf 4228259883)) (node (lf 114912858284177) (lf 8707709956493916209164) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 1044949469739221040) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394321764490) (lf 927820693310242832) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135252682408114) (lf 14966423564) (lf 135252682408114) (lf 135252682408114)) (node (lf 1843417) (lf 8707709960891962720276) (lf 1843417) (lf 1843417)) (node (lf 17114816747) (lf 134155988795496) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269907) (lf 1008898681950502940) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 1044957721445335096) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1044939577892864062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 57728185999397) (lf 8265069173412979130398) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 7231970428395444469768) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 8560118003799113007142) (lf 128108474212521) (lf 128108474212521)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 9371720700947792756776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886822541) (lf 8707529812508821061644) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 97867943788586) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 954875284275494988) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 9298276018015710412876) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1098966279539032078) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 127555295051826) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88520417992841) (lf 7379472327789397770256) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845873323) (lf 116011631378500) (lf 16845873323) (lf 16845873323)) (node (lf 2056403) (lf 765703206855852070) (lf 2056403) (lf 2056403)) (lf 1139548160517701820)) (node (node (lf 10805829777) (lf 954875276826345500) (lf 10805829777) (lf 10805829777)) (node (lf 13490512007) (lf 6936606350433440595976) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 7674611236765148987428) (lf 7047258149) (lf 7047258149)) (lf 3375433))) (node (node (node (lf 9463472261) (lf 109962102112284) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723179) (lf 7527172396562072010796) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858300559) (lf 8560036924712169029644) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590605) (lf 8781695107665167712298) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787531) (lf 1008922875703066708) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094058517) (lf 9372081013107238862932) (lf 4094058517) (lf 4094058517)) (node (lf 729111) (lf 87970862727188) (lf 729111) (lf 729111)) (node (lf 2039929) (lf 130854232637496) (lf 2039929) (lf 2039929))) (node (node (lf 1946329107) (lf 7822347307946563190800) (lf 1946329107) (lf 1946329107)) (node (lf 4094009373) (lf 1062965521542905892) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 1062942981286101034) (lf 8389369885) (lf 8389369885)) (lf 3293449)) (node (node (lf 95119098552453) (lf 1144037459110920220) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 1044923083607834632) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 97867541135396) (lf 1892455) (lf 1892455)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 139648916504604) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 8265096202707324796972) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412305) (lf 1044912086343614476) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906709713) (lf 936852081955274800) (lf 15906709713) (lf 15906709713))) (node (node (lf 43432789794827) (lf 1144037461594194016) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363716799950966112276) (lf 950350790235832332) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510288981) (lf 93468420816916) (lf 6510288981) (lf 6510288981)) (node (lf 1121530463204868280) (lf 129755123646526) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942537) (lf 918821190502694940) (lf 14563942537) (lf 14563942537)) (node (lf 4228325425) (lf 116011093688368) (lf 4228325425) (lf 4228325425)) (node (lf 1843297) (lf 11946688562) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 22542605918217) (lf 9297933719155262193694) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8560054936911655288840) (lf 1663051) (lf 1663051)) (node (lf 13282196222757367775272) (lf 129753378816036) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3178857))) (node (node (node (lf 92918464454789) (lf 878296496611885096) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288653839) (lf 9150539933640156676168) (lf 3288653839) (lf 3288653839)) (node (lf 123709085556937) (lf 7674728317161321299980) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867093) (lf 1099008059235991600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 1134986279256293392) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 122605076348942) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 107762072190996) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 10478164998020038606868) (lf 900814488306286620) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115943859833552900) (lf 1062965523153518652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1062963872007028816) (lf 1876163) (lf 1876163)) (lf 3391797)) (node (node (lf 57727649128457) (lf 9150539910550412492830) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 104462731952136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835670185) (lf 8560172046994641551398) (lf 136904835670185) (lf 136904835670185)) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 1008895936393117712) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 7822347321140702724136) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 828750301762093068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484331) (lf 101166478721066) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 1117004870861127756) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 9298113889528636407886) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 93468018163726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 7674692312553558081592) (lf 8121147495) (lf 8121147495))) (node (node (lf 114908697043081) (lf 8264916043329066860560) (lf 114908697043081) (lf 114908697043081)) (node (lf 12013887643) (lf 134154579869812) (lf 12013887643) (lf 12013887643)) (node (lf 2056347) (lf 855775199403425830) (lf 2056347) (lf 2056347)) (lf 14093884496544902529118)) (node (node (lf 123156108132496) (lf 1144026463994478620) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 6936615357632695353352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 93469494558756) (lf 7852564549) (lf 7852564549)) (lf 3539273))) (node (node (node (lf 10000375941) (lf 113262784528412) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 9150485875051465343020) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 6789167508031340363788) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 134151828045866) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1135023662652096547) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852154901) (lf 9372081032898448162936) (lf 7852154901) (lf 7852154901)) (node (lf 581655) (lf 1098966279941685268) (lf 581655) (lf 581655)) (node (lf 13872496543863466033208) (lf 104466221613116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14295408787) (lf 9150539902853831098384) (lf 14295408787) (lf 14295408787)) (node (lf 8389107741) (lf 1004396186532397094) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 101165807632432) (lf 14832804045) (lf 14832804045)) (lf 3326221)) (node (node (lf 8412490009117514285188) (lf 6346436652957855711262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 6125057697579801018376) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 9002839860469435924516) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 1122313) (lf 927848736225869854) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 8560090967907697573900) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843152) (lf 12616958000) (lf 15973843152) (lf 15973843152))) (node (node (lf 87420906365063) (lf 1144050655733727352) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577405107) (lf 950360685840629772) (lf 16577405107) (lf 16577405107)) (node (lf 8120967257) (lf 9932505108) (lf 8120967257) (lf 8120967257)) (node (lf 8389615723) (lf 130855037943876) (lf 8389615723) (lf 8389615723))) (node (node (lf 118759605141652) (lf 1116979577059786780) (lf 118759605141652) (lf 118759605141652)) (node (lf 175926021685304) (lf 130856849883184) (lf 175926021685304) (lf 175926021685304)) (node (lf 1585320401457315920) (lf 1098979474886524984) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847)) (node (node (lf 57727649128487) (lf 9150485867354883948574) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 855758700152225800) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 828753594659766310) (lf 15638257833) (lf 15638257833)) (lf 3178861))) (node (node (node (lf 11342585993) (lf 1134999476013858856) (lf 11342585993) (lf 11342585993)) (node (lf 7449485327) (lf 9371954905720602493000) (lf 7449485327) (lf 7449485327)) (node (lf 123709085556881) (lf 114358605185036) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566549) (lf 6936804531906789441586) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639529) (lf 116009215361044) (lf 8120639529) (lf 8120639529)) (node (lf 614427) (lf 765702107344224292) (lf 614427) (lf 614427)) (lf 14020088513050675216444)) (node (node (lf 17044242358287) (lf 1008900880973791260) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111478853765) (lf 1099005866588143720) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1099005863165591656) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 128104447402149) (lf 9298167906335885885470) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 129751499767816) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p30389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a942c64fa79f4e060a80ec7810f12201c3e587570f92060c27d855a9f473e8c4025003a0061d5a80dc6ef0dda163280cc4930dda19c27fdc75d1ff60d82398c5530de20d4c3985017891e14fc2575015891e12ba809c3790955404623483db0839403e3c48fb30309403624784aaa0171f2c3e450098a7a1c52803c29906c140162a680d1030d3f0e25b855a885310a47e18a168c931a9c2a986810d0e1b943244fbf891a3efa324c7290c8b1914324858c9fb30cd47ec4fc58a963f12801c8070f813f162ad87c1100e1d5c4028fc49fd313d40af4fc98a963fa27e3c7cb0ea605da0b5c16b01b6063a214c42906662592214cfc7137e10a45078fc912c9400677e8fff86be3ff63e48ffb8f961e227fcc3351f3d3fde27885f10da93f2e7e587b09feb1f047f8c80710093fb63758fd38a8618c438b4fc794163f1c7e94fd586763e7a7e3c429141e19cc4b28fbb82763f5a505c34f1413155477f48758f823bf2214c54b0ce61a2450a86db10ea1414291853f0a7225945058a11067e1bfc3fd87fd0eb21f0c4048feb137e10a40cb8fbb0ab921d63448a150ce621d40b2816d137e259443bc537067e3f1a43ac689142a3fb450885290d161a0c273848f0a963f54339887510ee0cd47cf8feb0ff626fc3fe86ab0aaa0d3c3e184d50ab6137450483951e561634290861306513fb63448a150ce6153c4b2833f1fe23fb44df8ff3869e3bfa7f8c33f0a6e06644df81671f8f0d2c7e34fd59faa283c34483428853152c2ae855b089612dc25a84dd0e421c7c50483450c7e3bfc4df81670302033c2148f1114193fbe3908805100e1e041af4fed9fd63cbc5084feb869615347f4c5291f3e3f343fd84b50ffa1f0c2ad4fe78a9e3f027f2c39307a53f8e78c86fe9fc31ff43fd4fdf8ffe1ecc24f4fdd8f6e1f2c40086fe9fb7120c2b547998f621ff43cc4fd98dfe3c6477e47b38fde1eca7eacfc3142e25941978fc9137e155419789651f86285c7e489bf069e3bfc19789651f86285c7e489bf0ce63f527e4c34b1f913f5e2988fd09fab04ec2988fd11fa706645084fd1891a135c24f8fcf8bb23bf27e6c54b0db63e7c39087fb1f971ff44044fc98a9614c4246867302ce04ec0bb874d0e9e1ff43f787590f66060c25b849e9f8f152c36d8f9f0ff61ff43ac88091f8b060c26087209f871bc4353855306a21caa7e0c4ed1f593efe24f87b30fde1d3c0bb4fbd8dfe156c78ccf190ff53eee22e890c9f73140437f4fb78ce61bfa7dac6810d0e16327d9c7cb0eb93ec635586d09f5f1ff43a64fad8a7a159a7d5c6bf1f531f243e587f09f4f0d7c7d2c7571f47201c3c04fa18aa61a9c3954f9f8db61bfa7cec1771f371d5c7ccc8070e953d162a78f449f2f139c36841b5806a06d27cac53f06f212b27c9c0911e8d17262e585c909a93e463788f8f8d661caa7c1c1ab05ca13542e58f829f1b00fc0654f8b8122030a2cfc5b109521a62066c2610b3d0326064800901993e262d886908ac3131c26485609f0f14e42574f858d5613c42fb86d29f07016c0e74f8185d613527bfc0970445167e01f80cb0b3e0d0a7bec00701d11e4e3df87929ef71dac3b04f79880a10642904f778e160d0a7bac4150a413dce2df858c9ee30e5c0114f6f86ce12641ba4f2789ca135236bc0471e4d1b3e36784c90dad3db60b8816f00453dae2dc85d28b3f1c3c3848efa871b0da420b838c86ef0d9c2cf849906ed3be60d48ef88eeb104c20085208e371fd43ba461b8bf616e430d856f0fbe1fd43e747138e26142c38d4f6986d20e327b3c05b09a93d960d4804104b606ea7b1c057039d1dae3fa876a9ec3022c1f9876d04353d7e0d480490b6a07023eac7df0c391cd62b787350fa93d761b58059087e17141cf41cd8b1a008c0e6858d0d6a0bca7adc66d0d213d660038009039e15ec1114f578c12088a7aac369009216d41c44f5387b210b2212c369009216d41c5441f884a142420f4f5187be10827a7c39709e60f4a7a6c0b10fc71f8c39ec7bf0e793d2e0d480490b6a06fa3f3c7e10ecb1f9c3b24f49812e3d1e30782228edb18743b687f50fbd3d1629c84e30ac93d0e3a08f41900e1d5a078c5ad0e2103be077801101e13cfe33686949e7b02742904f3b8cda16943474f398d3a1b0479bc3631e6b1fb43f787848ac3153c2b087290a3611023cec7e50f393cce2a784eb090a1592798c54f091e138c26a4bc583be074c5e24f2f8a9e13b42b34f118aa23c421e0c3c107661352308c61104453cb61958f2b8dea1bcc2c64f298c6e06541eac16b00450f3e1ea84c7079d3c9e1b484a90b620e32792c60d0c161482791c4f302c13c8627981628bb31f0c2ebc7fd0f6115b62ec856d0bad3c7e3d987ef0e9d3c7629581750ab23c6e3a68f198ffa1f0a78bc33305f60d6a1fbc3d907ed3c56275854f08d63c3c28485628977130425d87209e27153c2358f118726111a787c3930a9e11ac2214f0d8de21cb2785c54f08ee14ec2b14f098dd61c62783c3db08353c1618284f502c53c0e3908f018eba1f2c40747ad89aa1ad42c646398c261482192c7910fee1eb2191c3250a3e0c8a31bc1690329189631286370b19189e31386390b193bfe0b681909dfb151c26b85250ab53bee04780930a41161e2c385731df301140e14ef7834206d277ac03f018937562cd85a11ba9) (ReplayFast.packedGroup 6 0x274609a813b13a11e7e3e489d30a7a1e7a3dbc7cb0f6d41a633e849e8f3f27542a7842909de159c2b1819d11fa0a84225904508e211f44e589cf139a01841d780a70f3e04443a4c78d0e912fde2a78bf68f4b201c3d24f91806e030a7abc1ad1ead2fde0cc8fc093a714f4444c54f033241a23e4c6eb11122fdc4e98f9108520be419784f521423e844ec852b0a8e0d2484487830f121ff43e5874d0f92427a4e8d02113a14286444834517ee274c7c884f508520be42958547065e0a541ad87830f121ff43e5874d0f920d444ec909f8ab63bf425a89d1141a408484cc13521393e4621482f90a8e0cbc7c889d497ef42645fb509d8a0213e40bb509b826a04ec8108a56a13310a417c834f0d56423c2aa84f5060a0bbc17981af08520a547b18b530b91408624790209f4f115c295854707b242043a08747100e1f943d287c7085a12cc2ac4bf791120d3c214832f1f4e282c0cb8f5917ee298a84bc48d09b604ec33e8531093d404e2479012a103029c228810c9f2b123c7ca43af8ba21384030839108aa0eba5fbc42917ee247a7acc5551eb13e9e17c8a0b0a8e14ac8408fa6a12b1f34849c78b06c942062a382f91f21412e2a390809f2340dc509c7c90f961e2450949bf852a26fa7acc3531f213d262a186310e21284635485db0d99283e2a187109113421c44449bf8a8e26fa255c37d09551cc63598f490e6122265078a1114ce27640b688890dd60d3c84786ab060a0c9c19482f3054e3d62508ca0f1422412c4ea50918f921f2c3c49089852a0d241b1504b88520be482584f506663a945bc814b19e604ec4e890218d124082825c3331ad93d6604b80571eb23d8c2bf80229f4f3e9c0cb89209f4f0a841b287890f961f242ae8efd2046112c22b845d14b228fc5288a490a820de43188f0694230d3c5084bf78542285e1a48e64942310a414a8349142128563c083628ee71e343b94a0f8852283c53182ff0a8e40dc3e487cb0f120ccc509c29506c9283e2148a0f14260d242a589d3206e1f243e5878912cb0bfc4b24a138a96282c1a48197085241fc3c487cb0f9240dc48f82a114230ccc7294a0f88520bfc2a58345069e274c81b8295209526fe825903692cb0a541b147718fca1dc2486c6310a861c62214c965142a10a41a1475d8a9a3e9a214c75d0852284c50a82fb1422153c84489bf02ce15341978a0f1f22285c34e834b1d4e0d7c50681550f021e0c27c819d17ee201c3fe890d0eae1d340c280f702f11d761a8875d142d41de34e86db069228323fdc6bf20ee1fea844ca110332283a82dc54d053203448078360a0930cd47234a15942a42227a4c6f106a205b47a4908e9e07152c7814a15942a25927f7d05b0d7d28362a58fee8ebb0d141a789bf02ce284429e842914261a742a5854f141e0674277890d01a206143ae87cb101e1c943218a0d08e2158a50ac42914261a745088a0f0666412450a85370cf23f341a58199137d4126199904920f70d2475f50498dd6284429e842914260bec34e854b068a0d3c83f89bf0f021e1440387ef20f61fb425b9048a11f15540b68194a11b0cfc33c8fbca1170f6c2905089942e421e2a9906c9e2f04fc0114a119422154c78b8f90a10b1a142c6508389be3bf433e8faa9423285c1a48429142628442a38965210340dc3e487cb0f1241fe17d907d86660d7a78bcf1706a2285a78bc345069e3c5a81ac5470a521b6c81a507b8eae20140c185010e413c5e4df842914261a74508854712ca14ac81b81671f861f044038757100a0614392827f1e2d41e609d85310cfa3efa83bc7fd0fd541d62a784ef1f593c0e7818182a0e713a40af50718a161434193506f891a19dc24f506d86a23e42835c1831f4b3e941b150558a9e41a2507d0550a9e283c834c4ef0acd41967d18360a0ab25945088a0b20aa26fa82fc29906c941560b384291426151c81b87c30ffa1d342959055066605dc83484291426151c81b833320c941562148a130a8e40dc3e187fd0e9a14ac09a905e9fe713a480b4a0f8a4610a450989651fe6415429c853d137e283c50a816709b619dc833c33b20c304ec7df4ff38852284c4b28a110a8e40dc3e187fd0e9a148c7f989bf02ce418450a833b02ee04d4833906982be13a409d8a0ea0cf259450a833b0852284c5088547206e3fcc4df90658f921f2c3c482f720c70d1c1af50619fe626fc0b385230a82283c09d84291426151c81b87c30ffa1d3482fc33302ed41760408f209fe714147f950338a9e40ca82dc5d70fd5416603a806b0045415e33e86bea0ab15542148a130a1a148c29c853d0322283c50a834506aa0cec33b8a1720a71a747e64fbd8a8e137c2948fbca0a312341b8849aa09f3fc43f4504d8d5a1ac42c6504b9ffa0d8a257c4e9095d412638a90478ce61afa822c54f090613ac2b1478b8f1a1e2a821c29906c54106406903f8fca1ea281ec6310902108281dc0c9014e309a81cc6790d7d40de26f852b0ab540d63908ff50ab540ce24485689e933d2419450318aaa0d4c77f502f89261482816cefb004540ae23a8446a05314ec23e8562a04f187c3748710a04b16a40de4f9982ee3e64402502389ba117c2ac50218a8212ba7e1c7810f12201c3e587570f923f0c0c14f87891e3e1a3afc78d0ebd11fe29d847f0ac910a618284291f6313d47d8501f8d52)) (q (ReplayFast.packedGroup 6 0x1fb62a38fc28fcb155479447dd8a8e3c723e9c5251fa11f46168906c8f9f154481547cb8a8e408a0dac5a103691e3629b8fd48abf151c81b454983ba2f120c2c54d0309127e2a3855e854b069c152421b834a086a1b9c36706e50dd61b38374885b1524216448d891a127a24dc48d093515762a3855c8e43152c39041818a9a06020c3c54d030d1c8e2a587228e3f152c38f47278a961c9a219c549086510c62a4843088571524215442f8a9210ba3bec78d0ef91d4e3e587528f771fdc3dd47918fee1e423b1c7f70ec51e8e3f287a28e8f1f943a347bf8fde1fb23bcc7ef0ef1071e3fe81c68f431ff43d047778ffa1dda281c8070a051dbe403876e8eff1dfc3ee47958efe1e5239bc7bf0e6d15be3fa87cf0add1ef63e9856e8f771f442b745038f76140a0e3c7bd0a05068e0d181c6830715340c145598a8e1562809c4e50a7e404a392c54b0e4912ae2a084aa88ff153c23f479789ea1e5a85ec3051fd10dde01983769eff06b47bf4f8586063e127b1c1ab1ec53e4e0d68f929e7f16cc79f4611835a1842786c5531e19070e0d481c2838306a40e0438586d20e121c5c369071519c624986708267125409941bd835206f20dfc1a9037d06ee0d481ba8ad3153c2b445678a9e159a2b2c54f0ac9158e2a78562839f06ac0e744b1891e12c2256c48f09590f9e1b683e6870f0da41c3438986d20e22221c551088515ae2a7856a873f0dac1cf4223835a088a222c551088911062a88440888f154422344498aa21122394c5530e511cb62a9872c832715540c9418f8aaa063a0c8c55503211cae2a9872a8e5f154c39750bb869e423a7d0c6e51f41406635690189e1713ac78546378aaa18da856c4f1215906562aa8194a1730e5426a50b7872611bc1e950b587b61082859c4f1216317c4366504fa09e1afa255c48f0d1a12aa1aac6e506a942be2a8839309a941b616582d31b7141ae0af8163027e41620b5c55502d5419e1a782ee867f19fc19f4fdb8a9e13c47ed4fdf8be213c43cb4fc58cfe3f1219fc48d0a6e0cfc7ef50298f6e2002812c54f20513bfe2aa8efea0431aac3694eff868a3bfa7efc6ff02763f7a807c0db01be008a7e2c53720cd156e2a3855a9f8306640af4fbf8332282a7d6c54f03323bfa7c7c69d0db614dc19f86790ff61bfa7a9c7eb0d753c0e0d4902494af04d480a4a55826a057a1aecfa306b929463c08360949b1ba4373858c8f371fbc3cd4a498c5629223aac78d0ea9292630f858c948f14f48224a43889a291a51fc6c10fd22016403854b100a1c8251dc54f1f59272e29884d91f7d1e7e7e284b7096a3c0a3cbc6ab060a1b521eac16907a90d562aa83551f1d1d5e3d287968e9b02f4011449d891a1272399c0a702f10ebe399879f075e272c214854f1f820674277853d0ac6059c375847d052a1d3417c80c90dd61d5c1a28fa1149a0c14626474d924a295c3a649cb8e660ebc3cf8429069613bc29e854f0ac63f040ce816708fa0a543a682f90eaf059c2a689cb100e1d5c068818493971e04199835a8e9b246417c8333139614d43a6835a939704d409d902112391ec62a6906a8f5315341b187810f0a201c3f787570fda060c26086c08e9b05dc3a2cfaf0f050ebe3cf87330a7a13bc2a785630ace06740be842908e211f406483af1242294452482a10e890ebe39984ef0a7a153c2b1879f02ce159c0ce83af0e9a138451d474d896e1534214834b03061d5c3ad88070fca1e043d4834b0966112c2a6904508e211f43a6892114a229240698f528e9b0bfc27083630542245a1d7c73309de153c29e8567033a158c3a6844b0f3e1ccc29e854d08524114238847d075e248451f8a5114920a84069839107b242bc84043af81921ccc29e90450f3e153c0be84290f620a841d78a39146e1d1606980a701de301a1d7c2a100c2272c06983af021e1e6c3f7874494771ccc29e90450a9e41b452149cba0da29523d8d06d12491d363cf8733085214f42a78563208a11c41a581670a9a0be4199874d1242294415080d3201e0d6a3a6c33305f21a7483f8a0d0f061e1427c87fd0fde1d343d887ed02ee272c36086bf026a17443399015147542be21690a58f4a1d02799c19d1e65272e29889caa1371fa4360507d89ce4082399c79f0e6610a485284f521360ccc17c8167210e298c1a5907d0eba1e0c26087fd141a1d3484e50ab8a623efa852c7330f3e10a485584d709ba13d485286ab060a421c5218a5d0d1242b62f886d2a1571ccc27a879f08521aac18290870a56059c19990a50da219cc344906114b942a635386d0a14b14ac0b3854d2149429e09d817694af0d147d049bf857e0ae40bb4733a10e10a43cf89bf14be0bfc531834b0d3a059c199907f141a1d743c1878509f212dc3fe87ef0e9a1ec43f6817713961afc09a8a570ce612ba002c0050f7e1cca4dfc9bf214e421c53350a78a561e7c0b3854d085242961a58fc320fb0be483e4f47835a3d1a257c48f0a8212ba851c081090e04aa4dfc79f137e10a2850c0a1024d26fe17f8347137d293649280a71499427e25483cea0d304d40bb42fd85fa1b024e8c4f302b9272e246813b20d11f262798081025a04ac04680cb007e05723cfc4290f92153c29e89d30f3e3f0427685630666067447e82a113a2112c822847d139627340308535014e04440bd8faf0e85) (ReplayFast.packedGroup 6 0xfc0a1417382e613ec0bd524b89be156a924c5410c561a343885247885e13dc2ac52458bea471a921c5270ab1490607380e5004548fe04680c4a47b0244062443b8cc610ec32d523b835606a41095239808a0124256523781b2061a91ac4e5238d48ce0d781ad064548c6336922f8b561a42916c6270e2d48ae34885b1095948a6285850d0651489e24385f507a548960ca87e50a3a0e6c221522387c6008a7cac4e51f29181e30383e6a44313941e9521f807e010c256500fa41e403c0c9521d80ee01b401151e18082478290dc08d01d948668158212a42f1dfc3b452158736038422152138cfa361a908c5830d2947ce04191f2a41f05a40c8520d8cfe1f4a836c48702591f760b481328e6f150c31d871687f3135c298845d014e15643ee87c309fe1e842eb83f920da1232031c5d500c61cdc3ed520b82d21482904c0370189481e227920587b210ba882c4db2209480e3198716a4031bac19351cd8a7647328ffc4eb090a15aa8fec7bf0d8147ee3198712a3f30dc46ba4fef9fde126a64bc0fd192d3f767ee848c8f6f12343db82d69c1f316c1188e0ea3ef3ba474882bd1ba11cee3b2873aa3eb186438051f38bea121c1e751ed8c6609aa6cacd9523e647b47038247187547ce113823d047631028f6c22f0462313a6cacd951b4630ac11a8d909b2b47b461482411b2947c6113823f047638928f7c22f0466396a8f6c22b045230ba623c227047a311a8f5c57d0d2947a602291e78b66070a8f2c0471ed13fd627c855a878f3fd42ac43b7878e0edc26a45c18b8216fc26a51e38a4a12328d7c5a5235d3546117823b1c21344e6a88d12a37f46fc2ac4d519aa2340e15c8d02a3c316bc12f81c2a3bf038c0c74d139ad6344c6aa51dd86e21272814d0291f3d476e33c904f8db6413c39051d98d7e3ea67d48558a3af0c9c3088322a3a70dc41fb4d13856a344a681c2cf1a0535468e98d50a3ab11c42b451d3857a341a8e8c2591ead473e10f858c8f6f1edc3bd51cd88fa15a28e5c3a71ae947266028b9b020632328e3c39308da0f4a8e2c52b0abe3c6c8b051c3a34a0f2a8e0c6311e0d46fe40287c0a37b150c318841aa3771f1c21851b989e217c41e551b78902049a8dac2a90d2d41b6339906ca047408c77e51b38082030a8d8c097004546be2d18712a35b16e42b751ab8a12158a8d4c0910445469e2338444a34b00f47b451a386da14828d0d00b1df9467e030810ea00b0d34802519d8a4a1562854c64d08811bbe068810e8ddb1cac39790a90daa1bbc37685bd0b4a16328cdc52106524666309809d0445465e02081c28bdf1a7435f45e38bc617bc2c647bd8f7a1e4c1b9512b81a644ac21751958bee1b528c9c0d3021546460f48e50a31f1e543b4518da02a40343888141231716b41c4518982ce060a8c3c39f09a9435e06990e887ef14b41fb90d7093546163a58f410f4a44be8978180a30711f481b51819df6030a8bfc0d1030945f67a08184a2f715f434851798b620e128bbd1611e36156a790c08506023c828bac7f122e7402c2ad51718cd61a428b7c5a7042d45b604680c2a2d71efc35f5169872611028b3ca4d0e214596037815ca1973ebc7f090caa2c713f41fc516182ce05da899c06f2265457e264815ca2bb18c42408662a2b713d4183815ea2b314742105157808645562d8838aa2a70e4480e515189ea453e2f983070da9453629284d708b20dc4869514b81c2008a8a4c5f3060e1b3a8a3c38b0b5a10828a2c5430c6244628a1d11d0e31450606480a718d13c1e2338f068fab15bc3ea513f8d4e1b5289ec6e522771a9c394513980fe44ca338c2a90ce131de0538c76a26f131c0b051358bda1632899c4f5060e0582898c5b51ed11f1e81f87c6a25f12fc216512d889e4072895c4ff03013d862718f60a25313ac241856aa21313942a0863108f23e541bc9108a24f17cc36751259fde1232891c043071143ee87d880ca2430234063511f8bae1232877c46d21dd1e6e3cd83aca23b146c211511b8cfa322288cc6eb0e21445e1a99112a22b1b6c19f51138de21caa888d03f0eb5443e3758520a21b130435f510b8a7a158a884c41b083e0f7c883c03f0185441684b867d1fdd440e27e871ea203140439050ff8b1a43f61f08647088143ee81f842ea1f31b6c34e871ea1ef0c8429050f58bae126a3ccc799093543ce04b8f46a1e31a743904a578ce6295a877c393088543b65088a4d0e2943ae1ef841ca06b1a7481a50e9872210b23ddc5d30f761f62873c03d070d43961ee8520a1c7023406550e1901e3ece7d98186a1bf13b42b150dd8d3a420a2ecc5d90935436e3848520a1b312742eb87c30ab5435e3d187b4a1ab10c48208722a1a712742eb87c30ab1434634e90cf8db61c82866c16d031d432e84e86fea19316c41c450c787b6110234cc53d0ad11a4e34c85750d254316276856aa1870f6421650c189fe10b285fc5590bb21232836c6170e2541ae372872c800b00143de50618b4e0e22811c7c30bae425a35dd0230d7540de29c84e30ac540ae02485b50385408e25e83aaa03b0f642154fd9808e0e221fec3fd0a413f5629d85629fa3169c1c24fc387260f2a7b0c5390acd3ca601c803d09593c7602a84d4978b0e04806480787260f323fec4e920d51fde2cd8f608feb14c483047ef8a523f622a3c5472039))) (q (q (ReplayFast.packedGroup 6 0x2d405d8022a5c713a409f815ca5c3113422c89a2a5bf39d432b8e78a5bb08241de804a98b7316c24c8c12a5a349340de85b30e2139760d781ab05e1336e72a8e5d0932336a966c4c702b901761cb805ca0af020496892cc8f330f4c1e686c38b4e3da21d5c4db20ad01a642088430045019e3cc83aa8003019c00080688d7b1af425a86c2a5b71a742998679066a3f3296cc7252082481296bc07f0602058a436c86d10de008a7f7c4e10a5a0dc433e8feea5ab1a741a58fcca51311cc2b284c70886498628e818ea3bb14b48ee47338a6a1cca3f7c67f0fdd416e1a3905a97b707bc5ed50bf8a4a42fa911c2cb251147be11391eea2c314ac8b0487782ce21da596c5b11659434e29d92609f8f02447e341b5834206d280dc4d70a4a434a599c4e316653e7e29e90de895713942554ebb82763aea3cfc6db06961e7a396cffb03091ac622384450736488a356c6b10d5a406c322872c9e4f123c79347fb8d3a1fec7cf4fc580aa0ed41cf433f9f8a140419f52d382da155437585430a4145de0cb816302d6416275dc52509ae45da74fc3d924f90d5e75d83571d3d4b462bf8577177e17e2967c67d0cf2230a7eec67f1fb91bee4048fe10df54ad6271853920192f361b485890aee13a4348900c977f121c95d4549977e4ad42a48d8d03d22f32966c36906d613cc1e852cb8e424b262608182a58f12048de431b86361482962c6eb0e2d4b0e2a9849106d64b0635984d4a57f119c8de52bd826a224e27484ac911b224c22784591119224e4498453111546f61b4836d23794aee1b4836b010213cc1e652b788ea4ada95ccc4d18ce08b461f52b786da0dac85452b5977e2f946d481d71bc946e61b4836b237144d627384aca00713d45acc49106d61aac26a4b4b81ba0f8c2214b4988da3f0a599c5390959273605280a713992cb6254838a8e07178489a46ed89da1a9c37646fd8dfa13e43814af781b2034448d4af58aba400c0c2428995ea2d245af828915ed2b5656a91d116532cb45998b4b04762ca2599c22916652cb65ac8b2d045e2d22959d2b308510e3602185ad07194ace59e8b7b04762d92958c007001203ca57dc0d90c862bea957ca690c86294a956c1af035a0caa8e8c09123a12d0630a858c958b2b145a052ab8a26144417083269f470d8c7d18724a5530a442144b33844e2cca952c00d01954996020926496b715cc0df4b358b5201040df4ae5823a067a56ed0951df92b5659a8add15ca08ec56a4b35966a2cb41208b32966b08f41238b58965f092c5c4488196ca2bbc1158b5090ff220443f9058959316a41058ac7807606fa562cac5159207a459a4ac583d64a92560cac715822cb40f68ac4958307cc0f38ac0958f2d5459781e9158d2d0e0cf811d02c12d065968ac503e22d6a593cb2716aa2cb40ea8b40964f4aa459381e716854aa60ed81d3165d4a9e2898511064d4a960fb8ac095872b0c5a08ac503ae2cb2561cac303a607745604ac3958607a459352a38072021a5b7cb6f254e4a945aa81d503da4a8a953cb6f03a22cb459781db03e62c9c9508ac0a54b07440e981e703d22d0c9508ac6a54707445b78b4125422b125a6c053039d2bd657a8b4ca543014c5a2c5c3039d1cee39d92a1164e07ac5a252a183be074c59a473b965a2d6c0ec8b40815b1cec056529f8a9e15540cf4ae98b8e073a56ccad904ea2ba294ec04f03454a6e1a389c8969b2d341388afaa53303d4077529780a203ca59fc5b90ba92bd62a8855504e609e413f8b3f15ea015c04680f2a52b03d4062529389524792947c60f251d05d60b3852b02e94a462ae849f09ee12cc216519d89ae4672947c5c70c9d4a362e38f629d67025c02b80f296df3acc5b78b5503d62cba945c4f50da94a2616182c71b913ace7598b5b03de2cb2759c1e703ea2cd2727cdbf1d6607ac7274bdb83d607c45ed528780523bda942c05b00ae110a3f3c7e70c3900be0178ef6a5070efc7aa4ce1a50633841668db0a5070adc15a8cc8a50313bc0ce847ea4ff190c391527d8722114c216523f806e044c91f527b998234541638d60a4f3139c2a08689201949de3258399088149d629f83db08ce18b41c0841aa4e70f142d3803d0715464e2289192a4e313742298558812b04bc04a8022a4df137424f461b8b22186a936c4b3097e1564801818288571f1c215526b901a203c81f900b085612cc2ac526989d201d40a0815c9b47313c6d1824b1cb517b62f686d29f8f094402080ca9efb094c9264e238a82150c7b44bc98b5a16c43894bbf979207ac0ef81f7177d2f267be81f103b22f22705ce0b1c46397a7becfc71785388e6d7824718b9382e7058dcb047a31ca705c23b048230d26e2cf7d0189366600580c497d32fa47118dc5044e39625f4cbe9045208ec6cc4be99b5208bc7054bcb97d207c40ec8bca97d337a40eb8be8a4cf050c0b052658b5e06fa85fc4d7217d498e3a487cc8223029c088526188ca158a92fc5b303791df633e877ca4bb01040dd525b9c8a394415982b1055e39f466f91e91b5d03c62a0868d01e240323bed09702761ee43be82d8a4b30af467d52579b5e30d41228dd6a4ab0abc68a52539c563994113822d0456373476b91e118e93ea67d486c09f8f07946c4477b85ae3f1c3bd52518032050a927cefb243e030a83cc4db20f149362d781bc82f7) (ReplayFast.packedGroup 6 0x914702539f870610729cec05909a94e6e0288022a7331204096539786c21d140bc5395935e26441b8899ca7273fd487853919fe24ba413f8724a28f451c20e538f89ee05e29c6c535015605e25adc041012209445ad8222a7170a544b953898902107a33dc67b06bd418e3e6878b20c54e1614c810ea6cf0e04258534987b611a4210521389de4e122b2c53b08fa15928a9c0ef193141be02b80e886ff487c062404b86fe3ca490f923900953fee7fd81828ac3158432684710a12142c22084d30e512a0e2269152937f137c8fe47eb8a5e41ba06bc2fb0d6e1fac6b0909301ae2a0c1a589bf0d26361c33e936726922a324dfc7eb15060d2c17d8d612126035c24b9213137e4d2626f904b0d3a0c044b9934b0d7e1b0433985d1269126fe1a58d7105f61a744da8167066641fc6b6916b141a1e0c18484f91f5e26fc6ab521386962a4c825899c95070bec35b90870fd6358484980d715362af4541869324262ada541c2fb09d226f4199855f238a1f1409a83010f7e3e5480b8a35150619cc2e886bc8fd7473484990871ec20bec06b8a8d15361a741d587eb0bae425c4ce51db85f60d2c8ed538789961482377c2990ddd11962328564a707081c7b2535d9eda14829a4c9af202626423cdc79b0f893cd679a835ea5f31a4c28d850b22e20e042d5841aa3fb14a42ad442b89fa0e44229842aa3b3137c8ec517da2fa1e028fac67d0d79424e1a3910c8fe7424c3f9510d866a19e417d835f0f0a1efc88692f909f61d72886c4b7221919ee33d875ca2c713048fe4f89895a3e2480a46198c3202a48b191f49d3f036474f52f7868e06128c2c4870cc5410e6a78bbd03d23452460c0d307b246140bc40d781ae0d1c19a867905f64d241af867b8f0a12dc9ae40d781ae19ec45fc347209519ee06b852709be156c3e287bf05f61f343c590871ac226f434e834b0d7e0d7c6b882b905b6355a320c3472085035e06b8f610c8119d60b3905a8c830bec4da88d111a60ccc8438abd014612dc97b40d781ae137c293855b0f9a1e2c32082fb066a418a320d38701ae149c26f855b0f9a1e2c4d7834720fd04e61a3818281af1adc3499383270e035c53c88c1117e26bc2708641014714d40b3833305f61a741a5916b25ee41fc50686750cf605140a387810f061e143718ff11f5e1efc392817702f21b042dc813901454e16244856a8147028c00250ab852a3ce2789c4db0cfa42aa06bd385270e2abc4d7853501ae19068438ab681af0ccc0b382fb117e230434e834b22d64bac1af8a0d0cea19ec0a281470f021e0c3718ff11e264ba47d78725153e05dc32080d7027200129c3c6b70d26484a855c16702760ccc85553858d6e1a4c9c1c6791b0d4e0617f82a106c5430e22790c2a6ff19349b9537d86e24df23d8c34b0f614d6e1ec935aa6fb136c296849aa6f70df41e5537998ba2f9c07b8ca4a48b021492247b18d3a1ec425b8f36a6ef1ad485c479d81a60f643ce40c784a2031a9bacf2902c14dce359872f86a21cba9b8c5ad07091aee27086baa6df0c040b0536d819e04929b5c0d9085945ae1a5869d25d60d7c25b916b0f094da604283011e4547d6299833923e94d9e33c867d155d4d963398f36a6c711c481b43f58f460fd2789c69d1fe24ba478987248f3b061c888935a8d77126c3da85d70f3a1fac35d4f379e6e1afa309c61307cd4d8614c810ca6bf3cac290535d8f7e44329adc4510859435e22d83d921ad3e1e2718f869ee30dac7b853598e82043a9abc1351665189e5268626a5ef1a7497551c388d60e4c27591c325e1475697b87ea9e27033c31f8f128ac3193423891d50ac2158a9aac36f07e94d4e2fa865ca6a311cc7a2534f844e372a9a6c68d20294d2e1a5869d0fd21fcc7a08ff10f161c94878836304fe4bf27d2c2991f494d2629992f8a68f1a343158718a68b1e942194f1188de3c42313c7170e2a1a1431353438af2162c348534180824c628bdc57122f54cfe75182cd1b7d33866708db91cfe0aec674530d83524c3299ec08d26770144074506d810241b299ccb3d160e0aec5b55131809244c28b7c387070a3d5401e916ea66f2f241c25335808a0702999c04526353c9e35a86af0c4d0e5e1cb8f26a66308ec6eb406d80da0724107532f835206b4131532d9fe243c2830c3bd20c141be26d906ea65716bc0e0532989920bba993c5730b061a42992c0d308591bee36d86faa647010c7b442e985d2135237dc6fb21a14c862628520a63f19b4981531d87b2113c321926b0e49490e2279242a63716bc0e140c78122031a8a5c0dd22954c662d981c0a3b71a748ed53179c4e384411d8d9ea62b15441c98f26a627137c293867d0bb14c4606a8cb0a61f1abc857530d835a0992985c6230b194c2626482f2a60f1c5c30b9162a60b08a469d51bf8db646fa8f2c5ad23c9176622c83710bb21562981c5b30d2148462b99210a60319f424652ff8d82173c1e952fd8a02061297dcf2902b94be619a835f0eba1e0c28092f79fc24bd619a86790dfd4bce003800901d14bc6275846b1fc93e9606883471f4a061a79cc34b0f6212dc79c52efa22210b2976c331053e0d92975c34b0eba1404506516389f2458a3d8c69d06960d8c3d887810a022012974cf411fe2061428090f0a3df36ac8f78e0ca5cf0dac24884d4a5c34b842278988a5cb)) (q (ReplayFast.packedGroup 6 0x509e2f286d2a4e749cc01e838b0b621b4aa12c457270d12ee0c281870a0212eaa11c45f24dd0a6e14d942185f20d92a0fc4570aba4e1c3e0541d8c6a11e4210541b872a0f2a394c0d90e5150662f986d4900b20143c054179e823fc439187250a024b22a0ac5b30d2d151e1a587810f12151c7f8900b1fea12ea802cff11e820d3425d9004985f091461754138d521b52a08c7c10ab9503e2d58696a6cf479c9b381c2a81b0a9c17747038de61bd43818f2b0d521b4a380c6db0e01302e60581031945502e1a686db24fe3ecc40784b7201647f27d9d27f101e03647d954098db61c8aa03c7c7085950162f883cea8070d3493f54018dea191c86353ff802e00741b580e908854ff62f286cea70f1e947a080d32183061c0c284bf2181431e2a883db08ce4e1c86353fb81a20a64145530189be4c029aac61726a92c5626f8b14a6c303449b053f78bce4fda063c041018d4fe61a38964a7ef17742c651a38922468a9fac2351c214fce1488360a7df0a449f753f18c6a10829f7c33906c14d7e9af880ea7db052410a53eb85f60d7a9f4c5770b121a529f3c06f26dd4f96318847908354f8e78e8086a7c30f6c22253018a4a4c029efc2fb21294f76292849aa0730bec81c53db87b6119c21053d9853e0a8421453d7853e0ce41b253d580be05829afd00b093d469e1ed91a6a117123c2a883db08ce49dc9af4f078aa2422a1c1c383095918b62a883db08ce49dc783862d0c4240ba9e9cecb0df23b92895c0d3225612fc21853d187b6118c8b453cb8aa249dc81747298e521cac31f8345248e061427d84ff0ab21f1c217535fa4ea4d7a1bdc46707b649dc2a8839321fa40bc316837b1e0d40be2c68f2b205d4f2627d8558a78b0f64897c0d3225d491e3ad8f41207e1f0492350a987b6119c85453bd88ea42a29c9c1210cc51f3e1cc87cea4e30a9c099503d8a8640f23cdc4530f3649c219ec33d02f14e461cc84d485fb174417e4f4f9e9e03ca98ec5272639406680c8644a6db02840b9534b826a4582996cefb01951b9637292490d594bfe33985eea02b405425884e51ea91ab6356872aa55334540e98d28a4d313a48b284ad0706008a8baca0d27920d7a8b5c13122c701140a1512d943a3582596c0471659449668f835ea23f1fb41b0417585f605d2864c4c7088528766a783591ad905d650e8174a0d31afc58ac7e927261fc250ec3011ac11f262da838a8783114c31f90a282eb0bec86480d7206641a41e09087145e0d2c0ba87c9162a04d42749017066619cc8b541758782432406b9033210e28bc43d887d20d205d427080a31439432645f9068a15712b48649014a0d3035c0ba83c105f641a41a3903312de347c34e90ab06c649bc9c887c0a157112c68f845308b20d8c4b5896907b6150c3188421017e4aa2851c39124de1f043d2912ca0d3421c4ba43c1a0d2059c17f81750ba213841e04a3f947e0d7a834c0d7210e05d481982ff0ba241a485589b6a0d30d1c17f85d109c20a543d493c506c5415e8b98788947f1d748b187848d831a7451f86c109f245d251fc69d147d29d62a180bf0c764d224e8c04503750f061a382950f5104e67a0813882eb05d481980d682eb29d40ba90871e4213cc04082fb02ba04d41e089d1162a415c1a590890f021e0c7f88faf21e20ccc84e50579e262ac2793c78306c9274606b84ab0a82012c0e08081091e13cc0ae813505f641741a387c913a20b845d8cbbd1a2a075c69447c9a79628ba1e0c08109e6057409a82fb01ae26dc34e834b078226ac26d867d075644943f484f926590f064b786b720ae12ac2a0804b0382211c24384f3010205742a0804b25c6123c375906d214602340118f7100ae0f341e98ac306f212a41e087c91e4e0d0438c4b159e26288a0baca75210e05d426f84f301023c8482e815d05ee04d458a8bb10d3a0d2c9a58d1f0d7e422433e896c9a3f137c9e84bb189be4ef44d887c30a4a19f488f4b15a0ba0bdc26f8347162a0d8c790926901024b8c82e82f709e6121c83690a3011a0a544ba88310d3a3dc49a592fe962b137c3c087850f12151c7f887bf2016130435f855b0ce613e4293901321e2267a4e8cb151a3e2ec20bac55f0f823d043e18faf02ce02044e8813502ea02841a3936d0309411e34d84d4809713cc0a0804a9a3f34247c181d71a3d29d606b9047131a421c53f90691e2629d2834c34b0d3a059c2a084e905f60ccc83f916b141a1e0c33984f91f5e41a480a5047a10e411c03f88bf09be264c4b3834b05f242249e8c7810f124e4e7f8900b27254f3e1a5904aa08f421c82393cf20963c4c1a58a7aa79f262c4c9909185f64372823d08701ae150427492d702ba058c09a82f7238a137c375899312ce1a741a590910ab613e42938a0d21e2261c197880b0c621efc8238718a79b06bc0d582f4a7970ccc83f869d141a4f263c18faf21394f1e1a58d70a38b0ccc8e253c58f1213ec8b953c38c62120432f50338a7a40ca9e0cfaf0a6a05da9dfc6850ce101760e4805ca77b157c77e89b0a7772f247b453b9a10e264a9dbc6e51e914ed619b938ca76718d413553b18aa20f6c93a92771e5614849d7d2151ed94eb61a68184875b0e4422683aca75716b42d5900ca7531eac3af8180a74f121c1e953a580fe04b23f5d0d11f961faa9d1c52f1fb94e8630b92b90472) (q (ReplayFast.packedGroup 6 0x6c076548f835e06b419652cfa59e523a04cc09901d95256a498a030cfe27daa49c6790cfa27e2a48cc1d01ee2ea2960c55325810ee611c8d9080ab0ee402a839ea91f22f433f88dc886b3c9421a83e6a91b1a741d5548b8532059c068872ca7c70d2c0b386db06762834260875c9fb7029c6064f2f9e0a0c147f480390d5613bc2a794371e5e45447ed850727c55226277819d25ad4cfe68f836099933b4c35c8ecc8fa333243e8933e9b630b3c6d85487857236fa73fce7f05660b246d94e7f9b720af473f54858c8e45a2853c531214d40c60cb9030a0ab13d4353855503324154283850b0a1a135489d8f5d031d520e0cc8e86a32b0c1c8ca548182b213527bdc029253a3dec77b50fb8c86035487d871ea8ff1e947f8901d097a1c7aa3ec6791d71119629d8464a8ef42f47828fa18072050a49fc5a5236924f62b885c312531a5c369490f86a63e82478d47711e224a43e6878b127a24fca3a890f28f70be484454758d56454249ec503127a250e1a4904a925351ec281893d0ab6137c49f908712860d24a3a8928a8f7140c49e852b11e124a6355947b060a140c49e88f10a560d843c4900b0ab613747fb8928a8f70a548a8890ea06b137c81a517389ba415e82b8360928312d48b94903897a10ca281c5031282421c4a18fbf120623c443b88050ce651e449f86ab09da0a5448785f30d9951e61a5910ca8ef421c4a15475866623c2281cfbf0a06240a9c6c19920614396872858ca6d7016c0e751178d4e445a983c6a70e5d440624984d48a8f1e042a387ed126f3fc425a91008b7f1c5436786d10b7e2932497ced11b9608cc713491d8a7a1e8e319854d8dd60d0438b450391e214f42a6816709de40942b1892f089611c449b83d90666247428187a2923b4c1c1a0891ca60f24bc1ec8a4712520e444788167276a2b863a587a526d5140e11280ab0a06032457047a3923a1bac9014503815614d49c6874b0ea2140c3d186d9260d29461a5941714a11e6e26e83910f353ca679490aaa8e7168c3674cbf8172030401147bd86ce1ef265dc26d04e609c468d8d5d251a323a5a0c4910926145428b8b40997332e465d8d6b0596356265cd47319720b1465f547385860b446af54718b4e0e2a991c3bd07093a1e277856a9b93169c9914db58c6a107a672c0110012021a15bc25315910ad615b8e8728e20b3c15a8ce4856f51cc15b8dc9057e36ca15bc2b705a236d2a39ccc719960ae466654719d0e338c15e8cf09d0f0b4c16682bb1d0d51be07d8c1ca78b353c64c80f9184d4bbe0ce90549ee313cc7b8802300e20f3290dc051243549b63d28f4102ce4f12875c0d9068e061493692ee88f70204279853f06f23e5423d804b079a04fc7b880b721d528561a5900505322852a36d46d058e0aec742546d99da0abc673546b83ae07a46f3546999820aec6ab546797ea0e9c76354658b4a1b1434854638026006407654618a4a149c2958996a8bf18cc784545d8a6a14dc5494fa989be3ea257ac16715e9516e22e80a928b3511ca24d26302193ede7db8f869a0b51246825457a65609a40dd409582c6057c02880390129515601d94538b52070286dc495091e050a387c70f21b54bee1398e3aa49313a40a092faa10b150492490850e213a8e22b942a9d07425c09d87b90eab1d540b94da3801203b2617cda3185d36fe6df8db51d0e0b047414dbf9b7e37241578ea29b7f0ab415a8dbe900b1b6c1a5816706763fec1b084c11009514626f849ea2071e947f89102a45713a429f922b202d4ff635486a50b1a3ed49fe513d8c9a44f2a27c441088a0e6c074544d9e8e00440e7544b89ea1b4289ac697226a1a426e3cda11b76077c6c54d059a0234140fa8d0e9b47371c6d1823b047a31ba6d1cdc718b2091c6d14dc78492092c11f8c4e985f371c6178c2b049a368a617c243185d371e6d58c310482371aa24d44903d6079c6ad54499a9207bc69f4c9584fe3252897c5c9230d3f0e3d28f41225d118e2318fc2a88f149c22e855ca88b0f6422880d5085e42968529080a88733ec75c82c71bb550fe247943ea88342bc98a943f89261a5aa1ec199219950ee2fb808525e11bb61a886eca20710c421784bd22054a260719289033614340c754298e4a41042194fa38c860d2414c8fa2a753115c89587c128524ea2393c187030a12fc26084ff0a0210cc8208726a84b115ca1292470f824f22a1cc6c90b4a45ec2fc4ceb874e0dca674c253263533266748ceb059e3322a1bc489218950d696b8428a86714bc7eec67f1fba3f3625a8fcca86318247bf542f8a56156aa16c34b0975397635583051cb94ede32493b689773fc47a084ba8cb318c432c53c9830e061425b93c8a2571e947a0912aa33f0a848cf52478eb6491c81f84b308614ea62ae849f09ee4ea2a15c5290ab9507e22b9111a70e1f048884bc58d16139c5e2528983364a228f1c4d723c54f760b79270a49f135c9ee46718d5e19c28eec4d923b94636247924e90ff15048c6479f8a521e7a3fbc07f10fd06960d287f6a8031984204865aa7971a2480953258f8240161a69004a5fb03bc657462d87b61bac956863108ce500431687190b624f2a802cf4125fa4012888c0d308ae507c24f84fb09ee12cc0c29111264941be04b906ea75312dc9d452fd81a24bf2a14c4fb0ab94ea606993a9085d) (ReplayFast.packedGroup 6 0x4f64520898301ea40ec4eb816709da434c525845b2877029c7a153d981ea260c7858a4b0192029ca388a5328764f6462e54719e16292c0538451090631fa23fc4ed0ace13b423f8a4b146e0e847b08a5b06e235d467f90bc8acf159c4c1503b833213b42b3c9230ace14ec81d8a4a8ebb059c199875ca6cf0d0c39852a1819e42ea936c45124d928de8948a36a53b0beca464a3789de3a1c2448a36a34b41943914a37922e25dc2b2903b146d38a60cd9436995b13b482284830be23fdc29c86cf09a6469264ecc9d04e209ec7144c9d995a09bc64e447388e652ba945d23923cd46961e594a10b624692897cf67225d019e26c8371089a0e44033520ba06e3e1c95a804708fa41828bec5f122f93e6e0b391611f36060a8e0c4952415460605e9470a2fb13d494584d30d9e0f2c1e986890d0e469288fcf1b0e6518e631c832c840b081495050ed86de42962a191c0a1171aa42ed86d49f7b023477a4f6f875e26026efc07f033d34e66f781eb1bbd34b60c087c1096e1562695cde119420a0c7034cfd99fa07ac6914d1783d233f267fc047070d33ae0ce9436996b17c48e34c1b8a7e422a521d2790d1215045e490ec947b11b48b447dba49a497c38947d7a2fa0d6a3c8c53511811dae24190368e730a6406a859b8722429213bc27708a6290a13bca3d089e28da0d1c2990c865112019d44f01dd0006000822d1a9d009e94e87d680031ce469787db1a62166c01394d319fe185c11294cd0066081c1048ba71f7a34d40008c1b04ee4602019cd390b360e840dd81bd008a00ec2d48cb5174e34d4019878f0ed6068a39cd4d319fe185c1128739299a34e40dd8045059632d213bc7d9196a010413b4739a9a633fc3ed8d310b36009c1d081d10c2e08947de8c1b0082479c69c91970b5234d435c856d0fb21e440198cb50e7202145d3403380663dba3edd4d319fe1f26112902a84ef1e4439c41a3857e34b416e8d17009e16ec0f281a2804f534c67f8617044a3ef460d804103760894a698cff0c2e3ef460d804123ce34e42cc8277174e07440138ef90b5216d469a8d31074e1ce43c987db2302447c2b6473980560e9c1ba8ceb092e0fa40a180191f19009e11294d319fe185c7de8c1b008209dc5d38cb5000234c47aa87c9082a4d9a000c02703a20894a698cff0c2e3ef460d80411a561e5439c8001074e34d42d49196a30307440fd82091a2e34d42dd83a70ba934ae013822529a633fc30b8fbd183601048f38d390b323dbc1d38d350b52070a13bd4d319fe185c112803b1f7a34ac60d806503fa345c13b8c8b022645b2032c225007606ea026c7070e1a4602000c0650002013407a916d1915534e1198d3aa99b08942d9919727af3ef460d529d8ed64a72493c3ef020a249a9c7c70b264e18f289ac4e92019447e35c8d2ea0bf309c6a7822b1a75403e2c1863c89433be48f38697226a128491c4fc3844a03227decfbd048a08e46954fbd9a6e08ac6a54c1b983a30941168c1a953701fca654a958272267a451c0d302ce029414f810d0e821d0c7e18faf271d04e619988a3027227ac4528675126922960ce8174914704e44f588bf152904e64cf8139126a0ccc4518a950abe1f343c582fb20bd04e60cb88a3152a157c3e185d702722a6c45488a52096425c1a28a8f201e150492448a38272274c54d4139933e1bdc09c80d7114504e617d867902713e960b3833b0a56447a453c6732895228e50589ea8d3f066c5054139827206644f5819d126a53347d241398676228c4538a950272137c2af8fbd13d61f0c3e287cd0dbe1b740cb8fe10f7e1e2c49a86fd0d7a1afc9eb85910d3e1f52a68cf2902c1533e0cc8f608273533409c8a94a99b12dc26094cd152a157c3e287bf2071533637b81670676035c0ce905b126904e60b3855f02721f028cac34b282d11ae275846b235645a2860c7a70eb243028c7c4f10d5646522d0c5a106ea463c0da52a39e3a4a8aa65c4f5299510c61c884550861435632190d4920713f448154cb860e058a931d263233d5326321839107b250a2a63cd1f06c5413e26d86770d3a413a7fdc1671ff60d8426087810f063fc47d7909d0e414d8629580a5053e4d82a62c6a7222543de820901c863f0c7c87b526d814e49b43a09192a987004406254c18a8214823cfc1670f3d52fe1a28fac9f3b14dc199834b02ce20149f18877295a03e41658f9d0309450e1a09142a2cf13bc29e85630d1249e483e8141292e512c36786a920c2169c2049166a97b12dc2ad54bb9e824622a5cc74b1f5e3fc43e18721096a156aa5bc19d1fcd52d60cb90cca967150c31d854ca96318fc39154af833a3a1aa56c16706960cec0bc874b1e823fc48c484c1219d474e270867723a501ee03d8160a95703449d6544985f60d9284ac55f05fe42529eac29506b54d86a24855c821f0d9408782f727a93d0e8bf8f4326c123060b380a708a223020afc2f702bd52a603f8160a2ff0d1c8bf531d86924c72a53c4b723f952962d386cca15f13c485754a386663aea8a1c5430c76450aa50c4f107a5527e2d99334a93b06bc0d582ec99d71654675549b82da1bc41a98328a14b0f64852842c9c5b1a743924bd59c5a0e9c5ea4fa985fe174434e8fa8a93314fc1bc841aa0a714bc33b9052a92f3d840a58f86927f1aac18284f50f2e24fc3684015802a))))) (q (q (q (ReplayFast.packedGroup 6 0x223441f863f0a4e0f648e58af3214620e2436c4dd15061e94973410b85122efc41f92af28aa042c06a88830c7e20fc22b886d0d4e444c1a2942510ba21bc90287c71d4521b631f883f08ae4ea442e886f10e61b6c436488388ae220c4379307248e238a441c88316b24c1c4394b5988ae0d1c888488388ae491c36d845710ba190c436c52707b249aca3f871f0f8212d42ac410b802e007407592af0aae20fc1b4836b18ee122c27885f107a2017c06a86f708ae220c42e886d0a4e135c4178559014e1f343a4810a91070da493c86f708ae2d648ce91930f821f3441e912b0e9218fc08580a52876220a5accb5924da225a8c9d26d08ae46743e087cd22561d2431f9193015250ec41a4c7788ae46e463b80d31926155c0cf4c778dee0da4007801d10ba21b442d8371018a31dc41743f987f2029c19781729f4f0a647d352afa55e206a923c0d90c860d349238726a55f20fc8408817089e149c1ec881515e7059c8754289977e2bcc00b8289003a420407588170aae20fc06c819f19312bce5df8557051242040cf80170512007484080eb107e03545799002a10313d49574289a1a6421c801857f0b0a193c00e801701e614141b4836d0902107420d91d105113e9606c93ac9a5b036464c4c6785223e92380c33b0e012efe6968bbf10d6065c8408bbf977e34b494088cf10a2319c470879f258e2372633d3d9294622f25dfc89f1a5a20fc63388cf177e223c226948b1f7e21aaa45cd2d033a20fca45801d002e05f407984891925319e4288d2d21a621ac0b3883f1a5a227c869886b0a4e319c1ec90eaa917033c06c94b510d551c62449036a103282c4354d2d907e5154840886b119e20ac4288d2d0c7e4dcc32188e09a5b14ac0b3845701a6491c8958d2ca10320aca2a886b107e034c428829902ce45fc3ad874721023c2c44f5455803a005c07690baa87718cc32d4e09918e19dc4714d979c42382411d8d969ea719dc7a9505d832e4172a14cdd7190a08c471e542186d240dc76d83711085505e7138e5f045a3b426dac481017e36d25e6c53f17994f66248836b09d24b029abc4790c6a52628a3cb3323d24ad27a9c6ff1fc23d4a785c369001e0db400e853b204a3c2c23e84e3228e106c31a80c28bb3135c2ec52e78f82490a6d8cdbf25ce36c473f52e79b7e0b1473f486d86d2003c010801d002e218c93c886c9537065c54d52bd89da40928e5c487237146f68e58d80a2cf0da4463927911c53aee1b488d524f222ea5acc369001e008400e801700d249e442a48b38a7a22ba458c6ab25cd22be3759416915b0d2487848ab89ce2d6242fc47d237920fe45888ad0a9e400c457883f1d7622cca0c885f069622c445683691e2623f49ab88aa9d770dac24888b1115a13bc96048b1a57a22bc27a883f06d212441b586ab2582459c459885f0f3e0ccc75d88b124f222aa95ed2bd27b2217ca0cc01d002e282c85d819701d94f6684988b0a57b20fc37593d9282e217c1b48f13238a4af445554178aaa05b48d153d9907e157c3e185d70a82425c455530b8a722f32973c54f09da4b9a95dc20b28a94abe35591678aaa4b9a8a7c1352179319e22592bb111930fe7b182f2985b30b461f823318cd45064a6911f940a2a643c88aaaa0f71504813900d06d21632818c54120193dbe09080c8926b02ac05289349e3718bc9854eb18b6646d26d1c207263132d620580c4989b03e46554bf781f22e4a57bc143000e368a534c05119ca03b23abcc4d185a089c61f43ad87220dc41ec83ad0eae10b24e7c9cf06d249e2529d1fd096a433a521c5f30cb5273e2738a42939b09cc75849838a863c1a48dc5f30cc52466406903f15051b4623f86d1210e261448c83af29120c0417d8985124a13bc81291410271246648c9087130a27640b3833320b6294c492491986aa2fdc533491783aa392a47ec69d05f6260a368c47f0a7a1b4434e8a4714c213bc4e98563204a0d2423880ef139a23f448b891912362bdca6449cd86921a744e6895312ee25e44bd80d12991273614c80c9139a034465249cd939a273c06a8c0c94c314f49774a5b9e0252aa368c47f14b60d24368892113023efc53089d48da313bc2a78f9f1cba400c18286ab22ce1b445238a4b08fa10a41d7897922f20a544be897714cb0dc47364a618666522a52dc47f14a75224a5b8f6e949713b4520c6ab229d275e1a48ea693070ccc8ba49238d5e0aa4177472da23e511a25dc0a7288e3c6c0b9447f8976298423f872c910f0a84a104875a32a21d225dc887033a12ea443c5671496248c4c180a701920ccc1a18c728acf14ec277847d0ac511fe23f89828977484c277856688ff421c534847f14ca40c434e8a61033a4a0451b88a51496275c94494b51f5a294c067834507220f64957942888ff11fc530852b110e1f343c587c10666434c1a489d706c212ec13f9416910f13d423f8a61110e3bf42ad855d14b61374520808108f6292c2278cb514a51cb64c18923053241ec50589d701a2059c1a383330e5941ee2ab8983110e067c1a7834306661cc483d8a68a1a7065c505503194ca40c40cb88bf13ad40c62af87c11fe205d44eb903114124334534834501c64abc716503b89da506223fc47f20760674491503b930603d481d89d709da4f6452090d314a61154a1d9025149550ee0b3943aa1a7) (ReplayFast.packedGroup 6 0xbca934d12f05e93eae9348db09dcb0dac0268fab1dca1934224526b850234a2934c14b0569118e1bc8462a443488417a52658a561f2a931c3351d7d4966556819913ed494682c815ca44f17141cf52238da6058495d87d09f1313a47c44a578a6e1b642858faf1fc205dc52b86fea4430c047c15213854223da824c2f92091480e1a592c9219d25061af8a0d12821e228e5c2c505861f4a8e2c5a7264546e628a848f0a0e44c421283bd0841464e10881ef085145b60fe8b4c967309cc59c4af184e22bc28b1c493091e133426185b31b461b5434a4fa1891e125426192669e870824a294ef9891e132c26183d107a6102c8984e5b891e12548b14e0d807e436a703c70b1e8531be24784951f41118601b8491092a02349cd437389864c82192c373064a118262cc22918dd3046112822d1df2304211ac23518b230ec11b8c4e98b3093411c8e06846b316470682351cb544ae9d092b904563872726d3a11c9930c6618823d048a08ac6cd4c31985230c41138c44985308b411f8c28a2233d54a4f900ca21f0ccc7fd5051866a3f22535d447284629aa7a1c5ab287d3b9600b801d01d1380671f82851c0139fe26c90509b7f4c9477e4cf188b63d0a63fc50908810fc663f8c7d1db60fc476e4927874a249a21ec551099610f42904c7f98fe3b941f78c8498ff0fb41f98c7e999b2a5454c47d18fa233349118ccb059233c26d8cdb11cfe36fa87cc013003203a26d8d4871b6133363e8922305820b1466650eb8012494218dc31d06353dce3578f7298b7316c62947578eae428e8518da10456364a851c23d04623812840c38522f25292820c299200a03449ac43c78a52137c1e390f88e0319dc9be4375874e0dd22a3c34b0a8d18b62a1862c8d83137c36045a18a6e1c02033c52d00cd00d601a85a0a0473dfc9db45d98a4e17620d2c23903494076089933c9fb70f84a424fb38cd2519269cc52b28b91bce1b68d3880e71bcc03940d78dee035a6d1c03b1b45184e12f9264813b02743094bc58a7e2f127d5d2b700993dfe95f804c9e173d8c2bd8f7e9d3f14fc93441cda93a07326f2c493261d18b695f862c9b8f083496e487f89d221fa17ec4e105f936362ab92e0834b17fc0d24d8b817e4eca6c4c54327c934e69ff804c994f020c91340738d5e4efa02ec07300b931de29e9202977f15049a34b598e3e41042184af5842205541094ae188ba516248bc0a70a663ebc7f0873302e6140409a8fb691ab498c3e548c1806e45b2338c6f30ce122ee01b8091023e030a450c20926312236021838d082e48848c548838b3a3bda437c3111e49217e15d82bf1bb50e0e29f838283df07bc42f8dc703b6078c6d441ef90de34e40f381ef1bc921be6c58d8903ea363242fc1d303b2245a41fcbed03ae370241cd259199d20662ce92868a07353c69482791b09059614f833706c1042e0ce921281d71ff40a1404d907e042c026881901d6157c3e08f4102ce04e606c92f681d7042c0268165103203ac46a88bb28f22362075c83f021601340b2881902fa007400b88a501d6229435b930b02723c4c2814139914a1adc98584ef10720cec29b88c110be225c33b92c310ee04e242fc8a51e1520e678580d3001e00740628fdb1141206e1a68fb290330594026810b10aa421ca3c885882cb1bdc026883f10de223442f8a4702ca20e457a8afb089624743688883103620641ec93b507222b8257dc4ef22152bd6530886e9073291c42f883d1072113457a88150912508257ac88d02ca034c86b87ab0ebe0614843834b10b121be026810b107e421c4374af387b2113c875486f95e60da443788592046471446381350a82224a437c34b15f621bc1a08af495f70d2c3198af585f6412c8928331106921be1a58b150d3a137c3758af515f6148c437855a95f71a741b684910a4205945414af58d3a1bac28287190ce60bec35f4af391b21a74425816715073e94780881691774f6478988ba94ab114c29580d9068e2bd2471c2f714a90136a0c804c915f150445748b1869240d2437c7c11fe2205e32183490e49013602688670216421c439881710de1b6c846882e902f205c1b4882f0abe1f0c2eb88b1212e44d443148b18a82425c4314817a10e21cc34e867309be20bc17d8fab0abd013608582fb0a9e22c4437882f066614f408586b706d2003c248801d002e238c9f48b331ec2052c0a492ef1d4a2fb440b80eb0682013465380f718d1238e4468165105e1bac29e8369256a1c54431832f20f122c608586b70dee4c2c085849106d6218c417833b09de4b0443988a38692414a085cbbf1162042a446c54f06da124429e910e9117059c0c24883866e228a085c10b110623641a8810b177e220ca6288d89107042c44188670e3a2efc41f8585003a15fc00b900301e6193c57d4883a1022efa42ec0011a95042e5df90810215216e88194108e53113c29384b5097a15643e3901c85130204791410b82160a245df883f2396223442e872910b64c1c321887290b720fc5df82890216472c446885d260e472c44184dd10b6490c3e087a51d3d216e92388a88e53216c44584dd2146491c394488ba3964c1c441d2471121216e8e5885a90bb472c446883f0c7e220c42dc85d2146216a441d1cb1106222c26e888d107e16142bf87290e3a193a394c8a90d4e1bc43944883a396)) (q (ReplayFast.packedGroup 6 0x1aac27a816702fa14ac2ab8b0b06860d1c33a87ed11e20d846da80bf052a29ac2f9807f0da6085c10a936f236e16c421281c921d603cc6f2869694d705f45358a2896170c143558e5d09ea0d047bf8ff70f2e4ff48a883dd075e4604478819f053e3c1485e8b0b161a4a8a8c0c6310a86120481e9181083549860e78b4d000e499a52ed0871fda0ccc0b3852b068e1fb41b08675052223c49308a5d0f3e11fa930c48109ea18d49308db51b1602fc2f9807f084a09a4a5091c70cba183c2e2864ea4c336d47af8d8a9aa3382c8e88d508893112402652238f3e2aca85bc1350ce6488a82dc47926a52a7e53c93d1153d2a3e84389b095131f0ca174a85a10e27ea535c9c10f3e289a50dcf4122fd1d3605b874c93cb17cc3694997881609aa4a1c0a502e51a7e34f8a8512850cf6052833c9287282c4f2469f932e0ccc82d894315161aac34f82f914351a7e3558a8513ca1a7c5448a8f06be1e240cb900b11e23fdc5354a8fa10e0d24547505b92860c145454943a10e2a3c34f8a891286265a54dc5f1151b020485b4a85932e1a7c5449087151e14ac2a3834b150a2a2c3558333267a286e8a88a1a950b1a7c5449087279e2a3a44bc3e108891bb678081c68d3f1a7c478819d0dd91a7e34f89e5132e22560b3833320b51bb62778a850d3e27943768a9b151d1bb634f89e501ae2a2c1828897112a1bb234fc19913a62a349c6869f151d2a1651d8a8c8d3f2a1434f88f09d0b5034a3b4a9b81ae2a2c542943711e11a7e54d869e950b0a641a486db1d0a4ecc9df91a506c22a2c54486430f022a14802932303322792742c33b132d2a6e31f86431d0a2a1234fca9b0d3e2a2277fc3490e452a6e4cb833b0db6065c77f8723206a2044545878b15360d7c17c8a1aa46f027418d50d5869a036486a51f1862a444604e8520a02b48e48889319202947be277819902b910f629d8f06813301642658521087a02628d1cb33081640da8c5cd9504c610a23e7c64b0f9d42ce02094529f6b11649374e1d9f6a1c4a6ded21507b6018a616c197216508c69a68e1d185a08c46de50b381c64332742c0e308ea49842224dc3809a15448d14da7a89605ea56acad50851366e274814f1e51365e2748cc5891e487c996422f9b2e33141178d9a998b369c6e14cc3a1663a146db82c91d39303e6078cc3198933066c382d3198142ce9cd8dc1057a3ae2315c62b0c6249e480f80472166462a0d2cc5d1c2239b40d28e78a3234c6c8f3871280c7001c00880ca809f013c2dd806297a32f741178bd09cff36ac6e98bc703ee36ba715c6eb065531166228e5f27ea3172713c36d254937d6284850d013d31166228e27048231226eece2b1bea09bc6ee4e2b84da09d47154e219b5637046d781f3178d36ae6d58bed03ce2f9a6d5c1ed2321369e6cb82291b4d366e71082271cad354698b8d51269e397a6a8cd51045236ba6c8c36b06da1104026492f925e39fc6c882290486366a6c8cdab046e364273fc92f23e209248f74e0584122cd26dcc60f0c9d368687991990885364e4af92371349293e2968e7e948b29146dc8e19044e391a522ca451c0a08ec6c94a45845e08a46d04a398cbe16f4331427784ee293c522845914714a961b594250099389658a85ee98b3006c9524c45845608a46394c418a3649dc5264235846a3104622822b18b131166208e2504823112620c243048a08b462054559a76353c1388c98a897006400580caa887123ca6052a9a552353aa1dce11047e38f2a14cd9f1bae36baa12c4750885007e006801f02854ff627a908b1f6a4ff4a25542182a2436c26a54198026001c0a14d3789d24a2a618c0011a6d092e618824aa8230f6c93b53e580762b248f386cea5171504815928b206112c62a084b09c070914701512b859631a2609cc13045608e466e4c13982608b460b4e4da2563932806d28b2019375e113822d1bad30ee113823d18910ee69f28dae849750a461d824b077130ee6158233187536761378dcc986730cc1158d9ca50f51b49438ccea7ff02142fb8216a7d317042fc53e59c2208c462e53d99cf2092c62e53d5986a36bc1158d9ea40709145a94cd98bb63ed2661c22b1985334e1698cd9044e334a6ddd4431b760b241658cce9b7733b41698dc09b5316cc8cb4d99821203f460547d5a4ae08fc11e8c848bfb35ec6b983a31aed168600c8d988a9714fc273900c897312e40f681f31b5112e672581e91b750fae06a90d4838f0d2c86786a10d4612e436d854b0a6e059c43b8805240652b43ac8fe1038e16842fe8599048a0fac3ea520382ce480a356c6f10d5942de27990b695ef518c57b43f988ba467409d87c31f5e0fe29dfc3610f021e249dbcff12016294a9d9c29906924eb683290d0a74344bc178539b855e0acc6ed537d844646640b88520a6b304bc0a1534d985a08e41258d929f1b3bec7c653478a824d32858c4f10d4e42c299ec2f927a9432e29b90caa64711c48625321866604ec8538f1f9e3e4772987c09701d92e6e5cd8bfb192603f46a34b9ba61e04040848b9aa61f2ea407f8c8ca617351c5da810318414b9e1a4834713c53bde2cb81f11ded4b862a18420984b00046128d370462344296ec53f1e0d4b2627384d4a58f09cc69d52bf874e00d295cc74b096e52ea95bc635255f02fc21052879b820ac46db526d8396) (ReplayFast.packedGroup 6 0xfe48438abb06923f3455c86eb066604ec869894505320d843c087831fe23ebc0b9909d014e49fc3918a91154618fc4f5c543218d272e9fa8874912f059c46588cf111604e40678aa308ea1f3c2c68647112d23fe33a894c8eab13cc92243f987f2125c3aa86e99f3e1e5c32b853d1cba11c4026830527fa1ba438b8a4b0dee33ac95e891d10e20c3c36880c925a2092a3fac90111fe02ac3fa4755892e292c49f887087f30fe461f875506960ccc93392a2917f04d4a1b47b79bbe4dba3aac4970eaa074435583051fee2314339887105463eec29889dd02760ccc17c84d90f6d21c618284f521161aac45f47b98102121ca5047558d5623148a886731f76270a1fccc3f210e0c1485f86eb0dee0fe495e94b71f3e14f448e80c90da21aac3cb8a4b0cae3c0c38b824b08470c2c18782ee87f31aac4628ff70ce60fe40b3842309ae0ccc3dc88c4844301ac08b811d00ea41647b6822107ca027a211ca7f02760ccc4e543f9940242fc375887110e64ff409d83330c3e0fe42a184231e920f74225867308421d548f143f9827627ac8a683f913c6242c243917ca17f0c1427a84970d5642fc2a78a4b0f2e231449f85e5284b0bc4a1f936aa17f509485f94a3157942fe85f9424a86f01fc9b75425940e0cec09d923d14024af46758cad13d6242ca1289e2a7e31aa43528f1aa17f0cec9f8501ba6d60bca211c4d70a62156485f901b0f8619cc1b78faf0845509605387f4a2b702ac4984c3f89ea1aac1828c3e9c530a4482b4a6983322224286818f290611c48948e2915ee47bc8ad8a68a8431e0c7f092670f194efe1508110a7430ccc8324f27a7423c9a832c349200d3e9e83288169e3f03547d3411188b6018408847f59e3e05ca3dcc6730fe9108e2a186311e921c4c28d832f08451d563dc80a10ea94db62f884f11691108e9b6842292070d243218903102d477e14c93bea2ef429c3a58f41030a443c82ec27f232905a6182855509ea065c8bb905d02d2477a481c9030e4508163558204a83f4dac17850118a8640427fdc34b1ff5443e1a5813b221d4dae26a85c926d54fc633f93f0a79f0d247e64943a54a250c36853a182764f3a82ec4f50d560c1485e947720ba125409893a0a22b499c7e44fcd867614c433f8fcd22293a1618286ab1d091236814848ca81b072c10853f584fe50b29f8c347254547ee1a091faa7bf17d48c253cf8cfe432a403c9fd247a280a237d1dd093a29f41b784f3010211bc40352a5866e0cec368506ba54a41aa489c299052a244a9cdc299052224829a9c54923154d3e1a98f0ca69b0d4c0b6832ca67f34646a481e51751339601b8ce501894cb61ff840f0a414c5e13290b304d14ae6132934104d13b961b68ee4a54b19340264fe39fc647f250dca1b0e650ede1db912ea547059c85392b90fe9286e50d874aa4cf19cc46242d785460be416b5261826a4dba91ec4d7067d488e31785e90cc5429637b9041923a1b427d8c47d27e13d3e06a84309e13229444a88f09b17421c5584c41813213525e4c3e10c292c3691e826496174c94a234ae1800e530a550c0a715c12a7e28d851d064d2a3e36786a50d2d231e23390a517923102102c4f5060a1b4c0b0820505e523161828fb0917f0bc49118013039d210e052829f272d0a3672e8f7f05190dee46388c50045043e34f810f06f623c414c884312b622fc4d68a8f0692296668f89e585f60d8a45fc34f0d560c14930484391e2155c0be8347033e210c4d690871362401468f87c12702508c4b68f211315210e1a3941f1342154484386ab1e0a42f44d8805f0072410422f898b072650821bdc37b21a6256a1bdca8f068e0dec4d684df206a347c58a89af0a8618c417d85ef06be19cc1978f0886f7210442184f50d560c1414689af0a52151c1a383351fd64cf433989e512d90a3618286ab1fee4ff452c8796838b155c0be9161033e453a087c69f117e043c14681c51416065c478908706f529ee199944886f70a641bd8ab51e9e2ada1bdc3492096297455941c593f227dc6c59495038a0ccc17d908d137e137c9b984fd0f821f143e6863f0c9a1e943df878b13da1afc1b284bd04f610ca146d0870dd607140b68a0b069e065ca4788f105320a3455a855f06664f7a146c2991efe150c1a4904b0a560ccc1b087892016508c2ae8a7708ae0dec54e41c593f60d246c5410f8aae2c2c84383050d5613d45868a0b21760d3c8338197019e0bcc15488f1038a015c49e8299039e17cc3698673236a16c41468349156e043ca118ea314f62d24550410f86761f0c3e690cb0f161d2409a9369021e117c53d428d851a2adc19d90070f061e24865900b026a508c9b48a7a851b0a3419d8fc8851b0a6419990070f021e243b7900b051a508c31f8643153d2c364fd89f906660d247e48b0d0ce62792585c3050d5613d47f68b0b187f422c8a890bb069e30fa930d06705e60a9c911c4f5211645449305181846639e27a7c33327be26fa6c5d04b13ed2c364fd89f913820cec14a93be94bb0cec9df48bf917e1a7a52cc3dd230122fe52e88bf210e0d1c8259223156922fe52e88be944b0cdc9f948bfa10e22fc318817d0a562ad41a383330a8e401c1b0933d11e20a44512848114b201fc1a08d8b1b6a02fc53a91b7084a09a404b85f51e9d29ae148933e94bb421c52e832f060a))) (q (q (ReplayFast.packedGroup 6 0xd2414c917285af30fc0b281810666071439684bb210e067c18282d71d7a27243a5c2f91ac10b5e85e8135066614ac3fe8f210ce6432c3e1880923fa1f2c25a89e325ce433a0e2c72d210e14ac0cf874b06660b5c4a790bd038a0d2c09a8faf14250b5e19986ab0f3e0c1485e81c5026a1d3c7d787790f8647f425b84dd1f3624b41a28f21215a0bbc48a867305ad1d2e39684bb210e14ac199890b12121b6c3a58fff11f51d2e4848fb1121512ee396819f11e20ccc087914f09751cb63969087112a0ccc4a4881d1042071c4a3472d8e5a0ccc0cf890513fe421c50090bd026a443c4ff8a0106661ff433990cb1f991cb647889f5155e3e746c54185830a23c2231c5f108c50616396810e830320144368181030a0ccc29585470f3e0d2c1b0829120ba11fc3a5934b0f71061618288ab1cba139c19981850696059c43d8a2d05f20a543eb8ffb14a2033c06c81350c7e2a940b093dd08ea01d4358487ba7c60be443d887d038d0616355830521da22ac72e816700fe1ff42f98217227208543418135027e05048f484a90396072478d8db50b1a3cac0118d39043e0f940bb86150e9618fc8ca4181a10e0ccc0c281810a560ccc0b383470fda0d7c1b082f9052210a451a87b9026a499c85347b991560c1472e84e7217a1ee40b093dd00ea01ac08e811720b23db410e8df5013e0f7c85541818a561aac18290ed115639740b3807f0ffa17cc10b9139042a1a0c09a813f028247a40e581c90b1a05dc01192e51eda087c3a58faf07ca3d043e1809f0ab6033c0c04185a10e0ccc18286ab02ce139c2478abd068e061451782f9052a1f5c06780d9154e15449b582f305e20c641848d2a830b1aac18290ed115639740b3807f0ffa17cc10b9139042a19cc3418135027e05048f481cb03921634865802325ca3db410f875907ca0614067809e94273e6c3e194bc8d9b013423a8d908d17139c34585e50d9921b661f8805218e284c295833310da0d2488a89c705f2422414a878120ae3fc425a84dd102e278454d89f290db22ac355830521da397403f87fd0be644e410b82150ce61a0c254813f0282070c0e581c90b1a3c6c8f98db525ca3db40118f2b07ca087c04f8615229618fc1a48fc913c227a443689f2915701342a888aa942714ac35583050666421c89d89c905f2284c2ad855d09ba112c4f180810be21ee484f90aca277421c503852b0ffa44e433984a9026a47cc7eb89e30f8613742ad50c78666421c4ff8a0110ce431c887c9c305f20d24a10835ea1db139c3459426a1cb05040b050c78db60c1472e807f0ffa17cc89c8217042a19cc341868b23d20d2409a813f0282072c0e4858d1e563f5c0118f1b043e0f9440494b10c2942fe24092b6a0bb4174a164f99889a43a23dcc0810be244dc3dc438382820e0a402cc3f02ca3e64295833309ea421c40290bf156e0d2c2a3835f05f2289c03f936f026a2a268b08f9b1f5e2a2285fc167210e14ac199879f217e28a41a387ed267942fe18286ab09ea01fc2f9936f0da604d43398347214f3e6c7eb8a89896e2a22402d0870a560ccc4fc89fb0db620144e08fff85f20d244a04805a10e27ec18286ab09ea17cc40286d29f3322d445c8aaf13ea0ccc6c581c78a6e059c9f18877038e0b2c7cc4fd78676432a7e6c78320c93eee31f91a494d3533c5344637a8c618da362c53921be11c482286c50bb60e7c7984fb99f5e3f847dc87329bbf377ca234fb1900a1ff275ec34923bd377e3e6878b20c92f16326913a95433ffca23443f80b210fc9874a578b92272e2478bc50a7e13fe79590e4885b14ac2ae87c10f861e941eb842c890b113c242920687af123c27f83d714ae148248cd1bb0ab923fe14c8aa0900b19cc1a48fc88ffb1aac1818f968f8f190c48c927e8e53190c376c729263918b672e9003060a1ff2242c7c70ab911be09f8132875b110c02641a393ce068c4f8433f89b211341d64165867e05943168299221d0fe61a594ad100a03e4376888a82cb0fe437b862d067e11bc09d8349123a05921fcc33f11fe0fe424248ff867e11bc1fc8fad068a3f3447f4943826a05ca47fcfbf1405201e29d8fb082cb1b444a1874502c918b619f846f07f218b41998fbf120e059c1a591768c5b0ccc237819d09de28ec19f862d0696059c19f846f07f23f348538faf29121e0c99e8a308c5b11bc0ce84ef14760cfc1fc90d3090b4f3c501433f8666421c1fc862d140a23fc84383f90c5a28140b390a70e963d042379281033a33349908a81090a0204523812b157e033c19f8181896e0602316cfbf08df0ccc2378ddf1dfa1f343c587c31f5e1f047f883490c5a135c1fc853120ae401c14a8291139621ac4348807138a275409d86eb068218cc7eb8173213a19cc050927f0ce21c64134826b13e2142410f81b9120e11d493b858c9bbf18b423783f9210e528c502462d866605b423784d707f214c46ef83491dfa415c3e087c305323fc47d785d7069e434c9cd813b247a05cc84e849d129649fc1a08633127618b475e83f31265377e23783f9210e04ec91e8abf21a6253426b85311dfa1f4c25d87c30ce62a647d785d702e6127405080a506de450c533446f87f2421c2988abb02760ccc1a48fcd1572377c4fe8167214e1d2c3a78f410f6604e48bf91891546251425b846f093a43b45484ddf82da) (ReplayFast.packedGroup 6 0x1e02374c055002a4dfc502834908ea0ccc434886b0a56043c2748a030dd21b6c7e4830100fe52e44a081610596050409f817322964282376c01500aa4dfc502847510d221ac08784e918360f6c21b817102de485437490591eda0c04872455d86ae0054213855d0dda067c0778d2c8ddb14ac02a810f09d21bb41a4879f0a8e1c841998a8906be0a2409a82f705f215043a1c16100fe28c2390c52b09d2015429f833315120d7c09a82f705f212b47ca816106de017c03f879b14311bb60b3852b00aa1bb48438af315311bb60b3852b00aa1bb48438a67068e1fb451246ed8902043c29f8427009a13a424780551b6a02fc31a838106f21084287851b0a3a191452a8a808c8b0d449b986b3291e191415486488d8b01548438abf14ce0d1c633455d86ae14ac02a8015021e241c1999087140a190c2ae86ed13cd1576321834910d211ec4ef84dd08a6415c42d82910d8a033c4ea807f017e46da1abc055002a043c27488cd1192233c465894513fa0ccc0b3834706ae2a8c9bf8abb038e2ae43758073086e2a4429a843914be0d045df88970eb23d047d7878102ee4cf409a9437145510e629a80ab05224e5a21bc54108ea18c453a90b5183602f46de8f6c86af005402a89fd02ce036409c875b0ebe40fc4088903210e2aea144c4e915120d7c09a82f705125342086c6b51491005600a90bb019e155408784e9091e0154086852b06ae10dc21c855d06920a6447f889b113e0ccc75e9057152e13740398a6d26ee1a2e2368fdb095616322aec05511fe2a1a21cc43706ae0434295801502da043c247853f08721e043c187891fe23ebc805855b24ca12d42ae8f070db20d24390455d80aa29cc1a483331f2a4264390443986ae4e8400a443786ae043429580152176033c216c4570c86216a1abc10d0a56005485d80cf069e434c2aa810f09d2123c02a8827105610b4499863712760d5c225845912564ddc98a83931fb61abc3a1858c86af434c02a90bb019e0054086852b021e0d3c21689330c6e24ec1a4833302da1554274848f0aba1f043e68ff10f1628941b0835f12420bdc21c86eb06820d5c21b94c08873252c8678ed50d3610e426a46378c861212216c82b104e033c0b6853f183618dc49d864310b6112c229892b06f2012c1ef8f71011a1072086c0152176033c869816d021e015446788cb128a0ccc1a4829920ca1e043c187870f4a3fc47d7874712062a8c60d8a91014e1ccc086850108b61c8453e869b26290f5e90f923904cd0056345852b2176033c08780550e9e23fc0878055002a0f5c9bf8a9887af05b4274848f0a7e49d41ed84670ea23c1c93b88e111be3caa00ac055021e1a2c295874f2176033c274848f002a2a6454393732582115c31f838f1231005686990bb002a0134087868b00aa14ac3a78333019e05b42aa84e9091e14fc3a88aab08ae4d8453383d7157e1bac03992d3068202641ee8bbf0f590f5e02a845726c2299c29f84e91d4610b43e087c307221e941eb8a8102820f7c9ab4751a176434c0b685550de20264960474fa176033c869816d0aaa13a4247894d0de24dcc960863f0c9a026449d853f090a24ca345d0bb21a605b42aa810f09d2123c02a8abb128a1bc49b992c10c7e193404c8aa3053214fc34543df87be3e541bc8479027e3dc21ebc53f1f2a0f5c93e8a808e874fdc9bd472d87b23e62087c05502ca2ab408783330e5a23c43a18ddf15691d0e0b2810f00aa4dcc3268f1f15391cb602a816506662ab4295810f21a627dc0b3872d156a151c1a58a8906c20d7c09a82f7051229dc26e942f20ba1f02396d3730c9a2bcc54e46e980aa0d245018a5d0d8b0a544e246a7832e05ac928468ba88a2a42224c36b06da1122324d22105dd187e1578e44838b38441408de683031a240e241118d4e1a2c341861e80ab059461f81810a9e13b495e8ceb0222123c29c9037208a11c431586ab14820c143cb83b705e24054798908b0d8a0bcc02a80070022031418c83091c42462a315d20b292e1b3a088cceb257a13b42a7869f11e2029c5208e5d060a400c4628797195a422c33985e50c5604440b388770c920cbc95286e919e229e2374ca4d18ed19260b392bd0d3e1ccc3c887510e8e19247cf8471143e4efc5384649944e4efc53c41118c56231433992bd060a32b42768a410d3e33ac47889c113b60a8408887431fc21e3437489f88c574af467588f10d3e0ccc54281671435187e322930689773cac31c858c85af3db44e542a7833a4d420c2c67511e106060c08185051b1a244624221a4f21a241b481c589ce28442a0902720fa18ac3759084830b060461f81650d560884295810f07d20a340b384f51cba0c14462915121163fdc3409179066607141a58547030a2a241af813505f242f40b088790246047452483f0838b0ccc15386ab22a2397414681670dee459c0e28a28854f231472e84f525861922146c221021e0fa4355886310c20ccc18288c522a24ff47fb89c10c3e276c8bc82f91d6a11647558d611d4a3abc1f983411ede31a2110c6ab0dee3aec4fa88b70666059c8a88a23038b0be44628673060a4ff4355915109ea21c415182a728ee067c146869f0a6a1dec09a822102c1060661f81650302071444a8165187e06040e2872d210e14ac0cf833305ae0c1425d874b138d12ee5038f2113c2)) (q (ReplayFast.packedGroup 6 0xd24324471b817e4e62298c2950e35123652d90f088fb11c457d4439a1ce33fc8f7435d89b619dc246435785fe0a541ae90d082ef4da4897413b8d360bfc055c7f30d7d029e05580a70d8a3c2400a40a786ae14f437b84ef014e0ccc05589d302ee4bbc885813b0906247423e87f50da10d5e7df80a7066602ac00a81770a62425c83c87b30a021ffc97a810b121105de08588f0814f03d400a82fb0156159c0bb869d220a1a7c05383570dee291c4e989db123a1b4406492ed18d21e1418087bf05fa27021abc5670156005417d81770d3a441434f80a71f7e005417d869d220a0ccca4989f91f1e1e3427088011006276c3a9878b02e629ec09a82a126d227020bbc56702ee1bdc199801506ae3a0c052904086af13bc055869f148e274c88589db089611c439c89ec82ef0ccc00a81770a62425c83c8e830f66140405387ff152a4bd49c689e882ef02ac02a869301ea00540bb949313f61584077931113d905de05580550d2600540cc938d156e0a6433c8d4c826f0ccc0bb8745087102ae09b8a472306533c09b86eb0dee138c29c848f0a9e51c49b1891d10fe1b44952928b1b2e1e4405280ab1202421c1ab89348f231bac6398c350e16321411991f118911e1e8e783288ef7163435a8c408eb30d2496d475188be23523a7c04319691d0e0eb8f7a886b145421a46b19b221ac2087c0b7021d1cce1228c2886eb16541ba471ba12a0052376c6f126991ba60148ef68dbf044c46046dda57a32b2362cf13002919268258014870713a41c1464588da3f6a2afc55f0029015635b80548b3751e400a45658afa24f221ac5090869033670680cc894316cc250455d8b564e3a295c44d23a504de09b8f6087f34724a4880fd17ed0cf635a8436826f0cf409b819928e20fe41ab890887f304dc1ab8015026e0fe43398f87026a0d2447e43f9867a066400a82fb026e1a7429c84e30d6e0d2414c8fa311fa3cdc4f9813509c22ccc7c38f8913c216c43349440867b04dc00a833b07f104de8438333026e066450394710cea253a09bc01505f600540cc9471210e05c409b829914f50a9677d837e82e3424c48541378f0a1efc3c18fe10eee3ebc00a833b0a6e066435b90870a72138c2a7848f122e19e497a8a951fae1bf435e85010dba1b7c09a81370c2e16442e7833d02f218747c38f891f2a02843ef917b0cda19a49ed871b0c9205c489782a5068a3c749f382d5221a2f2c4e44439a0fe005221bc4d30d5e43fa1fcc2fb20ed0e0607c8ba086af0d2c00a82fb11fa41fc3ae81350f0a12dc7c387bf25fd0a268159146834703541444185891e3e547c4866d24d105c62478f95230d059609f93dc802b00542ab805502ca05c40d18ab309de0cec1ab8a8b0aca4a040c2925886af0d5c02a81a302ca00542ab9259141627da1abc17102ca01540d18ab30676059c1ab8a1b11e10d5e08580148513190c1a4829920ca3e9c8d28781097a13f49a241c7887a0e6c7b641a38346460c00a41a3838e05c402a81a30676421c55f41a38512071c02a838106ae19d40d1435780aa0d5a1c0d4710029071e1998381069200540b883f928e2071a1fcc055086e2a5c44e889913ce14dc1fc41c782e201544a58907104a20a40e344378a6a005402a8299014e19d41b0939714061e0c28085371f5e3f844a18fb68703533c00a4171802a155c02a81650a7a05c452384ef0ac628ec81292ef14ee112c23892590d3e23c454e80d10532166a0d1d087140905c600a84e3204a015400a81a313a605c4199853d07024d8c843914082e30ccc00a84e3204a05c21c0c4e31e660674794815c82e3015400a81a313a60d2438e84e30a7a291c9b192ef1e5205c449d936f02c2241c06c891305ee059c3eb4357a10e2532144cfbf0029068e09a801509c614f452393630ac6409497788890896421c0d1832f254a1bac63b41a380aa05c4483894d127624cc0b3834b01b24f04860417180aa447c1a481a302ce034444587590eb63ebc81f873314da05c454341a380aa068a0b8c6431e9d05be318815f88f20f7ca4c410f89023d4200ac15f112a00540af80f5033e015408789fd10d621a42958333053205bc4f8937f140a0d248328ebd20ae1e043c48a03096a13747f8900b0a82277c3929447249211b41c9863f13ce0f7c220416f81ea109c06a915282bf015400a810f09d20d5c295816f033e241c1998167068e2a243f6813502be0d7a0b7c55d06ae14ac08784e9087205bc0b8937f07020d242a384370a820ccc14444378a56151c3cf805506920ccc544835f267a04d417b87428703059c295805506660d1c3f68a8906be4cf409a82f7295228ca0b8c1670a560d1c3f6817082df10e42ae83570a56015408784e907020d242a3816f1efe05c421b8a75144a22120b8c05506662a241af933d026a0bdca548a2082df0d5c2958055087215741c085470f3e0d2408784e906662f3455488db15120d7c60d933d026a0bdc0b8816f0fee05821c0c10f00aa0e048438f7f11be10dc55543818902043c29f84e9091e01545e686c51b6a02fc31a8381084242d4287851b0a3a191455544398aba0d5c02a8015021e13a4247886b10d227c4199937f140a0d2437689e70dd21bac039843913aa18cc1a08bbf0e4216343a3c647043e2f22390c5510d6a4e4221cc52b0522289421c9057126e) (q (ReplayFast.packedGroup 6 0x4d4436c30502c10df618b911085c70b8c26a40a786fa029a435c2ab065921a636d8fdc90cf3984628810517bd219636d869d23aa40e2431c5330d3d211e002832f108d21864b190931379216e002947911c9211e4b0882711ed210e0808107172120ae0828c069053257c413d0050f02419240fc9bb0c8626923fdc52f0cee136c3fd433b89b60cea2fcc3a10bf11ece3d9881e86eb00ac1ba4825800a211a411c1132435208600289b2903f3b245f883a71d81207640f881d10410eb61b5836d0759207e40f8c089043328407d8e56900b1824402481f989e0404636481d820e03e4654481996622d5c11e8ae2900b1bac9be48038dd6510a3fbcc1518d6126463847f583b6077c75047f38b5651ca3c3c669260502ce059878717b91f9e2e3944c8ea7089411142318ea608c23f1c09104a246ca3c3c7871cad1f7e01d93188187089406147d78a1644723e5c50d22b11ee67e9851b25c11ede2018f748f671ecc76183a917dd1ece1d183a517e51eb63d48db30562332a3d4c2af058e338a3cfc5bb0b2e174c90b802e8f37123c964478da65a0312118c231189d1e1e07f8ca08efb055c26a477b8d063e5a374c299052a239a059c6e917e204045cf40af815e000c059475da2620ef481b47538ea62e5c07c8b9e8ea703f40818c088e8b16743f388188e730e841c446e9821203f465446c581ea03a2345c1ad1e55192630e87e3011608e4058459b9eda1dd2056c2511f2500a601480ad0dd115d64bc844f12f5157e301866085cb0b9426a45378b5a448a29ac8eb06e223c2298c3a1091510fe04191f30bea486221bd4671d990d6e4ab895506e2256a1abc99f06e2264a19dc69d0db63d4a199c0011ad10bf60ee8d8e85df2dbc9b542a58aea403a0e6c4e9205640320c2c46907b64ebc78341838296330a0bcc13102f5057e1c1815e812b02540c9417387060b5a0b8c48f0549051e186831105dd051679587868273123c52b41378d5e0aa483340a788da10dc98a40a38c86114406a92d881131ad4936405586923e9a002c0890009005618084e90f6e41ca002d087014600143248345002a157c3e6878b14f61f0c2eb909705f60ccc3758055069214c41378291053221cc4fd89c913b2242c274816500e60c041a094371c322efc0a0821d043e0732051d087000a19241a48015000a157c3e6878b14f61f0c2eb90970c9201541998faf140e27ec84684e90a620a6484e929b117e05c2044c005068e1922016c27f25d1001609c8137002a0bec19980a30696059c00a869d014e28341af92eb22ea19ec27c86e30dc21e043c184b7028a051c09a8673232a4ba47d78a3f0b7205e42c9802d011212bc36288b511720012051c34b0b36059c00a80a711a2234c19986c50eba23f433d8aaf096e04d433984e90146405c549413982720c0409b80a700aa0d2400a869d06660bec88289f509d2060c0cf817320e5060e00a869d286e05ce09a91748273029c02a89c3014e015409b8349027227fc00a82ff10ce219434e8333220a4cf44fa87810f0a123c27480731fe21efc40b82fd13de2774390868a8273005419d8356826f0ccc84380a7030a04dc3628ab0826f10fc05389490a6e06140c1834706020054274943705f604d40b9829114c6005417d80a7068e059c1af81370f0214d47a08a95027229d45534173814e0d6c7238e490f063ebc1a0830b02e6298c94590a28307029c517801505fe029c4a48167068e0a543eb835b01b21e045538f41030612dc3d485cf0ba22a3453f418580aa029c0c242bb9c8a0aec6d74537a10e14da33ac081274d14de02a80a7002a28048498abc887f0ccc02a80a70cea06168438a0080ab015439c8184866f0d04a2f418580aa0614869829102da0d2419b80150d3a029c9d683611f4e1e043c18ff11f5e38b4878863f0a0213e436c93b5108624c44a389eb127106160c2805484fb01340718e26830b09f400a869d014e05b485d90d3069e247c411881f06920ccc17d9105087e23c43758341091e01cc194821f030910fe34e835f20ee1e044a38ff1185a205c552427d802a0bec13e41858aaa061213ec27d06020d3c4eb427d814e0d3c07a8753142d08c65ee80f71941015613e87451eb20152052c0a522b50436064853f2319015613e90d3002a029c17d843f02da236446b82250aaa2524052878d1562123c27490bb00aa0c0437580730a824a2c8c685210132466426a810d046110fe86980a7002a0cdc51782ff03661df455884e9052208942aa8949014a0154375854125164634615427d8a6e421c3bd90d3124a434c1a790bb02da157c3e6878b0f8a1efc3e185d7002a137c2aa833305f6192484b8a7b0a6223c413e827504de245424784e9060210fc37583410a820c9c6f680991f0110fe17d894f1d6e387c81c843f208d1dee14c855f0f9a1e2c3bd479182964fb23bdca7b002914de0b6834f00aa1baca4790d321761554053801506aa298c46c894906820a6419982fb064e0ca41b282a9043e1e0c2eb90971562123c0c2c4e90a822efc3bd4055869e434c0b68555210e029c199801500aa252455e829905f619e4793853706ca2ac43c1848f09d23f847dc90cb0dfe2a5409a86d90a7e405c783922b0d5e06123c6c01506663a0a3a9c299052a244232cc4810cb11d162af87cd0f1600541488a7a8e73) (ReplayFast.packedGroup 6 0x1554316900302d1230692a8d569173001c00980ea914747849a08712912f1aa485c4895977a353c0818c268edb06e42c6421b8bfe1db410d4871891e4b72434c61905e5218e32586471c3921862f891848f7318cc05f87b890b73324752479f83b21e7a1efc36d07bd05be7bf816e8f53216c7e94733848a1cca1d6c3ad24491dee18393fe8ebb0b043d447478eba3d5237ac6f50e8d19d62798674886b143c21a46a58d4a1dea29bc4170a6d071e1b581c687bf0e0c1ef46378a4e18da0b7c38302dd05a672e816890b73dfc463404f83ca013a31cc6f50c71211e1648cd28e67304439945658d521592242c5270909026626780989053311c61947a186961e82234c3db08d24d2490a874c8a8f0d2c2a34095812a0642400c00510951fe600289628f8f1f549ec925687730ee461d93d48f5f1fe49db88008f4f00144ae47a186c2151e3c085471e823fc427d84f925951e7600289bc8f33282c4af475f99ba39ac24c8e768dbb12646a2467b835a46c43f2462b8a523f8a30cc48f09ce4daa2f5c29911e5126ea238f19288e11743e187a10c3110e60fa81db1a4500060008d82850f09ec1438e1086b708ac71e41a398d239441228eb4827715c48f54067a10e001403340ab9fa24dc43314067821602ac1ad8f9f027611c403388f91352274c21c896280cf02ac1ad8f9f08e2291c09d81a310f223bc24d806711e1068e055835b13a63e7c238832f0345126e344862a88731144069849b0cf50d6e09d80ab065e0d6c47b88f9087223bc2388533206e21e41ae88f0887323dc36d85670872112c2418879072217ac86a887c80cf1e5c46285cf0ce6019a2f5c8791f5a0d143e34439a06e10e424dc3050db910e64788879089a0dc476d8fd10f2d0d6e09d80ab0ace126c238903706b626c4299899306ae116c76d917922623f4487391491ba23b8c5fd81f112e90d6e055849b08e240dc09d84390ace0cbc260835b0a6711c499184ed0dba17c40aa8fe4898311c4a41449b827610e429980ab093626a422883d90982258c06985eb090619ee4c990d70f561d248cf8a4b12e917ae4d488bf12c513062b39483287a222424180cf0a72264c87489b10f4e0d5c26c867f21e9126e1978fbf0347209c0d1895886bb14cc1ae435b904e2554442835b08b619fc76d91791dd110e605589bd065e29a444a438187022e6209dc13b0ace267c2b388ed13a60cbc438413b865e159c09d869f206e23b44cf84710346265209dc567133a04ec24b80ab09da159c197899f130e1b6c26c93a3127e1e5c7df8305026a4a1c95d88688277125c05584ed0a9e24fc8c78797118a1aac18285eb284902ae00280ab02760fde08588f486bb0dc426c867f2052126a09dc0ab0ace0cbc1fb843914c20cbc2b380ab07ee10e409d947110c60d74452896286bb06748ff817506b910e647688e511f20d2c34e885b05f623dc29e8afb089622d4506835f11e21bac28084f909fa1e0c33d87a10ce64ad49aa871087ef02ac085856711da23e44e988f7297e4b6a09dc8f7114a226a055c0ab000a26ec09d83f7135a274c4af834b0ace266c5239363131e269486b80d30f561d7c40f872687ef00144e9895f069613bc885844b0ace266c4af84ef148e11f44c789a501a64e1c19f87af00be01848ee926112e104ee2b380ab000a266c4dd88ab027640dc7b0819912be0d2c2418471131e26941bec39121ae1e7481f84c1101a433a09dc005065e20a40028199290626b42b3899b0906263c21c91f8819348fc61340ab8156032409d80051ec2159c54a853909de153c3758341198a261494580a905f600146348c3502aa052c0d9936f12e904ee064800501563d840cc8860819302ac064876b0dee3d840cc8539091e13bc2b3854f0dd60d0443f8cc525161b44339870b053e04ec0548c35190a08cc624831526c60df209dc00512ae0bec3d840c981561dac7b081990ace032409d853306ba0d2c96d435d800a225c4aa413b800a261c4ab84e123b503267b081990f3102ae0028567027602ac54a89b113260d5c064845b09b60d044c280a90cfa0fdc23e89a88193159c54a80051326116c4d8852d06ae26f433b86bb0ba225d4180869322de3b82055c35d13a61bdc07a8567065e0d0406486d10156209c44240ab853e1a7442380a92236136c33980aa908f001445a895686bb0cbc2b3835d02763efc4238005135e262c299889789c22192423c32f11461e6607a88468277291c0028897137a159c45c896301ae26c433b84db09de03d42a7832f208a120c28388c11e2a0e4c9798799053202143be813b12e9230600289630ace2a5407a89a908a222fe06992fc9173120ca414897948e00141978897276626ba44bc32f0ace0d7407a848329061a4c45c889708a219f477448b98906520c89484ef1e2a0e4c979879905f619f40aa8eb8912f001444e889712b10d7600284ef133a1a7c431867706ba1fec96a813505ee3f044ab48b78d560c1417848b585f60d2c79a948c915700144dc489d800a269a44dc00512c1226665880f91cf902ae17d80aa90c714bc43148978696414a44ac82712c1222e7e2877c907b001441e483b800a20ea442c00512b521f600288e490f700144aa4879800a23aa43bc74d083d21ce5d48d4903e23402438c82712ad21a6002899f12ae1a7c1a5852f10d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x499c7fc45ed800a25f21e1d4170452090c71e43b5876a0f0c26a43518d660d449e6459b800a26622bfc005132912ee02d82e487cf001441843e1835a473a160c2c11ac10e76002895085bf2c940a583ae828f13a424786b50ae2150416f93770b8213542e28147095e44d4a008fd8828f123c27486b505be13542e285c1073a051a16fc54105be0c0448081470b6e0f8438583e7097616f45b28b4704f22e2a25dcb8916ca2cf45a38b850b2208fc3a18acd02aa2c921f3c5c70b86196a1f0c2df095e052c59243c584aa46a216fc14709d2150424782df0b92171c0e585c312020e741d7cb73171e0b2459e439d8e16196a16fc1470d6a09de179830905e1051e35a814709d2123c16f8d3704ee0ebc17982f1078a4ddc2e084d523260e7418c85810afe13a42a0848f1b2a24bc29b9135095a1c1409f902c878b1ad424784e9075e0bc41798b27078a10a42ef9192878b0c6459443af8d6a17240e582ef256509de274848f04ee172417082dd254d09de18082df1a6e13a42a0827707c20ebc1f38ac30e76053c1e284ac87cf150416f8d37060209dc56a83e0875f34dc9598541158618c46cd427786020b7c69b86b5028e13a42a0848f26ee170426a85c5073a09dc1d78c2f0852152404386591b350ebe3758147091e13a435a84d5073a16042bf85411df60eba13bc14705be0c0424784e926ee170435a84d5073a0f9c2c0857f0a821c1413b85371df63c5c2564277828e0b7c180848f09d24ddc2e086b509aa0e741f387051a6e150425d82771b364d4a25dcd370b0215fc2748541091e12ec2cd84ac8977053c2a48e0b08510f9e69b85710a82123c2579135027e053c7ec854908520f9c20b880523150f9e2c0857f185e1d3448c42df8c66150416f83e18a221c5a16fc147091e13a435a84d5073a18cc2c0857f05be09ac1328091075f059401142df891e13a435a84d5073a17242e085810afe15044808301042a01fc16f83af027e32fc3758170875f123c27486b509aa0e749bb85810afe051c2a090ab02ca32fa16fc4e9091e172418086b505e20224319831904d109de274848f0e42027435a85810afe4ddc26a852121560e7404d8f16828f15043d181470a8213a491c921f0dee09dc70586d084ef150448a8301028241f40258383210e0b7c1d7842912fe25e44c0898504ee25da16fc541028e13a491c921f1c1509de29384591f51051e13b8541122a05040068147069e05b416f4147828212bc2a089150682421c274870b00ce19cc17b907d2472487c1c18147000a25fc4ae89b3136e1f543d84277828212bc3398541122a0c0417b907d09d248e490f804b07060f8438583410bda09da1f0c141095e19cc83e854109d248e490f804b07060f845bd8b3d15de091c13b43e18c6614442a0871684ef15442a9854f075e09dc4bc8981130a25fc293869d23b10b7e2a0804b0706002400384e9095a0da49a380730dd6123ca2183e70b1a12ec1f082df230d0f9e2bd872107cd051e1c48d37028e0c2c1dc46759cba06020a3c557126a067c1c480730dd615040a38dc3291e19d4372477b85f20bec4b846e59a6e1504247824b233217b429046758e16292443f85dd072a19d20a3c315126a0e2469b814702961b94257414789d21bac0788315071201cc69b8147293a1ad483d86e58e16092a2f6cb3d165e2bba1c4c32f000a0e244c283510dc90e2600289790712254c8698ddf11d10e260028d3709d215042a3834b06be0bdc17c82fb122a10a44c0877b0d561a2493c85ed071124d6274832f141624d40028953126e1b949e389848dcb001441a88330dc924de505800512a60d141a88985104e151c474933d286924d669b8d15184e08f46a7485d90ba08a461842279a2a353c1138d3a926724cc11d82491a9524ce68082431a2124c61268e78925b4c94a11492ba31e264248ac4e9122924a68438984924b34fc0fb8bac924340ac24093890cc617a48cb491f891e14fc05e935c923b08e4708462b92ea137c33c862a923330bc7c5892e922f0b246c341398aaa139c0b68138922b05049ba462b8db618aa489c26d1be122e600b88b8922314fc89a475d8d0619c2161cce10eba0b0c1568cc69213242448289029213150c31d930d1205241e06880d512b1189e2a08626920b006c00680c5265d240e526922c920313a47af9239263244d247fc00511e91bee2a087a287034de41c080fd020630320f6cdf1179e07b46c743ed87da1bea354c57d0bc21aa449448fd8bc2504a47dca8f0da923961618cfa91bf3cac7b68023064e0aac0a248db80de058a44bc4f1112d07560ea8bc691b32d545a9936a91af078c68c48d5898e058a463c1d11a9e34a495481dd0fbe2ef2439c873118e2e8c0fb8d0e91a732cc0ef8cbc85fb2354469946b05f923564698bc703a62f3a469cbe728d636ba468c409132d233e8269112919b321437c8c88919700144b848c983be2e92463c87303d607a45db48698d5621a2438c41b23a21072369c4f50da51db6a4f87df02b518b678d86f50ed90f56438839b07a918667e18c5c87c70c1c9fe407b89ea155485d83050d560d3c0b280e701ca0bcc0118619028201ea03ec4f50be2471c03e8071004603941f190ee885b035421643df89e605bc23c853f06f2404c1ef841d25f24d5c086416b961a09aa0b4c19702d6) (ReplayFast.packedGroup 6 0x6bc41280670446099413e801f056a059c00686950d963e7c23f8121120a3dba006c06704ca003400d91a306d109f613e801f82963d8400f427d80ce09942c581a9001a006c2bc81af056a1a5c8d183691ec1043608681af035220940338db11cba4d0a086c82500ce09940d481ad0446153c0d7853d06d636c438282c3003e138c977827d02190b0e0d481af05861eb21b5c067035206b4522807d0a7a09f21b4d03701960484482427d801e162c2c0857925de2422132c1ad03524cbc6ca807c84470994497807c82cf162c2bc8fe71ec21a5208dc7810f123d0480594a7030d01a600781ad236101367288e1f045a3ad200ed24d0376010411a4017801e1c4c3f9853d09da16fa007c0170bda01342a8836d09220dac9b1800f277a1b34400863f09be007429380690ab613a43e08ff109aa1a6c08d850102ce1c7c42c411b809a005c9b1800f100217b426f801d0a4e01a42ad87c11e82389c06792f680d3003c13e86d0803b01a47bf883c801f0da411180690236003c00e8f7f018a013400b93630aee0dec03e81c3115e067c612437b84460d040344369844601a400b804d0aa20db418a8802844700742c283690446005c37d806886d3003c00e80691efe03141b4863304690da6007801d00d23dfc0628c4500f901a61b4804d26fe01a440085ed000a19621b4c00510a9046e00b854106d21c2c89a4069802e4d8c0264017802e01342398017009a11c4a4186f280433f2c3804017800a046c42a86b50cee200400b84df009a47f43e08ff1078e4dfc454401790021ad426f8449009a0db40348d91147a112c2ac87c11fe20f1c9b988010236003c010801d002e0dec70485d911210f1e1a490d080d30134326811b09ee18fc35a8005100211242c485770d1e0da403488591dc20f1c1a483ec8d6b200427b88bd09ae19dc44f811b11ba01341b691fd0f823fc435a8a3d111e4b3c2ec46b589ee013431f864d11c21b6c77f46778bda01341b590a91002046c00288550cb322c442c45ed89ee001442844498236149429488c280d3046c27b800f0042007400b885510a219dc034411b800a1ad432c85ed001e008400e801710b201a4417884b1b7e205427b885102ea21d431f8d9102361122368c005105d1ad623e804c8ceb226464446598cb222cc40046598bda003c010801d002e001442c806909ee001484888508bdb3b941a9906a8aeb0cd475e43c3849236ba199c85d066509a627a8160846b08d4134807c846f0f0ca0b8e11046e39e2297c52f1ab20ae46af452f855a0acc6b544f7809a1544801447f88223f52214c48728090e262a3834b27d506062a3834b06bd0446a348d1480fb001403e8349125101f6088897f00fa1224088897f03021b4403383351d950606088897f00fa06046758980830304444bf818112a6229403e418180fa066c9448a3712f611348e6897882230e242148981030211fc08889850f5e14a432c4111871210a44c086f102222f144bd4111830211fc41a883308a625dc27885f1216244fc08882f70bda0cd480041819066060489e90230ae9060641a8833030217b403e84f712f615d4229863110c225da27bcefd0f82261403e84f7185a254a27bc44b00fa21d4a16863f019e3c449f0897708b225e2214c389085211fc84389850dd60bec68f8b1509be01f436085ef06be173c339832f121a25e42ba8459151a25da231c527249510a637b8343206a261435a910d12a50e26494842912a6491c4bd84630712135c26f84dd0bda26044bb86ab26290e262a388330712127c23f87c120ba0d8c1b082fb065e472c4c089cf0bd9118e21489530a8e20d425a869d093e26043e0905d06c60d848e583350bda19d423f4429a1a601f21c4c529237d01f61c489810852254c03e9117130901f639d897f00fa25dc47494230f9a1e2c14c834906c6419421489530712260427b88351066472c03d85ec885301f44bb88e90e7625fca1187c108c613da03ec389130213dc47484f108521f0403e895308c740149bf898480fb0e244c084f109ee0e4c2318551106a20cc26a849500f9118e1c486ab130110a61c489810e7625fc27b88e9288e3bf44bc84630bd90e2639d8429033e0e242f688330f6211fc9b3852f13091ec639d8429033e1ec41aa89848f6323a439d897f053210a40cf83890bda3bf43e6878b069241943a1d1cb06c510a6494873b12fe23a450589530696151c9c084291e4224b44bb473b89ee1cec2b089848e771b4439d895300ce0d241a792628a5f136c29788648e771b44474873b130a0cd4413473b8ac213da398c6db0fdd1ad6419873089ef24a44bd88e901aa190c35a897f08ae4ea488189530f8213dca2889808d6b23a432180d50da21b6c35a8455146e06644a9834b0e4f500c372cf010e4d1ad636886db0d6a28dc0cc895321aa12fc40d46b591d2190c06a839116b2435434e8953130213de47488330d6a25fc2168985121e4d9a216c457069210b427c84f707d612f487d46b58da2066451b83a108aa0e4482a898506921b6c1f54389800a25fc37289790a4e137c419838908fe4d9c432898487130d3c0b68555091e15041c486b48dcb00144bf838311d20bec419883521760594067924112f60a6422b86b306c60d941a4832f0e62261235ac6eb23351ace3c087890f4a402c948465988fe)) (q (ReplayFast.packedGroup 6 0x147401180490aed14760d4894f0902182c32e85df0b5218341ee85890a3a146c10580db01be002c0e1871b031a21aa305c481129e28e44a784810c1624840dc80e30352193c33186ad2576063438d486b8fe6093c435460d890224f43e4841a8c17036c06f860d0c1625324a7c0df129e036c31a86210ea612043188963129a10144a9496381b618d4310875312ab18c420c8953868631124a6c555238206a4011874d1299253e31a85af0902070c28d850b00822536024841c929735b49828d4e809f16541d3804e9293318c60c82bf1911251e66f8e45057e39f24a2d3ab0c79161603f8126830b00341ed818488d33f3c92741858a8618c481e8469017a1bac24a8184801f14fc93a847507b6485493b85510bda1614007939e8fef0d1c068811b200d0db634e84df20d1089611287f6837b08940de42a5844a0a9203ec36d00f90076112801c92874abc03e46278c4e01f21f0c3e100f9248611289209233089448c4941a83a01f23f9c7f300f918b6316807c8fdf1fbc03e493da17e01f20b5c16b00f92346468807c9277089489047b98f7201f249cc2251f211f9e11287e6900b08944024937844a2b1a21fc225087d073611281cc926b089469b4933844a497237ac6f500f90a261128288828b051403e471b8e3601f219bc33700f90f5e1eb807c8f5b1eb403e492da3f601f2494c2251ead201e403807c923f4c5c03e4917a57201f2487d22300f91cde39b807c921b08948714909844a4642482c2251b4d240e112944a91d3089462c4063844a018a470c2251c09237e1128da091bb08947c648cf844a36a2461c225236522f6112937c8dbf089436f48bb844a4f92459ca7500f922be112928a91530894785489f844a22ea382c70500f9226611289d091230894781488f844a3dba43fc225286121de6da807c8943089425047db844a1f6a432c2251eed1576112855c8f471e8c03e4863844a497a42fc225232d15362a6807c90bb08948cc4859844a479a42bc22523ad2156112931a90a7089499946598cb201f2428c2251591213e1128b34909708948794847844a3d1a420c22524b520fe112924c907b08948f44839a3da01f241ac225221120ce1128f92906308947a54611844a1842314c62900f9161e112858684bb097403e425f84be01f20dbc1b700f9070e11281c284c3098403e425b84b601f21a0c34100f90946128807c84ab095403e425984b201f2060c0c100f9095e12b807c84a7094c03e424f849e01f210fc21f00f902e605c807c837f08940df41bb844a06ea311c62300f918d631a807c8c7b089431e40cb844a032a135c26b00f9099e133807c837306e403e462f8c5e01f2131c26300f90d0e1128342816b02d403e40bb817601f210ec21d00f918ee31d807c905f52cc03e4801900201f205fc0bf00f91fde8838e0d21d614fc77d41bd838606f401d936e8ebf1b6c19a943289331f3482b878b0e8509363fb824d0482090c63c8c830932305a126c75f049a316a416c00511cd20a6047818e8fef336c3fb824519de3b1424c8ece903724cc6b48d07047e350240ac60f0b11003e007891e8273003c09c4627801e189a400c00f12050f8600783e08fe7003c46f462d801e18b21eac00f07a901ee007807a8fdf003c65f47e5801e49023d8c00f119d0f8e00783e28f5f003c431467b801e19ea04ac00f012911a60078468814f003c053468b801e1a2a0c2c00f030905ce0078172828b003c0a2415f801e057a27fc00f09fd0cf6007833c85af003c16b46a7801e1a9a3d6c00f27e11d36007874c8eaf003c66c473b801e4062399c00f203d1ab600786ac8e3f003c7b940eb801e03aa382c00f1e351c0e0078a488df7003c90e46f3801e452a376c00f1ee11b4600790848d9b003c9fb46b5801e1c0a34bc00f205d1a3e0078e9e8cef003c60d4659801e4b92319c00f1ed9178e00785e28c4b003c526461f801e41322f6c00f1e5516fe00787e48b1b003c796458b801e18922c4c00f0b19008e00780228b0b003c240853f091e4ec22c0c07f042915e61148bc08aef003c43b4559800a255a2a2c5ab2369138e0cf84e31ac113de6d7861f1ca1138e0cf88c08923367c1398dd888ff019c197895112ea25cc7f5896e88932dcc59e82af16d50fb66d78e51059239f21bdcd61122e345211ecb3d15de08f45b241ed969e2d8c1158aec83c349ac6b841d583da20fc0f081d486db003c8458f1a84cb092c3ab870b04ca211c1658c0e86d70dac1b682b10e6633421b6ce0318790dae609822d04720ac462543699c9a0dac158836886d7390c630822b1c290da66098cd486a3129c2a2427d80ce4022132c8291c1e36b20c1c63300f900360068005030609f4132909310590996458800502fa099213ec00504f909960d681af10ae1bb44164183856a39740c18005001a213c4168005035a06bc13286ed10ad099617d81ad035e1bac0b68e2b065a0cbc1a291248307001400681a9035e09940c1884f05f60d44843885707120b0c19786731f550d4617d8005035206bc1a888570712340c161c4df06963892132c00d1cba0014427884105f6420c34e835110ad060e0d481af0d1241f40c18264856b0014429427d9cba213a132c1a9035e059e68a8d57057a361a086c005109d007e00288568037217c41c400d821a162c0d681a90af2) (ReplayFast.packedGroup 6 0x1f20a9c04b03023e0a057c1d1015e07a415e8e8116d22d9c0a941e983a22dfc7398e4f170207a47c1815117f9004e035801100260ddc15e8eee86ef01ac0088e96815f0abc1648e94802701ac00880150c6a095c13086d7002602bc1578e411c260ddc32982731d2502be7258ea918ca386c0578ead0ca627321bbce8f18be3a2c0578e40850b060c00687ad06ed06fe0c1800d00a6085c0c285c926d619a43824185894613d434941818d96128c349401380d6004400a83010025012e288851305c20cb2009ce070306060400981cf0afa45ec2e5804b281d060626484d11f05012e5c2879a8027014c02b86350dae095c30b82e10026194c96f92fb1dd9004e31a825704c2060464e83cf1cde315c734892717c900460c1825d0b8600445b284f70c2a1b2410194391f661a4c1cb81ce802300342e187050cae005431a8183009607445a681cf000e004400986710dae36ac00686ed2871012e00685c30e0a124c00a825d0096330c2e8820302a7054c7c1404b8306170c32b80150c6a098400686d701fe1b2410186932872052c5a681cf094e012c97180110dd903fe1cc84a91d2101ae00a863504ae0984035844b01fe19440c281bf0c1a1b5c142839987320abc63180af1d190e6675580af18d10a160c18fb31c0e194400a862f04ae098436491710d26129c251828500ce052c9d283e50aaa43340b68c40850b060c7d98651002a095c13080672872052c83682f5069e0f920dfc185002a09740e981e705fa053c6f841858ca2095c7088de7050a39ea07fce7500d6005431a825d04c203fc6f48c37057a0abc6fd8def0dae37dc057814f0a9103fe03580150c5e18d412b81d301fe02bc1368e13057a0612057c10707de06d43b380050e7a02ba07fc261190101ae03586571bf2194432b82571dce0a1471a406b8c2e01ac96f8e6e80d737f412b826d04f238cc3298e36802b1d340c180ff281e19ac00a825700d503fe07f80150fba15543a68e070c5e18d4311800d00ce1a0c38285db0a3a06fc44b85c50732122c33040ff802a1d34317818304ae45c4035c16d069e0cb200ac25d022209743a6806b03060052035c06b0cae1e5a07dc10101f62e5207bc0ff01ed0e7e6058109105501ae3a68e0703060974130800d27ba1e0c03580150f5a0c1489c84f5283e2dbc37b40159c0e019c91786930cd20054274933926d6507c0aa82fd0ded01ae31a8183001a04b4094906d217a01ac03a86f322f648bc349839f0cd213a4794850509a91e0e033819f02211dee00286e88e9b097400d473f8e16006a0c8c3110612064238dcdaf19be0b4c73e41c585b60b746ee81c505351bde00286f68dff34ec1378d4e8def01544a846a984ba059a30acdaf1cfa0af4722460d8c1a380415e8e17050a37aa306ce9b057a3bca1bbc669245d02c601883770f2a1cfc00280b08ba32dac59e82bd171d12a61578eae87fb10341fe43e5833e0f9215dc2bb19bd11fe262815c87cb4b1c6c243c18296059a0c2ce2f252638e200dc01b1b6e061474e429b9db237341698cf4851b330468a418585a6339a07ccd47184203e4649418184c2049a0afc0050ef5046e49a8f3e80ab0014039806700aa25bc180811b13660bec1979093136a0d041489087136e209c47988b51e7201fc4d585cf126a085a02ad087052a0014039811b00ce26cc17d832f136e1a74413805511e63ce44d185cf0ba22a344c6411b80e651d418286ab04ee0014033896f05f213d414a88d880e7421c03994750302046c002832f12e6057c4ba418180e6046c002832f05f206044de834105361e248058efd051a26c2039d087023600141978073137626e40afc34b0a8e4fcc1a040738236001419782fb071226f483184df000a003477e94510ab626c4293814700e62a542c5815f1326114ca1189a9030a23e2102c6ab060a0bcc27a902110d208141afd4191689046e37b8343000a0034197811b06020d7c27a90870d5617cc21190210ce63fac3fb88f90b0244e403f81c9039604d410b920d036e09740dc89b10bda1d740b284a90c5a162401191f310ee26a41f28993133e0f0430a435f82360c0437b8343000a00341979087212626ec3988feb135a19cc274835f091e19c41848cc328162694390862c86bf421c08d90930c1a0cbc00289bb1fd60b241a586f706860c04006808912463734316940b1349046e1a3811a82ff173c8c2899282371bdc0be8005065e443408d82f705f225c484386ab114e11fa08dc52902fa00140c0835f0f021e0c3c487ed02363d047f0900b0a0205fc8fe86ff09ba19cc35489bb26fe364a354d0870d560c14856899285370cbc14d45818be60c1c2c046a7827e008a31cc34113691836002832f030226ea305c005131d0ed62d89273287e0ed22eac5710d51173632180d5051516461a48a6a83cb16442dd81e50ba903de6cc8c0b01ee31522bbc6391179147627a86a6837f1ccc3cd400ba176036c0df86351252255400543338b9a16220dfc00b0a7e06fc2a18343066604549c4823510621094425905a866712040058543037e0d0c32f884b066506fe005853f10ee10949ef81be8017147400581bf9ebe21da005c51d0aee002c3058481037e16a4331460b8b5e06fc31a45778a3a036c06f84810352008c3a6804910ee20fc20f451d81b6037c24081a9129e))) (q (q (ReplayFast.packedGroup 6 0x79c6cc8bfa834706f40d182f710b200ec41e8268837b06f40d188cf10b220f40e2931f0d264c9c0f483830ab907a617b80090ea60da20e2c1bd03460bdc467883d0e1607141128368838b1c34383870b03460bdc42c800910c616cc0d4866d06220c2479f848f115e13149848373011207fc27f81e8837b068c4678863107a16cc0d48617038a0dac0de866d03fe072c2c4834304ae1c3479f848f047222ba12bc5b30c2e068c41e88cf038a0dac33681a9037a218c0e5858903fe0bac17b83430e1a1b542618239898a21bc32d422590b2002418782f706164ca43a988af242106f630b81a3119e20f42d9836b107a16cc18481a305ee4c240de41c5861e068c467883d044a09140e2422585ee21020e2cc63056230620d1c34310ca233c43181c5034607ec383870d044a39e4467886510c607140d181fb0e0e1c341128c5d047238444678863038a21940d181fb0e0e1c341128b6516c621742904225844a0c3c112830b04ae3b5c13a8dfe84af095c2bb824515ae09d45734257848a2b62112c21b048a0d6a10dcc49045a3212104cc271b0609146a741a3919e21940d1420595be480c5b84201898605820f4c663086a196a0f3cd991085071628681c50e1612843348863039a454434941c5838a14340e68863119e0c5472682090cb621642d986950cd2079c2898519000e07ec21f866308ea489ca4093d683cf05b4033819f27ad07164318307119e0c5472641bf8b7a2052032c20700c901f603e88dc836b08947e14185862a15da001c61d04361f840018765110506063888a0f00fb1504482406b9e821f043ad903f248612cc8614039a8ea13d418281a10d5609dc0c08163217a01ac01c90db00fa4daa0c0c011060a1aac211947509ea0684033819f0302061456086f68343527c3ef8160830b09dc2118011030205841338e0d26d5060608e826682a70044006865904cd01ae18486ab060a09dca3a84f502c642f43b68c6f00d6014ca3a81ce80fb2c2458982af161d009610e8022802b23046b04013850e327c1378ca48023004c00680150306004401292310cda1c142a284e7050a381c12e806a8027060c00880250cda003400a92310e0a1514009825d0aaa01f4182886880fb0c0ca06406b860a0bcc04482ef0ded012e18386d2804b003400a802500220aa418080890e0900a62a4815503dd009631a8011001a18bc00a86ad004a00142aa801304ba019c50590bb019e00a407181170096152416e8e20809725a44b789750c6e25aa014c6e9040a057c728814b0e350096006862f002a1ab437b802500aa0be43fc829506923922012c183001a18bc00a86ad0dee004c008825d04c2019c16e800500aa226c4ae87f9052a0d244588e6318a236943cf8de2802b0c2400840138022003400982a90e09004e008862f0306095c12e857d0b86176c3488309002637741f64013802209740c1857d0bb618bc34885c30ca2095c0e2814b0a050046843801300fa171c328826104ba004403586530c46193c21380150c6a009466186d71ba630d46e88dcf020e0e8c018859502a5009600982570052012c012402980d6004c008825704ba00342498b4f0e0a171c59c402580260054130825d0c4618d4317801100d600a401282570921009600686510ca6171c39d864f186a47dc6ed8dd3020e164c0128201169900962138dd3178e00941d481531b9e479491a8fd882a70fbc192402985ee004c0088015026a18d40c1825d04c2185c19786730dae060416c80291f061de410187ff00fa194c1e78c351ba62f1c6e786fd1ba20ea41f78a6e80fb01ac008825704ba1242035c01104ba36ba01ac61f0e5d00be1a782f48027004412b825d1b1e367c1368dae8023004c00a814b00221aa2014c2011f05004e12e8cc3002301ac00980150c6a1b5c00885970342060c12b8261005201f43b087690efe00bc9178665006a38447368e7b0c020d9c8d640358306165c13086350dae01f43b4877f005e1a4c24b865301fe00d473640ff9cda0e8c738402f8b9e188c35b85d30b6e16e407f81bf16be1544327402980d6004c00a86350dae00442cb818304ae09840da80290b6e45ec2e386b70ba61f643b1802f188609cc63d40ff850a381c12e8553030900a60da806b0026005431a86d71c0e00442e7862304ae097413081e903ce054c76f865301fe38c463e8edb0402022c0838bf9000a00a20f4c2731c6106d603580130022165c0d0818304ae0d9c0da87690efe07a42dc8f6b167e1adc1d3917b245e199439a860117b2385c5a682af0402387a0f4c013036a1d9c3c9806b002a18d436b8e070022173c311818304ba09841bb86b722f61a4c0f3849702a600d41ba81e907460af21bbc013036a1da43bf806b002a18d436b8e070022165c2e7862304ba09842e9856d0b6e0e9c1d181e702a607a415ec65301fe08045fd41e99d36300415782011d6d079e2a985510c9e2e2a0dfc2851c0e173c12e8185a2a2054e0c181cf030a12ec0df406b80d60a1417840af800a434c374406b802a097400885cf00d6053c109406b802601aa03ec1b5005e314a035c0150296282c37b4013802a381c008825703d607646f381d10306054c0e8807d17b5004600a818304ae09740358011002607440578e0702a601f425c8beb03ce2f9203ec183001a2d342be917b09ea) (ReplayFast.packedGroup 6 0x7042b880710046027c05881551ec609da058c01101611236100803b091a0214995448d818e080401d81a9092a08d403880248403080426184cb07a216a41e68e5b018e1232248c5190a2e0d3c19442018986132c1e683d10cae130c26583d10402031c11a84930b5217741f042018986132c1e885a9079a396c06381a9092200441278200892316a4246c1c31122371c791447d840a2c0c1658b86883b185c122820516020b2c5b042018caa17745a040b195a22c7458b83f30161031e70680410996130c06383d11e860802063c0850996130c95d83cb023e10747e1825b018e2d3c0d48461268211f412d9341091a12441688af0892309c457c448d84e22bf2058cad1162e2c7c57f808b0161107623c841c88fb2c045b082d116ad107628a84cb0a0e130c20d841d079a0f2c428825e8057040c015443f887e2062052c0a5133202a44794465800a26ea223cb3b167a148221fcadb04762b4a21ec7d1026236c2124c249047615e45e142a58b5648bc8b88f79054910ee033853d258910d642e831a884718242d7863c87ef03d406143f188223f0a1f7c929001233a21f5ce5f126231721f2c65704d50e7e9b685f108da13c47f2803d139e1ea49dd4399869a0e6216cc57b05b107c60f88b3a873340143e0924b09f613e424643978ce60cda1c1c0910ea50b662c182d8813b0274303822286ef159c7e141878306290a035c3d9089e0d1c06c806b030e4f2425f940686e747f452984b721c1029e322848f09ca4c5439086af014e1b345a4436b86f2404c6c484ab0d0a0f742c440ef8ed603ba1b4c45326be49fa1adc00d0d690d5e24087b8809f515c130402b8056013a19ecf6511450cee03288ba864b21940084315822a3ef20e2c1ab038906fe0d681be85ff188c37a42ef8496099a157c55d002106be0d7866d0b1103ae00680ea828b48cc0a2426386920faa130cc4504c503be13083352252066407782610db641142918509090607fc07a871d000a3f7c15791690eaa095c3748fba855f00144d089a512b21fec19d86b925a903be1309129090607fc2b381990db61c740028257084e03d448380ef195e114415e895684c344a42418a4703fe00142b3899d055e269c22882ef04c20d2476a4261831a098465742ef800a269c07a88bf11350abe52381ff05de226c3aa8533055e2852177d0450a123c3c019850d0a1644a4033818d065107fe0ff8305000a042c40981ff09da019c84582ef11ee14f413e86810d0e0b62177c10b03fe001403383351d4a0be452588e6857b0364321872683ff042c15e800510fa23d427789d311123eb40cc88f70a720d140ff88f0857b042c2b3800511da0bbc1a580670a9e1d6447b853d08fa42947e1833116f20af475f42ef800a0fda13ec4ed00ce09f43898a110dce1c0a16cc7030c4a1c5a15ed237188909ae617826a855f001445582ff12e50a9e7d6834503fd066e0cd8798850b09d43ce4269800a2622130c0d5113909265e88bc2847300144c84225869a190c3728724838f0cd44b941bd837a2cac59b8243166106f60de823b04922d720decb77047e2d5a0b5cbf518061be45ff40fb8a12432207cc0f901f630140838c8c81f70404a3740f7898e15aa074c0f717f606f407d403388e209741428033038e11c42608097047211cc074805921fa1d4c83792f3267608942b0825700ce06b4284944f02d616a43a381bf04d2098418c833d0ce222841784285806610ec0e3402180424342134c00508e20fc447642618532219a055c005137623d450a895e8067071c04b8471098208e423980e900b243f43a9906f2676094c0558261006502ae00284710ca24bc41098549206e02ac374896912ce29944b64239844a071c04b84710a760f6c4038929216904ce1558132844b11c4112853b04b9089623881c70982025c6e281151e8a40cc9918fc7203a019c277815d02f21a4c68941c7838e08e40028225052221742608471088a20cc2b08257108e026c198844309963c3c033854f103a394c47b831d0636049c21e853921ce4e5472a42258432130411c81c708e221742228f0f0886131c26982250ac2095c31f86db06720a448d242258ac2095c31f800508e2019c3fc89bd05220ce411289bb257a40dc84089b106ae3952112c0050ac20d843c0876f27f6229447c41c784721304002856104ae08940e382751379071e2b084c104ae09a41c98239000a11c410c81c7050a40dc0f4863f1c5a202440685d70ee20a9c4b0855912b61c0443d42a7a06e00149fd94af11ee23b4475870111e10a160e382390ac2130412b822504d20e4c00284711156257c4cd898f050a23d415389ad066a0d7207dc0fb17390a1614c8284838f09a41c9839b0996131c2388067035a14ec1ed8465127a201c43887e30182071c3198677064245547d5422588e207a431f826907264c8c2698239098215841124287800a4e2a112d037257a02ac002819d22a21ba4143822511da23c453288ea844b02ac0028225133a26449ca845b1ccd0a1e3fc899f11f2264c142c0d108b6328a13ac0050ff2424c4dd426988e2110c130c50904bb13bc2b14257868e0d243fc423988e2442c0f484c711be4292112c6db0e4620443c5833520c907fe82788e30fd503de07b839e83d3111c22284c72355079e04b8856838b023402b8022837b)) (q (ReplayFast.packedGroup 6 0x30c01580390d2608740fd827d049e019c45c84e280db0c3c18580af001a030c01580390d2608740fd827d049e019c0a4814b033e388403686f684fb42ec505805702960bb2057c0c3061e093c94382bb060202bc061802b06160c3c01c8693091e093c99c928709d20c047c182f51f661bdc2a48155022109de2f286c9236a50920c2cb8f088e0b4c58340c38056219401581a30f8e00ac061803924220f12061c48f06861a34342870d0186487c26281848187024406580c3278606fc8ae41d5a2be444a015c277049e00ac2c381d5068500ae13b824f07de09f4187802b128d09f613b8317061e0a2413e8a0f23c22522144c33304ed09f613b830f1f8e252213bc30f00370f0400d424d8c1e1ec200bc067060609348d78016849b0c0c20e401d80ce0074126827704c2003413e86870a7a1f6c16c83e284ef0934033801d0a7a153c21d827702de201213bc01d07de10ea126c01d1f3e159c276888f1475007600e80671c16159c0858fc28463159c481401d80ce0a243e4833b04ee224444c883f1266218c085865b003a093442588f1066208c213bc4ed05120c1c13b40c7818e08d213bc5f311f616cc8934265800a36320d0c04507d5026675c82d119d900e60d088c501320d0c01c41a189ea51d44628305034202641f680670d121c2c187830905de3a140bc8b42838b099c3c68662813307140b4855507da231427a800d0d561e5c182893f0b4a123c2e085ed013209da0e2c16928ea2314385868907da071427a86ab0f2e0c1413b834121760d7c18784a102c224e413241c5860a0712013cd831b0235d44638bbd004e34a21f6c30507d91126008826687db13d484588c528ea0fb41a188b71ec642ec01c43ed918a51d427a83ed02c2422c3449419039e22da1f6c4f5211651d45a688b687830f0466143af840e24da1bac6850d1a16221b5c00512e50d9e0fd84e911b50cce1a1824e800716742ff800285d7019c02a87a682ef132c2498332813342ec1a786ab060a13d40b68555091e1e6c434809900f6129c0bb42c98aca3d8a014caf5005225c213dc3050d9d0916033800500aa1e9c4af87f921ba22120eac1d50ea5086e89a935883cb44d40bc41d5926a43aa0e2c4f50341054e272836b06f21774a0d405b8682016a0a0c17b025e3bd44c18af680b70794008821b19860c3c02d817904cd016e10d8cc303ca016c175814121a60dec0a481d5041e1bda0a0c06702a6282c002814907da083c374405b99860c2418781e502620044033805b02a642ec1798141038a099a0a9c19f06f5016e6618309061e079409883af091e13a417984d500b6054a10dc06703ca1694a1f91710d263ecc7ad84a70946112483384e30022003404d81fb05e201b49b541fb82821a9a0f2cdbb0b4a00449438f5b0e1a15320d3c1a71ebd01ce002807281373bec04d41bb8aaa06ea04dc09b04cd06ee033819f16422c241648b12834f17dc2124065800a26b2013c5bb074e009c0f240458faa00ac10d8c85034e090c6438c7310960c2c606827b18e900ae122824104563b4471e81a31de200ac022830f057d00ae12282411da21f2476e81a31de208ac71e81c3037616a41878eeb1d320acc75a806503f62ffc0158dfe834f1f5410d8c850bf6090c63981a30f92322463e859906ce12e40e884b7038616a41878c8118c616e40d382b30cce31a43dd856f040e19f43c78375173112de02284b68973226425bc30f129112ce0ff88f8895700144cd44a98a42111c1698b048943025c04682ee8137026c79e407380e623e224ecb8916ca08fc59e4201824a0fe402a8200892334546ba9043177a4afc6c0448d800a25ba0c2c6eb06160c3c0c2447d8e6e18ec3eb40178a7a13b403388fd002e1a044004461835206b4111434d9e1a1cac301861e857b0d3415e444f808224ea21fc1470d29107635584ed0da9016647b805911f1091e1238aec857f3a6415f8cf8840b385c66b82bf1c7d0806039890a82e7154c378817082df10fc40c8241048e2caa04fd03f08650166002855700b2067c43e834b01ae23d419a873120a21e8447886730ffa1ba202cc059000a22c447a40598e62003447886ab0aaa1e6c00290bb069e1d7402c830500f621a404488ef02e61ca4476407384020034002807310fa027c47b88b111ea05bc47790bb0d560c14067813704ee1cc447881390c6e23b20b7c20100e621f4002809f11ee22c447a800d00f61cc4478409f840201cc43e8005001a0cbc1a0816f11de0d24148859106c223d43c4807b013d05be100807310fa42ec0678341001a0cbc0b7834927e505be00287890d66402c22784531dfa23b443c816f11e10806033800511e5031e307865a81631aac18284f50a4a135c77e87c30bae493c85b849c813f4684478405d813e123c898805d0f92096c28a85071281017606382010a0e02c4247809f226206a428a8495077e108423087ef00ba3d7a063c0c70a0e02c4247809f2262145477c89408403132c26180c7013e123c898840907a602147af809e818f027c1de848f226206a428a84930a0e130c3e48f5f018e178c24886291faa250c0cf8b22818f094412991b881631f2404fc0c71cb6080401d809f10b22154032820508fa107456782cb15d5027e0d480c7040200ec95d848d049e2d3c8b18e5b0a32145424a84cd010a) (q (ReplayFast.packedGroup 6 0x4784202870b00621cfc18881851ef212a45c64031801600a420b83430e16478400180bd0a861bac70681e5043617447bc402980160d0c3758a0f119e0802005c3430056002c318824a804f24440a1400b80060d0c3e490110dd600c4015804503da22040d1827110a6004418883fd024e002c95840118056030a001c04d00220d0c375802700ce067c0b68029000a01cc01c80030056003414f805b01160bdc0af834f217604dc044832d019e516c4cd85430b16092c08d87108117016c014807300220a7c0268343065e001401c800300564bb456e878900ca402c49a94472846092c4cd898f0e16404a02dc02900e6004414f804d06860cbc00282fb25da2b743c4900b288e508c02d89b1132620d454a405b809a00441978590809b00441a186eb004e019c0cf816d005200140398039253e000c0158821136e0bec976869d0f0a1efc1d589ab126a13a4a21824b0e1612bc818814b08020294634401186820cbc0338029000a01cc01c8011136626d49d989b680230cbc01480730072004417d805a802300a4002801100e6000c018802b05de01341808f5f011600ac15081a4811700e419789710c5625ca02dc4651d7a22aa026cc6917da040c7284029804e019c7ac819e804f000c0188c27177a009c0818d4e804f421c0394003804e0fa40148003007200c45918b25009a457c0ad92cd02220bdc0c8830909aa07542748244809b34540188bbd005634ec02680112086026c6c1404d964a00ac0c08000804f01340148003007200c47e183410d26125c013811100b61b5c8b885a50921016e01c869309d200a40018067164a04441a88170804f013401c8fc306821a4c27482af0052000c0188f5b02c60b742d285b1004d013601480030056013418486ff1ae10136014800302cd00a612d88cf23c20d0c7e186eb141d000e01483e9009a004401c80310056022c0a5805b1c42085c0af8e1f1b82000c75a408b809a00a405c808b00ce067c94f8039012a123c29f88930e9e100c1a0816d25f21482014c08b009a00e4014809586821a4a014c067033e3d640188067033e0254274816115c2022c026803900560cbc0398005015e02340c4818d06fe142c386932722f60cb40d785a526de0b742a4836b005218ac24640af865e001401884e902c20bdc01c806701d60d14057899b154226ca075c4e9002200ac00685bf032a14341eb40af800a019c1a280af133226dc96d8638815f0d1419780050062058417b936f05c20bf45508968812b1684570808b009a019c0cf803900620034197803f029a052c18a817b00b638842df84a7042e20b424688cb068a05cc0af8aa1224a3332045c04d0072022c04a814b0e360c043bd409b8bfe1d1204ac03100b6388410b815f06d651f4465408b868201361a18fc30dd63d2494f8067033e05b401c80af040100c60dd8149009a022c1bd81b5009a022c01c805b01d600c40dd81491c1a004401b802b00ce02542718b25062205e418984a70136071204ac0310376052404a808d105102560dd8149001a05440458095061a00c40dd8149001a00e40758e0d031e01440fd86930e0e0502075c031037605240da804d006e022c05a80eb002b04c400a41bb809a022c94381bb011639440158e1f061209bc75341bb809a022c943802b0376367c6d783091b3906ee1638cdf0056335c026808b250e0c241378cf4836b0134100804d006206d408e81e0836b0134018808b036a0d0c0c0870b037506d6026808b064a36ea0c0c3430e1206d2026c031011600ac12d91e1009a00c412d91e1119e08ac165824f040a00c48f0825b119e022c66f81811081093e018825b23c2233c11582cb056633e474c818186860c4c0c042058062096c8f088cf04560b2c159885f0ae615c4015800d045a335c70b834306261b448b54031811600c40158c4904aa00ec62e826d187207f498c8c89049e081212ac031011631a461a82c71832093e0a48c26845700ac71f8ef1045a39f2100c02b28520804a1d41e18056089a045c08b02aa4e0c0a7802b1a76044416e82db03c1022e0188155184d01b601583b9089100c601880a100560ee401880a100561122018c25504ce17fc018808b007601b40e0858f1ebe02841388155049e08aa133c0a1007609c4018814900da4c640088ef119f20b2c0aa822a80630954050803b04e200440368f5f0382163c0028d831aea17fc01883f30c910956015803b00da4c6471f80a11a7605240aa8cd7059608aa036c0a1007609c400892bb0056081c1158255169e2d4469d814919ae0b2c1588e3f1c2e19b4188806d04ce198a036c1490072055c042827d1e7e01b498f427d8072055c79f853f0959099e94183bf080e0fec212852100721c1c915425583fa099c6f38283194a0a0473282551a9d09c642a804484cf09b40fe802b04e2377464d8d2904ab019c0c68117033d093e01d9319000a0524127803107e63d3430e424f9dc20b2c67b422b8056394470f822b0022099c01d824f038215c41368b4d1be1093e0fe8912840b44ac60c4201805650a46eb9180808b00ac0228e79123a3172061c205129208ac4a340af8e16381c152406d8a823ca2015c0c30682030c015830b00721a4c10e830f049e09540069087015e07ec13e806d05120c040a786f70402015c17e428980da0c3c18580af001a) (ReplayFast.packedGroup 6 0x4440b481c70a82001447a824d05f60e5c161429b821a1504198833705fe0dd20e3c169022205f4002829b07320cc44178b0b133505a6088817d0e3a0a6c19a88ab02cb05fc17d827482230014088816502d21f040e387fd069608ce3399050838f401447b416989ba0014a1191fd11ed0596088834b000a1ff433990511255044600281110f8240140b241118d1205a47c2811082d30014a11816590260882088c005106e0882054c0a9091a00148438975069205a41ce816511ce4014585839901a21f044b4897106e63bf4a11811112e5059600281c702ca25b20e3c00502d20e74054908712ea123477e87c1032b41743d091cb04e905960028169073a02a48438975091a0f9c0ca89690a4e01ac4b5847502ca1f047da924b12ce2a6c4b84165a85a465482e80cf0c7e09d422282f702ca142448a86b0832b00140b4839d210e25d41f381950f8250b406c800f12d50656054848d000a0f9c23d896709ba421c4ba926f23fa114c4b9896b044222cc4b883310b2105a6002908712ea0d24054848d02d225c468f90d30dd2057c1b14169800a421c4ba80a9091a05a4473842d12d60c1435584f50aaa0d241f3834f00f6406c4b68b6d239608ca088c967279625b2054c0050152159c4b440a9822214f405492ef11cd02a607a86e90152429408840a981ea0fa405486188223421c4ba832f069625cc2b3811101de25a44b3837d08b625ac23881c703290cbe7df895084e3353436e8cb68493195c125422f845e09c41d4824900050b4e0d7825a846f0b4c11b41c7800a071a166c2cd05b50b4e169818e859f0cd411c42c5812a040c0d0424b8496026c1d281948133026416288e4859b0b3c1668cfa85b7376c04582d1199d0a6e0cf817684eb0d2c13a4287866238a213ac54706c50936198838882ff0a44002829b02fe26dc17d832e82ff0a6c126817f0f3a05f413a417f89be001416d8183199a149c3d1855b0a821f144d887bf05f64c4c0bf91f4849b0a6c1268286853705f4002819f05220ca414d80d706660cec909830112e50cee0028183005219cc161829911f10cce00285ea865f0a44143824d0d3a0d2c002910d136a0b6c0c187a313324f7c2a0898d1fde26aa143c2fb06960cbc81a82c30ce624b4143432f852a1232126c34b05f60b0c36086730b9e01fc91d83011d4e085410b81c903960b9c0db81b90ce217b431983e1037505469a78353049a05420b9c0eb00c70cbc0b98063011505ce0b99330865f02540b98e78865b06b41dc432b8c260002001c0030f65031e00180c68653000c896432780061182192c00308790926001824882df000c0b741bd800606f2058c00301610c8e001847c862f000c1f2431580060e7a0b5c00302d50276001809c8167000c05941e78006079a189c00312110c460018436861f000c900430d800620e2185c0030a5d0c26001862685fb000c48c42f580061fca176c00311a10bae00187ae85bf000c42d42db80060d5a16cc0030fe9051600181448597000c54f42c78006311215fc003123d0aee0018916809f000c02742b38006412211ac003046908be001822e8563000c65c42af80063fb2152c00327a50a6e0018a1c8513000c919428380064ab2140c003266d09f600192aa84e3000c5f4426f800648a2135c003235d0986001826084cf000c838425b8006163212ac0031be5093e00187148497000c76342458006358a11fc0030e31088e0018222846f000c679423380062dd2116c00316f108ae00183288437000c193420580063962100c0031d4107b60018de083cb000c68e41e1800637b20eac0031a8107360018bae838b000c6ac41c380062f720ddc003065506d60018322834b000c64841a38006391a0d0c00318e506560018eca8323000c752418f80063b4a0c2c0031d1106060018caa82f7000c75f4063847e018a0bbc0031ad905ce12183c282e3000c72f8c4d18e5058e0018d6482a3000ca4d41418ae215f421f411b80061b243894111800a07fc4ba40eb80063542061c0031aa218d205ec0bd01860e945ec822917cd033605e80c3074639d41148e3a818739b41148e30817b39c41148e34815f421c00284b2814b000c0d080ad046d026e0018bf4812b000c72f408b8006372a03ec00304d5016602c88f280e700144c6406d87422cb2033c84f04a1018e0018ed080b7159c21140558006382a026c1fd099a05da022c003125e20cc61740398006359a018c0030082070c2b98383129500ae00182368053000c389401390661972008c0031035002e0d080038006434c01c800b06820014008805505d6226c45890870ff1002e009800b0052214c036401180aa257a005c01106120c44009800b06861bac001802b001a00a40f688810772494c38782710b5e00241a68607185a095a014c013008900460098343008a1c2c0084013802600a401888cf009a016c4a3822b045a0afa02dc03100160104486802b061242ec843825724a5013601483430062233c3e484b100160104486802b1c7e335c16580392176421c122403180260802014c0130016018c1a186eb00560034706803f00fa241431985050a1e2d445c481cd0466111a009c00b06864784385801305be0332009c3430e164784001802b0e7e0c2414d8029022a004a014c34323c21c2c146400b86861bac2a1800b0052))))) (q (q (q (ReplayFast.packedGroup 6 0x192c30185af01ca0296052858881ab06ac0d4803e80b711c4330864b0c06159c01b92f1206e4dc407b805b0ac6131c14487050b12237c2d780d480b714f4286850b01ee11c4330864b050609bc382805b01d503de07382a904cd039e238825c814b0aa40dd403f8a92084c0544037814a11c401b803f0352097c309837704621bec08e80f7169500de01b84710ace18bc1bb811d0ad6032c2638b4a814b0294311862f01ce11c42778e870ac605540a485091b764a1c93b81ae81cf0294317856708e240dc8e1854f0352094c330864b0e0a124c2778e870ac605240738f5d0d5e1df2073c50d0a1200ec0d48df508860e6c0998022814b11c42b380fb014a00ec330860301ce18f2052c0fb0ace0434301826102de0292086c4710cc103ee2d780ea803318243a9887f0012006435840e78626060a072c56704a6029631e854f030614f4402403f88e200fc089811d0ad603ec2b4403f88e240dc2b391c306ee060c743815519ca052401f9287083a48c2045c2a51dd101660028058803704fc29f81fb0fde3d42009c0130016006c111840b1066197a00dc40b014a197a009c013082e18843e485130a32147c28688bd0771004e3e480e70036004c072401b81ce18842d6808b00261f2400d832d0e66454200dc0e7002610243e4863107720c8497c801a81cf1f2400987c681cb08f420080e4811720c404580a881cb1f1c2098775088e091c116408b866206cc0454013882a105c07280e7021e004c418813a8027105c205810d0b6a169c009822282771844111410d882e039420586630bbe1a2c01540e78f92105c02182fc81cb105c07281bd00bb123c02e842481cb105c20184150a421f2424e4031802200c410440c7818e060c17784f5030600a43438681060a422c1f040c789ea060c01480c7293e1f7c43640c7801a060c2f980c707c50366040801681ab08bc055c3cf002d029e6c08d79074635d2007c00f01aa05ec239800f01aa05ec00288f5053211c42b08567137612ac077801708b639c2042c085002d01960a38308801f029c032882101563bf47fe800e815703540bd800506924dfc4dd400f800a003c4af80d502f602ac07188ff0532029c03288210e860d82055c005001e42ec4af40a7800a003c4af8821027623fc09e84650156029c85d40ab869203540bd88110f9a0364a1194470c7e02aa053c0d502f60014007895f01ce0394067813d08ca0d2409d88ff05321e2c3a4836305ee04340538016821b2084086845f270a017c27481fb02c1029e06a817b021a029a09ec005001e3d644af413b800a003c4af80d5185a05ea007d087001d02ae00b93d10955003e09e806502fa208400289bb001e02ac088815e801f003c0a984dd0276005a007c0d502f60434293800e82a703540bd80050ab61f04a16905d019e1e843e78335053626e209ec821000a3bf43e09087032a26ea007c00f095504ee06a817b09d2043454686451bca1b3206cc7250e4612d47fa40d5800a03542139087103e26ec04fc2bd0a02027a06ac00501aa257c213881f0c7e4d3a06ac00512be036409d81ef1042121c23c88ff09560354242413b800a257c7ac800512be03640f783a11042109c426810d08ca0d2439484ab02d2205ca04927f0d461a844dc86d90dc618c40a98f4902da0d3c0328673242204ec18787d308d2193c09e8f3f1baa1ef20b4c80f20163fc4410800508ca1ca4255855504d2115c47a88210aaa0434131806509ae05a2134c10d233a0194131c47b07bd07be41080171eb2114c26e8465069207ba11cc4dd08a607be1b4842b093d0366002895f2906001422581ef01b223d406a8431240a005c23b84aa83df112c002895f0f561dcc24484831eb223d400b89bb05320e441a482630b9a1b6410c816d03370d3c11540d9800a066c4af409f81b20af47d28a8309fa1d6c25e809e82f700144d240d787b645a400b407383de02a201fc217029236ea00bc005277201cc00b9075007d01ce01f8073002e3d82039c073000a08e400b871d131642f45058257026a1d7a039c239002e182c06b8a0b10f5005e01f8199007e01cc0ce887910f6285400b82fb0c15005e002883706620b3c17c8017015101ce134807303fe0a1c1a4817a850f0d3c413887a84d3155c01f424d8a4a093201fc00504d2264401f860b00e6421c4c9834924ce4142134c03f000a01cc41b860b055e08844c394611316135c0028837210e264c394834904d2093443c8287054f11d40c182eb0cbd09361a484d71dfa0a6424c41c786920a64a63403f8d6e00fc0be9087049900fe01f887b000a0d540e38990807f1adc0028073007e264c475827586920a6452c424d807e182c0028073054e21ec1cc88ea807f00144c9860b049a30b4002807310f60d2c81a899102ea151c23a896501520c0413a803f019e0454974903d0f82118c4c3403fa42a01fc375887b000a20dc2a880730b0a110c22291370c7e00fc43a86332886262a13ac00507b6261c293924b05f61f0482e8274849b01cc305800504d209340be81c7054e26441578729130d0a9e0028992849b00144c982690d3a21ec06c8224838f071c002898d210e22c44c941c7800a071c43d898b271a06642778005054e264a0e3c539111221ea0b4c7c1090e00144d9810d23fa3bf42ad88ab00ca149c0a9899a8223) (ReplayFast.packedGroup 6 0x70e2fb80168383027c2ac40fd81fa020203fc07f00b106f60d790a4813f190c04f41b38df202020cec673005103a60748127824e01620cac065009244c47aa85b51c460654272936f1201066669e81d5057235320cac0490b6a388c36b817e80cb00f40d185b11ed206bc0068064831b2ea498581051839062e28a805d0835062643f905e82ff1bac12740bd817a023a0becbd507460ea45e941759c6638bc1d28bd681670f3c00b817502fa02cc5f1417d87460ea45f04175879e005c7378be5074a39a20b2c04102e5045611d8d0a8227343c11d8d488223343411d8d4681fb031c00740ef8312062c2df40d388be116c2cd4081800a044c077800f01a6226c040834b02ea1a7402c80fd136a00742b3889d0146267207ec0d3113603bc007808102ea0e6402c40ef81a6226c04086ab210e1e7479789b501de26bc26b8efd10ea1f0431f942d019e42f418281350fa603f43218673113a42b408a40ef89ce034c44d90870f3a020479789b50a8e03bca3d80a881df4b5c08840d38102282a058c19d00b1020605880d300b203bc89c813500fe065c44d819d136a0c1404082b50be6160413d8217039619cc596883d0fa621dc4d7899d0eba01ac316889c81df02a40698059033a26d4843879d032e226c2a3947a81a7421c3ce80ef113a034c21689b481a7020400b80ef113a115405886ab060a421c3ce819911360d2c06993870e8240ec8cf80a881df007407a8081002e26d40cf942308be1f343a480ef01524a848cf4115a34e4e52077d4750163421c3ce800f01620164077889b033209d44da40ef81620164843879d001e1a74077889d01a60892077c0b102fa00740cf40b1801e421c3ce819d032e26d40b2889a8103421c3ce811511360d2c040800f016201640ce89b50a8e05fc4f240b1a10e04543ce80f501610206843879d022a0204058c0ef033d0206355811511360ad40ce89b5010226bc23d9315133a01ac44e4081833a26d404080b106de10a208ac199136a045400790870f3a065c13a8058822b06644da819700b2421c3ce86ab022a42bc216889c822b06644da819700b2421c3ce848f049a26ba089d0870f39043e0878113022a08120c3cbbb192e353208dc2db059a08da063c0c70306061c0d186c7035e00348a8818d0575031e0c181870236198c0d780c703461a244309393023e005c8ab816e830f06bc063818303461a240c38861002e455c0ca85f312364e4c08f816e832b031c0ca82ba830f06bc0638183034606cc2a1818705764d040548091241238820c3c1b30a8606bc0c1800d0be6061c33182eb231e122a0d9c7a3035f060c0d18173119e002a0d1c0290307060c0b991e107de0b1a0cac327054e421c01486810d0e0abc10f8fc707c21d5c51c865b023e4a3c01f418d855e060c01486810d0e031c10f821d1f8e0f843ab9209007e171c32d417b89e6005a01ac609125218bc01a416fa37a2ef20afc2171cfe02a2039c21100e5054e1d08265089a042a09fc4df09b626aa09dc331011d03f629290d88167399c1d38e6e812707540e681f70071023e09d815f0166010c20b85370b5a0e3427288e90196023c04980fd02de133c1ca83b3027e510c0a9416f8276057c05984171f8614dc1c684e501fa329c446884f01d503f609d815f016614dc20b848701f905a61e88016821700144d140b38166057c09d810b002e121c0b781728167057c09d805902d202cc04688c301d505a60af83f10275057e0af8059052602520afc1690276057c009824b02e6005c0b7c00323e6213a0b4c48102bf04ec0b98fc7005504ee09d800a82a7157c31e413f8a161814312894482770b1c0a9813f02be121c09d801702e63d54085415f824e212c3304153827e21fc32b8126827f0164162829f038504ee2048657027504f623c801681fb016404a809b02e603f42278180827711e41888016826707345d582b9177503e609480f900b1049609283f900b1045e1958226822b0b6412a411383ea078c0f6410f8402068c0ef81e0821b058c12283a30071042e124831080070f3c001801681f7121c00b40f78726005a057c0130c690166057908700b203dc84380051026088447882af11da23e4479872911de0c5400b82810a6a1764339892d052239b207bc00f210e0bec00288f90d3a23cc26f86eb06922c5484185ef11e2039e33980e58a82093a062c4eb002d0296028803d05e9016e0028958806f00ec8b68571038100ce00289a8803b00cc01b801d044500de01b801d006608d201bc56100b603d49448037022a4c8c007817503fe1fe201bc5671f8e11c40738509088a191c01b405b81ce159c7e380410a1211c4062808d088a191c23880e70a1200de93b850d0a1606a400e86630b52029200ec01d01ee11c401b865100b607a40c6846b206e168c2a7810b09de097487c92f30a0e03940a1936f27d100762388037206e437c7cf850b0a1a0a0c35584ed0bb617cc2a7801d04ee19c438240f781ce143428580330455039601b865108e214f402d903701ca052406ac20b041a03546dd40e588e200dc32881e90ace48fc02d81170a1211041cd846b010e00ec019826081ab17cc106820b1e764a1a02dc56b0ad2131c63f4037806e11c4330805b01ce142406a803f250a2ba4170821681ab039c286850b0a0e00dc06a84710cc2)) (q (ReplayFast.packedGroup 6 0x9405482130bbe00444878d4f02ee35e40d8822300fa02946ba83a5177a083416040a581222c945918d79008608ec39c853f017e100c0848101177a326418d80a4807300e404380118022353a043c6350cc500e66bc80251a9e198c05480110c5e01dc01c80590062029c04140399af2353c03b8663002218bc01280a904b202ec05a8d3b010e09b40418d29007202ac446805701ee024e50580f2810f1ce40534077821204040838bbd01923262029c1c7152900c602c808300ee1ce2008c011005200c4029905f010e020c36f80930452058c08081a4812734cc0808c8a810f4c140474053a3a221fc07c4031802200a410480010122211c109865c802300a404380930062089c0088609048e17a402940318062021c04981af049e16bc82f80410e72044411480ea822334c41d183a51a6a21445d34093835e058c0888243045235dc1278d32810f021c0b18243045209046bb8d3323a23082043c037010e004c049824301d70434428808e812717f46b98851074a2ee2043c087031203e2043c037082e021c08682290126474469840938746474469a408790a22ef41d28d7480a716b4089810d07460452014c0a9004b0744012805301d6017c043802901260774690810921660162049c029004a03ac043805f03a242cc04940eb83a2014c012802901962ec485980ea8197014c95492bb004900a60e88029022e009432b82be805300a40658bbc81d72e4c5d48059020e2ed2065c0531a5207746a74093831a0162043c08703ae0774680408780a6345c68c406781224a52014c02900a64aa2014c74b0076009445082b7005202040bb8d830df2361a029c025010e00942e181d11ec60094092805303a2019ca2a40878b8607445a6405383a200942e18b4d208500e65cd812a806f03ac0084025833200940298cfd007200940cc805319fa00dc17080250332014c67e80870369014e0ef81d31a1d00e60128873006e0744029808705c200e494680971ec60b2c50585cb252e1b1408c844080730744012887300a607ac0c981da804b00dc0e881b30072009430985af0126045c45483af0249024e1298092804b032c01c81b3006e0094128809385c206d2012c093019600e40e8823500a600ec0d4802500a600ec0d48633169a49c42b89334812700e40d9819903a2024c0998235024a025c50581c4826707440209319026607dc6bf82b91aa5032e01c819903a20a7408b87e70412024432e804104be032a01cc037033207b40ec8da303ca00e40fa81df03e634920facd7b03e71be4014808083db076401d81d1265506ce0cc803705ba07646d181b303cb349c0ef8d7e836700dc0cc81b305ba07660ec81f71191076669181dd176d06ce0cc8037029e0b7446982d1007307940ef8038833300dc6a481b3267e34640ec8d010076074499581d91a0207440cc82351b4635340ea8d4b0df20cf404041999efa2d6c60e8da31a9a07546a586f9010244648a28541226235141f9869f04e245ac0cc41b3806e074404382e1036a350c5048267036621cc02981db95d24dcc12b41b383aa3df45ad8d4b041208740e281251b46353488c81b2838b015c9468eb30d8a097432e408785ba00de0ed80871a9234fc0fc80371751021e0ed8d0503a20714043861303da07d40f98c23176e090402982531a6a2ba41398d7c83db07446828087038a184c60f824104a632ec69741db83b610e46ad81df1a35076e6a488d71a7d00de01b8d04810f07440ed81f503be249468d8053010e2ba432e8d5d023209fc64740879a0a07440ed81f5124a00ec0ef8d1b00a62c44589808702f617240e881db03ea077c68d8b4d1249076e6828d5b03e6076c5db8d2300a6073c01d85c70cba35f40f68119192907b62e3865d00a62c6458d808703da17220e2c1c503ea00e20f5cd6f1a1207ac6a1423188b20842032c23100ca005a14dce2d281203f207ac3db01e90a461088268851303ec055428789ea21b2140c239218909de2d8823a84eb05ec06c815c84df03640954269845a03dc11841e383c608c2132c1e101ee005a131c0170d8608ba07ac0f70885021e07a8086833f03d429840ed81ea03b2096c0f5033d01660968058825304a402c412b8256016203cc07900b103ee07d80588107020c02c40d981b2016205fc0bf00b1097e240805884bb11d402c41218242016211cc48900b1046608c80588247048c02c411f823e016203bc07700b1037e06f805881c3038402c40e381c6016206dc0db00b102d605a8058817702ec02c40b7816e016208ec11d00b1065e0cb805880eb01d402c40dd81ba016201ac1ad006907f632182388227044c01c41118222058a01bc1fd006d00660d6801880f7397403d41a1919a068208bc11720bd05060a0917a84ab060c331418b8a0e062a127c42304a509360d78322849306bc1864247835e18f2043c3a1010d08f61d0838484770e841c5423787420e1a00bc3d3002d08c61e58016845f0f3400b422d88da005a115c3bd002d08961df801684430de400b407980f2005a10fc3b1002d084e2fa8016842317c400b40838106005a102c5dd002d08062f3801683df0eec00b41ed8792005a038c071002d07a6272801683c70e5400b41e189e2005a0e6c00d0b1106ae002899e827306ac09c41478672023a078c1af0dd613a40a380f10611) (ReplayFast.packedGroup 6 0xec0008411064e0abc1ff840f018202e4003802900de008c24a801502aa04b40a481570206224c3ee80d5064219bc111941503720d6c007809905bd005601d80010172104406082af081e001c193806f0046020400a82070372094401c800f0cf201244498693056101261b381310d260c2c6aa4039864e008c27a8fe906ce04c42ea8048802b00e4028801524f50146183814f11261a4a003c001000d01365728024807700a4000800708ce18d41268081046a0cd40b882c500a2026a015c099031d0006015803b00820b1c01d80410002002a01dc06308220152015c02b000200a40ba800a80030004014841110fe0e02000c173007606a4000804d00570b1c208802a809b00a40b988510ace04b4047840d014e18242d78653009a01b2047c89f001501b642e8555086a0c7c0b681e700d90006014800108ce417c02893c4800300a41fb809108220002014c25f005201a40b982c70016023c43f8126811f01fc42880b480d318d40344037835e020407c8146805302fc014811d027500a601480bf011e04ac4288036811f02fc36f813a805302fc00980b7020e023c08e80ff00520334077408f811e02cc114813e820f4744423865c805302a4014828f016503fe05f80130512047407c40ef821a020a05ac663014e05ca04ec17b01b208ba034c069083d00a608e8028812f03fc73a40778c6a197a034c01b00f9019e9718022807b16b42d3865c80130c6411140078036001c112822b001202a4180815e806b0b8c1748cc28013001c11582250036152400d800703de089410f822b1cfe2b141728b8303e22b2a003c01b00ba00f4090807d00d2002413082ed0b5a08f40038653006a048c0908317007e057c247819709d20b8412b8b7d00ed00f604e801b05da010c0038067007a006c8e2823d0ae218bc08b809680cf00f4033805d025a155400d848f09d202740038043008e058403bc317007e1724180809680db155418d908e807b00f400d805d029205546dd85b10e72006c01e806908160bbc1fd840700ce01740aa8149025a15546dd928704ee123c18f405d80360bb403b805d000e010c01e806d04ba024c092406d80ba010c01e800700ee282c362812480bb02d403b806d003601a402e8237091e418403481ad00fa047c01f84e908fe457c9718f67004502d600d80b50086098205ac0690445025e04b80a880ef002405a406d80ee01b402380b580d2006c04e80b500f90276034805c812f073c2a44077808e101c252823680db011c034805d008e01dc83080690036097403e811f02be00fc03682dd04f901b600d80470446027411b848f00da0c7c0b3407780360bb202ec01b05da0172034c5ad00ed019e11c801d0ace006c02e862f0e72001c0048043007a03b41c0405d80fa088c021806680a3025c02880ec80970cd404040498c66096a00dc0691ebe012c0d9801b07f6101c2058409036e16d4024805d0352097c09e8235047601b48998107025a040c0778321063a11bc33d410780d2006c0d9813d00da16d40248107034a0572081c12d0aaa03bc29040699ebe012c18381b30036102c20485b50d9e17840d382350d4a0f82025c1950366006c1fd8407081610240db85b500923d7c02e81a904be04f411d8111046a02040078679025a1554034806f009614848b8810280d315540778521064245c423780690ce904460d9801b0816069444a404b80de068444a401b9ebe06cc2da8049028608ec0d4812f02223fcc00d806f032a012c29f8081001e19e47748e7d1806042405f86710369050e7af8213025e198a025c1110b6a01240838f5f028602140e1804b09a6005a0a1cf5f022216d402487fd047504be31a81b2822306cc31a85b5032a04bc2cf869322e21e1c98f81b31472050c29f81b70b6a01240838f5f00ba04448b2817d273a03a405f87b7034305b4096417d8aaa143c09680bf0841050e0db8f5f00fe06940a18555025904460d4817d017e02e43f781110fba04b20bec1a90f9605f40d04143836e06cc7af804900ba06a403f81a50efa222c1ea812c825f06cc51c81b71ebe01242da81a9060e04bc11d806d0a7e1a0c89981b5017e3fa4096855505ad04be7af8307036616d40248107032a017411080850386505413280170cd6133c46a9137028604bc3db87910cba08d4843928e836f159c0d941b5947210841ee81cc83673d7c2da80490e72021408381a906024dbc36b86710366084c10a41b38392072c31983e104b60b9c0a24195855e06520d2c5b500923d7c03f80850e720abc0408335053207520d0c46f004505f611a809701d105d604883f6827f02ac0be8174800b001409f4199800a241a0c9c0051341063600289aa831300144d84169800a26da0b1c005109104ce0028844823308441168264820b31740828be6822f06e403e4103834205ac0818e7c822b0204052808a822704b46bc40a588aa0292088d2e30d1d041e0bd84e90475040689b816881f3020c01440f58fca03d2079c2390d31012e0e1804a81d701fc01440c98a12146c11f40a78b5e24da052c45f021501de204873880730a340988166802300e46bc8011004a353c054890f0426029c68a80a51b0618d403b80311aea0e945de820d065100c639c80bb0061029e6a78d79041606dc5de8109074a01646ba80bf0e71029630b83270072))) (q (q (ReplayFast.packedGroup 6 0x190c14d880d207e1dc4217872d0896009c01b80bb0046483c00080030012001400981690692038c08586430536033c2cd880d207e1cb41ec8433071e037c06d8825004612543b8842f0896009c486923f04ea00b40bd8262805b00042aa81e9045e006c36b8034804f038c08581690c860d240678059010601e405482950516086402740058002004c067800304720a0400e8f4503fe33340198189000a016402f833f01b1001600081ff00060a0400780f3010208e47a28189003a00cc66680a10009004e00080090006009c0d5816904720a04079801d1e8a04a4007808100660624050852b0025009e85d81ff0012000c3d3809f02160974013402b800603aa00cd0f705350026000802d003200ac2bf81ab000600940548009000603ec041812a805b000400c802b0afe06ac01680010692037c06d883b000600940fe80a901f6020c10980590512010c48680230036483c0af82e1007d00b60008019005615fc0e081aa8057000400c81ab1076155c01580cf01c6156412b942d0f823bf41b9869f010215040d780c702fe0bfc0a0837480570974001802781d604aa00bc00101c2037407b80d902f6027402c80170086019c6e44019803209740018d7908b200a200cc019004e149c2ab805b00660d2c01580cf285a1f041b9924b01f900ae00180151f6a1f0482e8d4e805303ec0018010804f006439480068033000c50540158006004e07d826e800b14ac062856a80070004002800f0006004c0cb908704ae40d404086eb162a0bec94e801506da039c34f4015832e421c12b8013000a003c00184df0a4e156c3e08ff11c5a18fc81a808103061bac17d90910d820db42e786730cba0974072888500d6064a009c001210e065c0018005001e137c00f81ab0ff2149c2ad87c30f8a1f342eb87bf0f164fe4054807f06020a14078818905f619f498091f5262611a409a85cf02f60dbc0804009869207f2003c0010ff201ac0d540058006421c0028007032e002403587f88013000c0028729000f065c00290870006155c063808104ae001c3e680130f1600cc9f780030aae031c0408305210e002417f8015031219fc2ec4015860a13d4355848f0eba43b439081cc8027421c12b8003060a155c0638081002a17cc00980a8802b155c0638081046609ea004c0d90422002400d815e800f0004001942b1f6a08c406c827b00121b5c14340058002421c0018557018e02040d581970ab2027c2bf8005101e402c8fe84dd01b20462002c3490aae031c0408a530f82417419a87a0800702c40008003001e065c3d388250b360bec1a390930102421c0b4869d01e20634002852d075619f43f48007005a3cda001c001032e1e9c06384f5210e02040b48305066a027c085825d002602a403f85f326de04640af800304f6011c2d9873880270a54159400d83c20a42004c2110511001e3f487f11fe2402c716855b02d1000600080070012021a005c07302aa00fa004c0070002004c004800b015602140bd80710152078c0068155039e0ce4087400d8016000400980070156021406580a8801700a414980010026001c04b4009855e0202003c0090002001c0aa8010800f002417b85cf055e0054007800b0032009c33986bd0fe2402c3f48ff10052003405480610402159c0038081137e20941e3815102d1009e01482af0102000404581091cfa025437c8e78803300340548009000200a431a80c3053a39c4470810480170034054800b17cd005600680a9055e020400480290d92084400a813b00c218d40b540158012053c36492bb02350036180800880170a5c01440098012159c003c001000e00a2004c00d000200240058651015e18d406b801910a202f2005c0010cbe05b4006800903520004a0885a90bda062c33b85550c8e162400580410f6e02b40dd82d322d60aac95d80f50132092a005c001001601a2004c001001a030c111807d002a011406080090b4a04dc0df4009864e330c19280090fca0eb200ac0c3005500360068039004e00540b68555000200ec024865f02e6188442880bd009a106420286130bbe1a5a026c00110fe03a2024c027000201da01dc001002601da01cc0150ace0abc00080290b4a168c08a402b8002197a013c651002a00ac2d485a50b4e01f40b983251b760304013402b8ca216f42b3832702a205b42aa82af000200a46dc864f04b6088c2c1818b09fe0204052853f1d62022a00ac16d040a080400a850b050600ac0a88db90335005600a802b8426000432f8077107e030a00ac201040a05b42aa80010ca20c9c0a88db90c9e088c0c58f24800f04b4008400180520004054813d00c20a5c5f3803b000202a42338567009a208c85d40018ace00ec00082af082202e40148467064e005400383010102056c1b394192996003c349867901da061a003c0150076000423382af081e03040038029025a15540248051042e083c7d085f30056053401c83b71f6644d2028c3070296224c349811a809300ec1578081081e001c02483070296003c44986790d260cd40c74049800200ec0dc80c108220c9c05c8029025a0054157840f000e01242f984f511f60854003854b0d0604e2024cfa1025a1554015814d007244d40fd8787263e3d9c17840398102003c33c81790d263a740c782ad1d7100ae040800f0cf2224c349802a802b) (ReplayFast.packedGroup 5 0x1e9c03d818c8013001c0018005210e05a41a482990d3a1384004818d00164344040854102fe0bec9b2400b90221e2c0029087000e05a41a4800305322792004c00900020014843800702d2166c1a48021010206bc1b8852d0896058c09988ad053613f4370800b149e1aec3da861b07e9002e0c1819c80130014843800702d2202c3df929c800f06f4040801d00063efc0cc9299066a0602002c557000a003c0638081000615d400182990002001c2ab8005001e031c0408003210e06ac24d94470f9a1e2c19a800b015206e4004836103aa0d14096808902da04dc0a2400b910e000a004c005060a003a003c0010006421c0d594470f9a1e2c2ab8005001e031c040800901520a8400382f7066a0d92003c009000202a400190870356511c3e6874908ba155c002800f018e0204294800b0ff2001c06886ef00661d4402f811880171aac2aa90bb069e21a417984f5059100260008003210e06aca2387cd0e920014007845d0be60c0c10b805f0dde4e1495087f8800b0bec00180050fe2402ca238012800b000c00480030026511c3e6878b000a0a8c26f90870bde1afc34d82990c8200443fc83450aaa05b45059067005e086c0ac851706024daa002c00b0009004e000908700a6000a008c0010006421c1b187891a3e402ca2381aa8017000c004c1c7000219cc00190870356511c3e6878b0c821fe42aa816d0cf219f4040818903060324401400589be17bc35e86bf0b9e12f40008003210e06aca2387c30eee001404082990002000c84381ab288e1f343c587c30bae1f043d2801f06c60d1412b908f019e4d6c01980f10312493c527836f02f609a2002c335030a0b540bb819103620b740054003800605dc0018329009600040028003030603cc06381a31b46092408f923f04aa28e400a820d04d617e2002c029027600140018011004a02a400980170036002401f40178022000c6ba4013800635d4000805d0b4e016405d87388013000c02e800902560164326808d00ae024a008c36f000600446bc801302de19546c2401380060094054836f02de000c6a78329040609e469440118006112c0084009800200f40184005800200ac0168017001200140b480270f4e0d2c412859b0026033c001803504ba0374070802325c6063411b84d906e235e401b800f0d3a2ecc6a2824525d20ea41ac909a806f000c0158f04806b00042cd810b02a60e443218018805b01d40138013005a0974958402d800601640b280ba802f002400280270f4e05a400b809f0215005e07d8009000a20940098003002d009e0008009000a20942cd81690026033c00180e301b6037c08583d90692)) (q (ReplayFast.packedGroup 2 0x5a41a4806525b60202006c0f70aa2031c108800d04ca1aac18290210f360ed2005c007000a00240018113210e05a41a4834f1da900260008005210e001c0b483490b36000c2258009045a042c32180a3097a0062004c001000e00240078003033e000400380050b36031c040908702d2000c19a882706ba) (q (ReplayFast.packedGroup 1 0x142cd80030016114408580f7001243f42a88825001a0804102871f22021622006c001000e0024002859b0006002c228810b02f6003400780f7210e) (ReplayFast.packedGroup 0 0x40038003000a034c00482991ce10016000817b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30389 : (runProg 6 (evenMask 217) (s30389,get4 s30389 0) p30389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h32 h64 h76 h78 h87 h88 h90 h91 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s30389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5306,Z1023,Z1023⟩,⟨Z1975,(R (R Z6882 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u49 Z2694 49),(R (R Z7566 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z185 76),Z4308,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u23 Z1159 23),Z5815,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u120 Z2091 120),(R (R Z7030 u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2973,Z7692,Z2973,Z2973⟩⟩,⟨⟨Z363,Z4776,Z363,Z363⟩,⟨(R u91 (R u76 Z1447 76) 91),(R Z6186 u88 88),(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u45 Z2311 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z746 u16 16),(R Z5099 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,Z6684,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),Z5400,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1993,(R Z6926 u16 16),Z1993,Z1993⟩,⟨(R u120 Z2763 120),Z7599,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z247,Z4644,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5842,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2195,(R Z7109 u88 88),Z2195,Z2195⟩,⟨(R u43 Z3011 43),Z7736,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z394,Z4810,Z394,Z394⟩,⟨(R u93 Z1510 93),(R Z6288 u16 16),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2328 109),(R Z7314 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5172 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R Z6747 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7424 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,Z5479,Z1109,Z1109⟩,⟨Z2043,Z6962,Z2043,Z2043⟩,⟨Z2804,(R Z7638 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z292,Z4687,Z292,Z292⟩,⟨(R u26 Z1318 26),Z5972,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2224 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3077 u64 64),Z7776,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4892,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1554 93),(R Z6356 u88 88),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2361 109),(R (R Z7334 u16 16) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3392⟩,⟨⟨(R Z933 u90 90),Z5202,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1877,Z6780,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4230,Z160,Z160⟩,⟨Z1141,Z5501,Z1141,Z1141⟩,⟨(R Z2072 u56 56),Z6988,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7661 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z333,Z4728,Z333,Z333⟩,⟨(R u91 Z1391 91),Z6065,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2250 43),Z7238,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3117 45),(R (R Z7832 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),(R Z5071 u78 78),(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R (R u32 (R Z1649 u16 16) 32) u64 64),(R Z6486 u88 88),(R (R u32 (R Z1649 u16 16) 32) u64 64),(R (R u32 (R Z1649 u16 16) 32) u64 64)⟩,⟨Z2479,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2479,Z2479⟩,Z3488⟩,⟨⟨Z997,Z5283,Z997,Z997⟩,⟨(R u109 Z1930 109),(R Z6822 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,(R Z7503 u88 88),Z2663,Z2663⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z5318,Z1030,Z1030⟩,⟨Z1981,Z6892,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7572 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4366,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1164 23),Z5823,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u120 Z2095 120),(R (R Z7036 u64 64) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2984,(R (R Z7704 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z372,Z4782,Z372,Z372⟩,⟨(R u93 Z1493 93),(R Z6236 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z7299 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3193⟩,⟨⟨Z752,(R Z5158 u78 78),Z752,Z752⟩,⟨Z1780,(R (R Z6700 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z7399 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1097,Z5407,Z1097,Z1097⟩,⟨Z2006,Z6933,Z2006,Z2006⟩,⟨Z2770,Z7607,Z2770,Z2770⟩⟩,⟨⟨Z263,Z4648,Z263,Z263⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5850,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2201,Z7139,Z2201,Z2201⟩,⟨(R u107 Z3033 107),Z7749,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z403 u88 88),Z4870,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u93 Z1516 93),Z6300,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5177 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R (R Z6767 u16 16) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7429 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4171 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5485,Z1113,Z1113⟩,⟨Z2048,(R (R Z6970 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u120 Z2818 120),(R Z7644 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4697,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1322 26),Z6012,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2229 107),Z7192,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3093,Z7782,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z602 76),Z4897,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u32 (R u23 Z1581 23) 32),(R Z6404 u88 88),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7338 u16 16) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3399⟩,⟨⟨(R u91 Z970 91),Z5207,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1881,(R Z6794 u88 88),Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z7459,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4242,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1145 u88 88),Z5508,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2079,(R (R Z7000 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u113 Z2921 113),(R Z7668 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4753 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u91 Z1399 91),Z6072,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7248,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u109 Z3139 109),(R (R Z7842 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5080 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6516,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u128 128),(R Z7366 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3496⟩,⟨⟨Z1001,Z5290,Z1001,Z1001⟩,⟨Z1943,Z6834,Z1943,Z1943⟩,⟨(R u120 Z2667 120),Z7517,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),Z5322,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1985,Z6904,Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u23 Z1203 23) 32),Z5829,(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7059 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2994 u90 90),(R (R Z7722 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z379 u16 16),Z4794,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1498 93),(R Z6254 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),(R Z7303 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z773 u75 75),(R Z5163 u78 78),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u43 Z1789 43),Z6713,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z7411 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4126 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5415,Z1101,Z1101⟩,⟨Z2021,Z6942,Z2021,Z2021⟩,⟨(R u120 Z2774 120),(R (R Z7617 u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z272,Z4668,Z272,Z272⟩,⟨(R u26 Z1310 26),Z5856,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2206,(R (R Z7172 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u107 Z3042 107),Z7760,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 (R u26 Z1530 26) 32),Z6314,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u45 Z2336 45),(R Z7325 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3263⟩,⟨⟨Z883,(R Z5182 u78 78),Z883,Z883⟩,⟨Z1864,(R Z6771 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2556 113),Z7434,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4180 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5491,Z1127,Z1127⟩,⟨Z2053,(R Z6974 u88 88),Z2053,Z2053⟩,⟨(R u120 Z2867 120),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u23 Z308 23),Z4701,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1326 26),(R Z6038 u16 16),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2236 107),(R Z7215 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3101 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u76 Z606 76),(R Z5057 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 (R u91 Z1611 91) 93),(R (R Z6448 u64 64) u128 128),(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7344 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3455⟩,⟨⟨Z989,Z5216,Z989,Z989⟩,⟨Z1887,(R Z6806 u88 88),Z1887,Z1887⟩,⟨Z2648,(R (R Z7478 u64 64) u128 128),Z2648,Z2648⟩,Z3767⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4250,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u23 Z1151 23),Z5796,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u120 Z2083 120),Z7007,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2942,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z351 u87 87),(R Z4762 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u91 (R Z1410 u75 75) 91),Z6102,(R u91 (R Z1410 u75 75) 91),(R u91 (R Z1410 u75 75) 91)⟩,⟨(R u107 Z2276 107),Z7263,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5085 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1742,Z6554,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨Z1005,Z5295,Z1005,Z1005⟩,⟨Z1959,Z6850,Z1959,Z1959⟩,⟨(R u120 Z2671 120),(R (R Z7530 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5387,Z1042,Z1042⟩,⟨Z1989,(R (R Z6916 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2754,Z7588,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z4637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u23 Z1209 23) 32),Z5836,(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,⟨Z2175,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2998 u90 90),(R (R Z7729 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z386,Z4805,Z386,Z386⟩,⟨(R u93 Z1503 93),(R Z6274 u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2324 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3209⟩,⟨⟨(R u76 Z810 76),(R Z5167 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1827 107),(R (R Z6730 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),Z7418,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4156 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5474,Z1105,Z1105⟩,⟨Z2029,(R (R Z6958 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2778,Z7625,Z2778,Z2778⟩⟩,⟨⟨Z283,Z4675,Z283,Z283⟩,⟨(R u26 Z1314 26),Z5866,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2217 43),(R Z7178 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3067,(R (R Z7768 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u26 Z476 26),Z4884,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u32 Z1534 32),Z6338,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2356 109),(R Z7330 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3359⟩,⟨⟨Z922,(R Z5190 u78 78),Z922,Z922⟩,⟨Z1870,(R Z6775 u16 16),Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z7444,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4188 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z5496,Z1131,Z1131⟩,⟨Z2060,(R Z6978 u88 88),Z2060,Z2060⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7655 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u23 Z320 23),Z4708,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1333 26),Z6048,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2244 43),(R Z7228 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R (R Z7817 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z610 76),(R Z5066 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u32 Z1636 32),(R Z6460 u88 88),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2457 u16 16),(R Z7353 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3462⟩,⟨⟨Z993,Z5221,Z993,Z993⟩,⟨(R u45 Z1892 45),(R (R Z6817 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u56 56),(R (R Z7487 u64 64) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨Z180,Z4292,Z180,Z180⟩,⟨(R u23 Z1155 23),Z5805,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u120 Z2087 120),Z7018,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u26 Z2959 26),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z356,(R Z4767 u78 78),Z356,Z356⟩,⟨(R u32 (R u26 Z1424 26) 32),Z6134,(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨(R u45 Z2300 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3176⟩,⟨⟨(R Z695 u16 16),(R Z5094 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1768,(R (R Z6598 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3566⟩,⟨⟨Z1009,Z5301,Z1009,Z1009⟩,⟨Z1967,(R (R Z6868 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2678,(R (R Z7556 u64 64) u128 128),Z2678,Z2678⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,Z5310,Z1024,Z1024⟩,⟨Z1976,(R (R Z6883 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z7567 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z186,Z4340,Z186,Z186⟩,⟨(R u23 Z1160 23),Z5816,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u120 Z2092 120),Z7032,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2975,Z7695,Z2975,Z2975⟩⟩,⟨⟨Z365,Z4778,Z365,Z365⟩,⟨(R u91 Z1448 91),Z6218,(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u45 Z2312 45),(R Z7296 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z747 u16 16),(R Z5100 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,(R (R Z6686 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4032,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),Z5403,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1994,(R Z6927 u16 16),Z1994,Z1994⟩,⟨(R u120 Z2764 120),Z7600,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z256,Z4645,Z256,Z256⟩,⟨Z1254,Z5844,Z1254,Z1254⟩,⟨Z2197,(R Z7112 u88 88),Z2197,Z2197⟩,⟨(R u43 Z3016 43),Z7739,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z397,Z4811,Z397,Z397⟩,⟨(R u93 Z1513 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2329,(R Z7315 u16 16),Z2329,Z2329⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R Z6764 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7425 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4168 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,Z5480,Z1110,Z1110⟩,⟨Z2044,Z6964,Z2044,Z2044⟩,⟨(R u23 Z2807 23),(R Z7639 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z294 u78 78),Z4688,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1319 26),Z5976,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2226 107),Z7189,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3078 u64 64),Z7777,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4893,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z6364,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2363 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3393⟩,⟨⟨(R Z934 u90 90),Z5203,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1878,(R Z6781 u88 88),Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z7455,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩⟩,⟨⟨⟨Z164,Z4232,Z164,Z164⟩,⟨(R Z1142 u88 88),Z5502,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2076,(R (R Z6991 u64 64) u128 128),Z2076,Z2076⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7662 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z335,Z4732,Z335,Z335⟩,⟨(R u91 Z1393 91),Z6066,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2269 107),Z7239,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3119 45),(R (R Z7836 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 (R Z616 u75 75) 76),(R Z5072 u78 78),(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R (R Z6490 u64 64) u88 88) u128 128),(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,⟨(R Z2482 u128 128),(R Z7363 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3489⟩,⟨⟨Z998,Z5284,Z998,Z998⟩,⟨(R u109 Z1931 109),(R Z6823 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R Z7504 u88 88),Z2664,Z2664⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5319,Z1031,Z1031⟩,⟨Z1982,Z6895,Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R Z7573 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4592,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1172 23),Z5825,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2097,(R Z7055 u16 16),Z2097,Z2097⟩,⟨Z2986,Z7713,Z2986,Z2986⟩⟩,⟨⟨(R Z375 u16 16),Z4783,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z6246 u16 16) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R Z7300 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3202⟩,⟨⟨Z753,(R Z5159 u78 78),Z753,Z753⟩,⟨Z1781,(R (R Z6708 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z7401,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,Z5409,Z1098,Z1098⟩,⟨Z2017,(R Z6934 u88 88),Z2017,Z2017⟩,⟨(R u120 Z2771 120),(R (R Z7611 u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z267,Z4652,Z267,Z267⟩,⟨(R u93 Z1299 93),Z5851,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2202,(R (R Z7144 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u107 (R u91 Z3035 91) 107),(R (R Z7753 u64 64) u128 128),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R Z404 u88 88),Z4873,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1517 93),(R Z6302 u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2333 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z6768 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7430 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩⟩,⟨⟨⟨Z87,(R Z4172 u78 78),Z87,Z87⟩,⟨Z1114,Z5486,Z1114,Z1114⟩,⟨Z2049,(R Z6971 u88 88),Z2049,Z2049⟩,⟨(R u120 Z2819 120),(R Z7647 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4698,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1323 26),(R (R Z6026 u64 64) u128 128),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2232 107),Z7193,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3094,(R (R Z7786 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z603 76),Z4901,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u32 Z1582 32),Z6416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7339 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3451⟩,⟨⟨(R u91 Z971 91),Z5213,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1884,Z6795,Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4244,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1147 u88 88),Z5790,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2080,Z7002,Z2080,Z2080⟩,⟨(R u113 Z2924 113),(R Z7669 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z348,(R Z4759 u78 78),Z348,Z348⟩,⟨(R u91 Z1401 91),Z6094,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2273 107),Z7255,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z5081 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6532 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u128 128),(R Z7368 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3498⟩,⟨⟨Z1002,Z5291,Z1002,Z1002⟩,⟨Z1953,Z6843,Z1953,Z1953⟩,⟨Z2668,(R (R Z7521 u64 64) u128 128),Z2668,Z2668⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z5324,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1986,(R Z6905 u88 88),Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z7583,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4624,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1204 23),Z5830,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2995 u90 90),Z7724,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z380,Z4796,Z380,Z380⟩,⟨(R u93 Z1499 93),(R Z6256 u16 16),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z7305 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z775 u75 75),(R Z5164 u78 78),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u107 Z1815 107),(R Z6715 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z7413,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,Z5416,Z1102,Z1102⟩,⟨Z2022,Z6944,Z2022,Z2022⟩,⟨(R u120 Z2775 120),Z7618,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z273,Z4672,Z273,Z273⟩,⟨(R u26 Z1311 26),Z5860,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2212 43),(R Z7174 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7761,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z455 u75 75),Z4880,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u32 (R u26 Z1531 26) 32),Z6316,(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u45 Z2337 45),(R Z7326 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨(R u26 Z894 26),(R Z5184 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1866,(R Z6772 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z7435,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4182 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5492,Z1128,Z1128⟩,⟨Z2054,(R Z6975 u88 88),Z2054,Z2054⟩,⟨(R u120 Z2869 120),(R Z7652 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z309,Z4703,Z309,Z309⟩,⟨(R u26 Z1327 26),Z6042,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2238 107),Z7217,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3102,(R (R Z7796 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z607 76),(R Z5058 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1614 93),(R Z6454 u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3456⟩,⟨⟨Z990,Z5217,Z990,Z990⟩,⟨Z1888,Z6811,Z1888,Z1888⟩,⟨(R Z2650 u56 56),(R (R Z7482 u64 64) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3773⟩⟩,⟨⟨⟨Z177,Z4252,Z177,Z177⟩,⟨(R u23 Z1152 23),Z5799,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2084,(R (R Z7008 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2946,(R Z7680 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z352 u87 87),(R Z4763 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u91 (R Z1411 u75 75) 91),(R Z6108 u16 16),(R u91 (R Z1411 u75 75) 91),(R u91 (R Z1411 u75 75) 91)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7264 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7852 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5086 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1754,(R (R Z6568 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z7379 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3543⟩,⟨⟨Z1006,Z5296,Z1006,Z1006⟩,⟨Z1962,Z6851,Z1962,Z1962⟩,⟨(R u120 Z2672 120),Z7534,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1067 u29 29),Z5391,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1990,(R Z6919 u16 16),Z1990,Z1990⟩,⟨(R Z2756 u56 56),Z7592,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4638,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1212 32),Z5837,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2176,(R (R Z7094 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2999,(R (R Z7731 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z388,Z4806,Z388,Z388⟩,⟨(R u93 Z1506 93),(R Z6276 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2325 109),(R Z7310 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z812,(R Z5169 u78 78),Z812,Z812⟩,⟨(R u107 Z1828 107),(R Z6732 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z7419,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4158 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,Z5475,Z1106,Z1106⟩,⟨Z2032,(R Z6959 u88 88),Z2032,Z2032⟩,⟨Z2780,(R (R Z7626 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z285,Z4676,Z285,Z285⟩,⟨(R u26 Z1315 26),Z5867,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2221 43),(R Z7179 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3073 u64 64),Z7770,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u26 Z478 26),Z4886,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u32 Z1535 32),(R (R Z6346 u64 64) u128 128),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2357 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R Z930 u90 90),(R Z5191 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1874,(R Z6777 u16 16),Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z7448,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5497,Z1138,Z1138⟩,⟨Z2062,(R Z6980 u88 88),Z2062,Z2062⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7656 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z328,Z4722,Z328,Z328⟩,⟨(R u91 Z1387 91),(R Z6054 u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2245 43),(R Z7229 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3108 45),(R (R Z7822 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),(R Z5067 u78 78),(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u32 (R Z1646 u16 16) 32),(R Z6476 u88 88),(R u32 (R Z1646 u16 16) 32),(R u32 (R Z1646 u16 16) 32)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7357 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3464⟩,⟨⟨Z994,Z5279,Z994,Z994⟩,⟨(R u109 Z1918 109),(R Z6819 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2659 120),(R (R Z7488 u64 64) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4293,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1156 23),Z5806,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2088,Z7019,Z2088,Z2088⟩,⟨(R u26 Z2961 26),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z357,Z4768,Z357,Z357⟩,⟨(R u32 (R u26 Z1426 26) 32),Z6160,(R u32 (R u26 Z1426 26) 32),(R u32 (R u26 Z1426 26) 32)⟩,⟨(R u45 Z2301 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z697 u16 16),(R Z5095 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1769,(R (R Z6600 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z7388 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩,⟨⟨Z1017,Z5302,Z1017,Z1017⟩,⟨Z1970,(R (R Z6873 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z7559,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z5311,Z1025,Z1025⟩,⟨Z1979,(R Z6885 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z7568 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4358,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u23 Z1161 23),Z5817,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2093,(R (R Z7033 u64 64) u128 128),Z2093,Z2093⟩,⟨Z2978,(R (R Z7696 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z366,Z4779,Z366,Z366⟩,⟨(R u91 (R u76 Z1449 76) 91),(R (R Z6230 u64 64) u128 128),(R u91 (R u76 Z1449 76) 91),(R u91 (R u76 Z1449 76) 91)⟩,⟨(R u109 Z2313 109),(R Z7297 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3189⟩,⟨⟨(R Z748 u16 16),(R Z5101 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,(R (R Z6688 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4037,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5405,Z1095,Z1095⟩,⟨Z1995,(R Z6928 u16 16),Z1995,Z1995⟩,⟨Z2768,Z7601,Z2768,Z2768⟩⟩,⟨⟨Z261,Z4646,Z261,Z261⟩,⟨(R (R Z1280 u27 27) u29 29),Z5845,(R (R Z1280 u27 27) u29 29),(R (R Z1280 u27 27) u29 29)⟩,⟨Z2199,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2199,Z2199⟩,⟨(R u107 Z3028 107),(R (R Z7740 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z400 u88 88),Z4812,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1514 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2330 45),(R Z7316 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5175 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R Z6765 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7426 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4169 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z5481,Z1111,Z1111⟩,⟨Z2046,Z6967,Z2046,Z2046⟩,⟨(R u120 Z2815 120),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4690,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1320 26),(R Z5984 u88 88),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2227 107),(R Z7190 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3080,Z7778,Z3080,Z3080⟩⟩,⟨⟨(R u43 Z525 43),Z4895,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z6384,Z1572,Z1572⟩,⟨(R Z2381 u78 78),(R (R Z7336 u16 16) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3394⟩,⟨⟨Z936,Z5205,Z936,Z936⟩,⟨Z1879,Z6788,Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7456,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4234,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u88 88),Z5506,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2077,Z6996,Z2077,Z2077⟩,⟨Z2893,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z341,(R Z4751 u78 78),Z341,Z341⟩,⟨(R u91 Z1395 91),Z6068,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2270 107),Z7246,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),(R (R Z7839 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z618,(R Z5073 u78 78),Z618,Z618⟩,⟨(R (R u32 (R Z1651 u16 16) 32) u64 64),(R (R (R Z6492 u64 64) u88 88) u128 128),(R (R u32 (R Z1651 u16 16) 32) u64 64),(R (R u32 (R Z1651 u16 16) 32) u64 64)⟩,⟨Z2483,(R Z7364 u16 16),Z2483,Z2483⟩,Z3491⟩,⟨⟨Z999,Z5286,Z999,Z999⟩,⟨(R u109 Z1936 109),(R Z6824 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2665 120),(R Z7507 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z5320,Z1035,Z1035⟩,⟨Z1983,(R (R Z6900 u64 64) u128 128),Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z7574 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1173 23),Z5826,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7056 u16 16) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2989,(R (R Z7717 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z377 u16 16),Z4784,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z6248 u16 16) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R Z7301 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3203⟩,⟨⟨Z758,(R Z5160 u78 78),Z758,Z758⟩,⟨Z1782,(R (R Z6710 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z7406,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,Z5410,Z1099,Z1099⟩,⟨Z2018,Z6936,Z2018,Z2018⟩,⟨(R u120 Z2772 120),Z7612,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z268,Z4656,Z268,Z268⟩,⟨(R u26 Z1308 26),Z5854,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2203,Z7147,Z2203,Z2203⟩,⟨(R u107 Z3037 107),Z7754,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z405 u88 88),Z4875,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1518 93),(R Z6304 u88 88),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2334 45),(R Z7321 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z6769 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7432 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4177 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,Z5487,Z1115,Z1115⟩,⟨Z2050,(R Z6972 u88 88),Z2050,Z2050⟩,⟨(R u120 Z2821 120),(R Z7648 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4699,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1324 26),(R (R Z6028 u64 64) u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2233 107),Z7200,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3099 u128 128),(R (R Z7790 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z604 76),Z4902,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u23 Z1592 23),Z6440,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7341 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3452⟩,⟨⟨(R u91 Z982 91),Z5214,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1885,Z6801,Z1885,Z1885⟩,⟨Z2626,(R (R Z7467 u64 64) u128 128),Z2626,Z2626⟩,Z3764⟩⟩,⟨⟨⟨Z173,Z4246,Z173,Z173⟩,⟨(R u23 Z1149 23),Z5793,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u120 Z2081 120),Z7003,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4760 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u91 (R Z1407 u75 75) 91),(R (R Z6098 u64 64) u128 128),(R u91 (R Z1407 u75 75) 91),(R u91 (R Z1407 u75 75) 91)⟩,⟨(R u107 Z2274 107),(R (R Z7256 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3143 109),(R (R Z7847 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5082 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6538,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3517⟩,⟨⟨Z1003,Z5292,Z1003,Z1003⟩,⟨Z1955,(R (R Z6847 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2669,Z7522,Z2669,Z2669⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),Z5325,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1987,Z6908,Z1987,Z1987⟩,⟨Z2731,Z7584,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z231 65),Z4626,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 (R u23 Z1206 23) 32),Z5831,(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7063 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u90 90),Z7725,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z381,Z4798,Z381,Z381⟩,⟨(R u93 Z1500 93),(R Z6264 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z776 u75 75),(R Z5165 u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u107 Z1818 107),(R Z6719 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z7414,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4132 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5417,Z1103,Z1103⟩,⟨Z2025,(R (R Z6945 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u120 Z2776 120),(R (R Z7622 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z276,Z4673,Z276,Z276⟩,⟨(R u26 Z1312 26),Z5861,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2213 43),(R Z7175 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7765 u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z459,Z4882,Z459,Z459⟩,⟨(R u32 (R u26 Z1532 26) 32),Z6332,(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u45 Z2338 45),(R Z7327 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨Z906,(R Z5185 u78 78),Z906,Z906⟩,⟨Z1867,(R Z6773 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z7442,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4184 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,Z5493,Z1129,Z1129⟩,⟨Z2056,(R Z6976 u88 88),Z2056,Z2056⟩,⟨(R u120 Z2872 120),(R Z7653 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u23 Z310 23),Z4704,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1329 26),Z6044,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z7223,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3103 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5064 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u91 Z1617 91),(R Z6456 u88 88),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3458⟩,⟨⟨Z991,Z5219,Z991,Z991⟩,⟨Z1889,Z6812,Z1889,Z1889⟩,⟨(R Z2651 u56 56),Z7483,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3774⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4254,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u23 Z1153 23),Z5802,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u120 Z2085 120),(R (R Z7015 u64 64) u128 128),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u26 Z2950 26),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z353,(R Z4765 u78 78),Z353,Z353⟩,⟨(R u91 (R Z1412 u75 75) 91),Z6120,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7271 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z693 u16 16),(R Z5087 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z6570,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3553⟩,⟨⟨Z1007,Z5298,Z1007,Z1007⟩,⟨Z1964,(R (R Z6855 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u120 Z2673 120),(R (R Z7545 u64 64) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4029,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5392,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1991,(R (R Z6920 u16 16) u88 88),Z1991,Z1991⟩,⟨(R Z2757 u56 56),Z7593,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1213,Z5840,Z1213,Z1213⟩,⟨Z2177,Z7102,Z2177,Z2177⟩,⟨(R u43 Z3005 43),(R (R Z7732 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z390,Z4807,Z390,Z390⟩,⟨(R u93 Z1507 93),(R Z6278 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2326 109),(R Z7311 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨(R u76 Z821 76),(R Z5170 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1830 107),(R Z6736 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),Z7421,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5476,Z1107,Z1107⟩,⟨Z2035,Z6960,Z2035,Z2035⟩,⟨Z2785,(R (R Z7629 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z286,Z4684,Z286,Z286⟩,⟨(R u26 Z1316 26),Z5868,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2222 43),(R Z7183 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3074 u64 64),Z7772,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u26 Z479 26),Z4889,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1536 26),(R (R Z6348 u64 64) u128 128),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2358 109),(R (R Z7332 u16 16) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3378⟩,⟨⟨(R Z931 u90 90),(R Z5192 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1875,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z7449,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4224,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1139,Z5498,Z1139,Z1139⟩,⟨Z2064,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2064,Z2064⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7658 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z330,Z4724,Z330,Z330⟩,⟨(R u91 Z1388 91),(R Z6056 u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2247 43),(R Z7234 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3111 45),(R (R Z7829 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),(R Z5068 u78 78),(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R (R u32 Z1647 32) u64 64),(R Z6478 u88 88),(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7359 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3465⟩,⟨⟨Z995,Z5280,Z995,Z995⟩,⟨(R u109 Z1924 109),(R Z6820 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2660 120),(R (R Z7500 u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4295,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1157 23),Z5808,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u120 Z2089 120),(R (R Z7021 u64 64) u128 128),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u26 Z2962 26),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z359,Z4769,Z359,Z359⟩,⟨(R u26 Z1428 26),Z6162,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2309 45),(R Z7293 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z724,(R Z5096 u78 78),Z724,Z724⟩,⟨Z1771,(R (R Z6628 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R Z7389 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3570⟩,⟨⟨Z1018,Z5304,Z1018,Z1018⟩,⟨Z1972,Z6876,Z1972,Z1972⟩,⟨(R u49 Z2687 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5312,Z1029,Z1029⟩,⟨Z1980,(R Z6889 u88 88),Z1980,Z1980⟩,⟨(R u113 Z2713 113),(R Z7569 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z190,Z4362,Z190,Z190⟩,⟨(R u23 Z1162 23),Z5820,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u120 Z2094 120),(R (R Z7035 u64 64) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2983,Z7703,Z2983,Z2983⟩⟩,⟨⟨Z369,Z4781,Z369,Z369⟩,⟨(R u76 Z1459 76),(R (R Z6232 u64 64) u128 128),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2314 109),(R Z7298 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3191⟩,⟨⟨(R Z749 u16 16),(R Z5157 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,Z6694,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,Z5406,Z1096,Z1096⟩,⟨Z1996,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1996,Z1996⟩,⟨Z2769,(R (R Z7604 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z262,Z4647,Z262,Z262⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5846,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2200,(R (R Z7136 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u107 Z3031 107),(R (R Z7747 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z402 u88 88),Z4868,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1515 93),Z6296,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2331 45),(R Z7318 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R Z6766 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7428 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z5483,Z1112,Z1112⟩,⟨Z2047,Z6969,Z2047,Z2047⟩,⟨(R u120 Z2816 120),(R Z7643 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z296,Z4692,Z296,Z296⟩,⟨(R u26 Z1321 26),Z5992,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2228 107),Z7191,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3082,(R (R Z7781 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u43 Z530 43),Z4896,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u32 (R u23 Z1580 23) 32),(R (R Z6400 u64 64) u128 128),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7337 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3395⟩,⟨⟨(R Z960 u27 27),Z5206,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1880,(R (R Z6792 u64 64) u128 128),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7457,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4236,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1144 u88 88),Z5507,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2078 120),Z6997,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u49 Z2902 49),(R Z7667 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z344,(R Z4752 u78 78),Z344,Z344⟩,⟨(R u91 Z1397 91),Z6070,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2271 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3137 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z5079 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6514,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u128 128),(R Z7365 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3495⟩,⟨⟨Z1000,Z5289,Z1000,Z1000⟩,⟨Z1939,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1939,Z1939⟩,⟨(R u120 Z2666 120),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),Z5321,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1984,Z6902,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R Z7576 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4612,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1202 23),Z5827,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2993,Z7718,Z2993,Z2993⟩⟩,⟨⟨(R Z378 u16 16),Z4793,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1497 93),(R Z6252 u16 16),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z7302 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3204⟩,⟨⟨(R Z772 u75 75),(R Z5162 u78 78),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1784,(R (R Z6712 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2522,(R (R Z7410 u64 64) u128 128),Z2522,Z2522⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,Z5411,Z1100,Z1100⟩,⟨Z2020,Z6937,Z2020,Z2020⟩,⟨(R u120 Z2773 120),Z7613,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z271,Z4664,Z271,Z271⟩,⟨(R u26 Z1309 26),Z5855,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2204,(R (R Z7162 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7758 u64 64) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,Z6312,Z1519,Z1519⟩,⟨(R u45 Z2335 45),(R Z7322 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R Z6770 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4178 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1126,Z5489,Z1126,Z1126⟩,⟨Z2051,(R Z6973 u88 88),Z2051,Z2051⟩,⟨(R Z2839 u87 87),(R Z7650 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z300,Z4700,Z300,Z300⟩,⟨(R u26 Z1325 26),Z6034,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2235 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3100 u128 128),Z7792,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z605 76),Z4903,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 (R u91 Z1610 91) 93),(R (R Z6446 u64 64) u128 128),(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3454⟩,⟨⟨(R Z985 u87 87),Z5215,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1886,(R (R Z6805 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2628,(R (R Z7473 u64 64) u128 128),Z2628,Z2628⟩,Z3765⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4248,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u23 Z1150 23),Z5794,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2082,Z7005,Z2082,Z2082⟩,⟨(R u113 Z2937 113),(R Z7673 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4761 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u91 (R Z1409 u75 75) 91),(R (R Z6100 u64 64) u128 128),(R u91 (R Z1409 u75 75) 91),(R u91 (R Z1409 u75 75) 91)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7261,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3145 109),(R (R Z7848 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5083 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1731,Z6552,Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R Z7372 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩,⟨⟨Z1004,Z5293,Z1004,Z1004⟩,⟨Z1956,Z6849,Z1956,Z1956⟩,⟨Z2670,Z7526,Z2670,Z2670⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),Z5326,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1988,Z6913,Z1988,Z1988⟩,⟨Z2734,(R (R Z7587 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1207 23),Z5835,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2155,(R Z7066 u16 16),Z2155,Z2155⟩,⟨(R Z2997 u90 90),(R (R Z7726 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z384,Z4804,Z384,Z384⟩,⟨(R u93 Z1501 93),(R Z6266 u16 16),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2323 109),(R Z7307 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z808 76),(R Z5166 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u107 Z1819 107),Z6722,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z7417,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4154 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z5473,Z1104,Z1104⟩,⟨Z2026,Z6954,Z2026,Z2026⟩,⟨Z2777,Z7624,Z2777,Z2777⟩⟩,⟨⟨Z277,Z4674,Z277,Z277⟩,⟨(R u26 Z1313 26),Z5862,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2214 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3052,(R (R Z7767 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u26 Z465 26),Z4883,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u32 Z1533 32),Z6334,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2339 45),(R Z7328 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357⟩,⟨⟨Z921,(R Z5186 u78 78),Z921,Z921⟩,⟨Z1869,(R Z6774 u16 16),Z1869,Z1869⟩,⟨Z2575,(R (R Z7443 u64 64) u128 128),Z2575,Z2575⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4186 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z5494,Z1130,Z1130⟩,⟨Z2058,(R Z6977 u88 88),Z2058,Z2058⟩,⟨(R u120 Z2878 120),(R Z7654 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z315,Z4706,Z315,Z315⟩,⟨(R u26 Z1330 26),Z6046,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2243 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3104 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z609 76),(R Z5065 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u32 Z1630 32),(R Z6458 u88 88),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2435,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z992,Z5220,Z992,Z992⟩,⟨Z1890,Z6813,Z1890,Z1890⟩,⟨(R Z2653 u56 56),(R (R Z7485 u64 64) u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3793⟩⟩,⟨⟨⟨Z179,Z4256,Z179,Z179⟩,⟨(R u23 Z1154 23),Z5804,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2086,Z7016,Z2086,Z2086⟩,⟨Z2958,(R Z7683 u88 88),Z2958,Z2958⟩⟩,⟨⟨Z354,(R Z4766 u78 78),Z354,Z354⟩,⟨Z1413,(R Z6124 u88 88),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R Z694 u16 16),(R Z5093 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1756,Z6586,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z7384 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3564⟩,⟨⟨Z1008,Z5300,Z1008,Z1008⟩,⟨Z1965,(R (R Z6862 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2674,Z7547,Z2674,Z2674⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5397,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1992,(R Z6922 u16 16),Z1992,Z1992⟩,⟨(R u120 Z2762 120),(R (R Z7596 u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z244,Z4640,Z244,Z244⟩,⟨(R u32 Z1215 32),Z5841,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2178,(R (R Z7106 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u43 Z3007 43),Z7735,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z392,Z4808,Z392,Z392⟩,⟨(R u93 Z1509 93),(R Z6286 u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2327 109),(R Z7312 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5171 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1833,Z6739,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5478,Z1108,Z1108⟩,⟨Z2041,Z6961,Z2041,Z2041⟩,⟨Z2787,(R (R Z7632 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z289,Z4685,Z289,Z289⟩,⟨(R u26 Z1317 26),Z5872,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2223 43),(R Z7186 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3075 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4891,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1538 26),Z6352,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u109 Z2360 109),(R (R Z7333 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3380⟩,⟨⟨Z932,Z5193,Z932,Z932⟩,⟨Z1876,Z6779,Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z7451,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨Z1140,Z5500,Z1140,Z1140⟩,⟨Z2067,Z6987,Z2067,Z2067⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (R Z7659 u64 64) u88 88) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z331,Z4726,Z331,Z331⟩,⟨(R u91 Z1390 91),Z6062,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2248 43),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3113 45),(R (R Z7831 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 (R Z614 u75 75) 76),(R Z5070 u78 78),(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R (R u32 (R Z1648 u16 16) 32) u64 64),(R Z6484 u88 88),(R (R u32 (R Z1648 u16 16) 32) u64 64),(R (R u32 (R Z1648 u16 16) 32) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7360 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3467⟩,⟨⟨Z996,Z5282,Z996,Z996⟩,⟨(R u109 Z1925 109),(R Z6821 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2661 120),(R Z7502 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4306,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u23 Z1158 23),Z5810,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2090,(R (R Z7026 u64 64) u128 128),Z2090,Z2090⟩,⟨(R u26 Z2965 26),Z7688,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨(R u32 Z1431 32),(R Z6170 u16 16),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u45 Z2310 45),(R Z7294 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z735,(R Z5097 u78 78),Z735,Z735⟩,⟨Z1772,Z6682,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z7390 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨Z1019,Z5305,Z1019,Z1019⟩,⟨Z1973,(R (R Z6880 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u49 Z2688 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30389 ok30389)
