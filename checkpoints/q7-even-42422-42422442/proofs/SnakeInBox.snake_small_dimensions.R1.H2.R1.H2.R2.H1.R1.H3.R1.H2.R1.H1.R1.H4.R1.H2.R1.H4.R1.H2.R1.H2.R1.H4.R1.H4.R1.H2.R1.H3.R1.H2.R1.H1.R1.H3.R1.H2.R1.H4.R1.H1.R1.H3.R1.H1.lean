import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s39270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 936856480001851452) (lf 57349)) (node (lf 31338833158153) (lf 1143997876691763224) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 8264979114614571089974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 855762003921715214) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 3288686607) (lf 819741997224149020) (lf 3288686607) (lf 3288686607)) (node (lf 131405532717199) (lf 9371900862525073948744) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 1098975075497836592) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 878294296917508126) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 6862945487022662680606) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023575) (lf 116009886548010) (lf 2023575) (lf 2023575)) (node (lf 136905708339416) (lf 1062927584633257998) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 105014032031887) (lf 1144021519950659638) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244535) (lf 7084387486198430908456) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 720654014831771656) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 8560081975002093977638) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3440973) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 8264898033328603856920) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 9150512902146787754038) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 96767761809456) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11543879818) (lf 3506559) (lf 11543879818) (lf 11543879818)) (node (lf 7449403407) (lf 1008898681950502940) (lf 7449403407) (lf 7449403407)) (node (lf 794705) (lf 122604942852104) (lf 794705) (lf 794705)) (node (lf 129757943038128) (lf 129751768203324) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 6715326495144419672198) (lf 1116982328389730334) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220161174) (lf 9371720695450234617886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 116009617293350) (lf 14564368537) (lf 14564368537)) (node (lf 16846332141) (lf 91270202982438) (lf 16846332141) (lf 16846332141))) (node (node (lf 303139) (lf 927847081589604387) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 8265069178910537269288) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 738665109706276872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 7674638261661448142890) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 8264961083723387158552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 9150485882748046737466) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960523) (lf 855774098549620772) (lf 7449960523) (lf 7449960523))) (node (node (lf 86871016292486) (lf 878304192119652376) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362477609) (lf 1116992771199516700) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 14966587532) (lf 64327135043605) (lf 64327135043605)) (node (lf 2040053) (lf 1099005861823414376) (lf 2040053) (lf 2040053))) (node (node (lf 972865490711134356) (lf 1116985077504344104) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94300641436780481776779288) (lf 8265006123018195828766) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 614427) (lf 1062965521945559082) (lf 614427) (lf 614427)) (node (lf 1148553160883421374) (lf 130852622024764) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15369314469) (lf 1117002671837872200) (lf 15369314469) (lf 15369314469)) (node (lf 9371810785588751548574) (lf 7084387488397454164012) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 7010564485504485965872) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899020805) (lf 3178857) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802479684) (lf 9371846814931498893376) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1941739) (lf 855777397084504106) (lf 1941739) (lf 1941739))) (node (node (lf 1204243) (lf 100066497314844) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 954873077803057180) (lf 12550824083) (lf 12550824083)) (node (lf 778311) (lf 122609506287696) (lf 778311) (lf 778311)) (node (lf 16577880247) (lf 765690006005432334) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025429) (lf 1116987276527599660) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911276699) (lf 9372062969021915398174) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056347) (lf 1071986468652433516) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 8707655926492527198244) (lf 3293443) (lf 3293443))) (node (node (lf 8486322021408760414342) (lf 1117015860944044099) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953567408) (lf 9150485875051465343020) (lf 12953567408) (lf 12953567408)) (node (lf 16443547845) (lf 8781505937789120135176) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 855781789896474674) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1062963868517138492) (lf 1138821)) (node (lf 57728186064937) (lf 7084261376612771282968) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 7600923349557583544374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 1071934786035892238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 7449485351) (lf 927828389891653660) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125297806) (lf 8265096221399022469198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040927441) (lf 1062947377990434866) (lf 16040927441) (lf 16040927441))) (node (node (lf 2080563207) (lf 878301993499017246) (lf 2080563207) (lf 2080563207)) (node (lf 93694038668630720082395158) (lf 7822176178857304195102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 14966587452) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 8781505941087655018510) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 927848738104918074) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592311) (lf 9371783751342576058408) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7010402333927667777544) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 91263492096038) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 6862963498122637312024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 9371900852629469298742) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 104464343203902) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080497675) (lf 3277185) (lf 2080497675) (lf 2080497675)) (node (lf 11142328850567661961230) (lf 837764092583575580) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 15101206735) (lf 950356287525617672) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 936853185493598270) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 8264961087021922041886) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885001) (lf 1004399485335765034) (lf 16711885001) (lf 16711885001)) (node (lf 16779215068) (lf 1062942981286101034) (lf 16779215068) (lf 16779215068))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 106115691405495) (lf 9371900844932887904296) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876163) (lf 747672308692598792) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 8560090984400371990570) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 7379535382582227583000) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 9150512904345811009594) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 1071946880663797796) (lf 16846266603) (lf 16846266603))) (node (node (lf 113260302033030) (lf 927848735823216664) (lf 113260302033030) (lf 113260302033030)) (node (lf 12953460905) (lf 927843783054671900) (lf 12953460905) (lf 12953460905)) (node (lf 102762974708232082422267924) (lf 116010289037360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007269) (lf 87970460139534) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 878304193461829676) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 8265042151815214858270) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 1098994318964588586) (lf 1810643) (lf 1810643)) (node (lf 8523620417) (lf 6567788577942053109796) (lf 8523620417) (lf 8523620417))) (node (node (lf 1368103) (lf 1008919579315667022) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8264979109117012951084) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 936823494652919816) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 1044931877552980016) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125901) (lf 7822347312344609701912) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495254456089575492) (lf 9371873836529263165504) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 15906676909) (lf 1062942979943923754) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 105564055535644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 954876376337989660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 122606285078542) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 792711603769704462) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1279072875734867994) (lf 837769597188259894) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1126004372998078634) (lf 7379472340983537303592) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794717) (lf 738667313829806088) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 936838887815741476) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 1144050655733727352) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 9150512896649229615148) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167)) (node (lf 3309881) (lf 8707718984583891894322) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1099008059235991612) (lf 1138823)) (node (lf 97318121824421) (lf 9150296712871999160344) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181895) (lf 9371810780636921724982) (lf 5302181895) (lf 5302181895)) (node (lf 13282196222757368004648) (lf 81373256155156) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 4228210727) (lf 1144001175226662940) (lf 4228210727) (lf 4228210727)) (node (lf 5436465225) (lf 9371954909019137376334) (lf 5436465225) (lf 5436465225)) (node (lf 15906709681) (lf 114358605185080) (lf 15906709681) (lf 15906709681))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 950356289404665892) (lf 8120967257) (lf 8120967257)) (node (lf 2056435) (lf 6494019607249497178132) (lf 2056435) (lf 2056435))) (node (node (lf 123705863954585) (lf 1008908577555374138) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 8265006128515753967656) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 792721504474628104) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490073) (lf 882796790993616934) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 7379562422871689527354) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016073) (lf 129753110642796) (lf 16712016073) (lf 16712016073))) (node (node (lf 122887) (lf 89620398440472) (lf 122887) (lf 122887)) (node (lf 4362477613) (lf 954857684640038940) (lf 4362477613) (lf 4362477613)) (node (lf 942163) (lf 122604673794056) (lf 942163) (lf 942163)) (node (lf 1675405039932162148) (lf 936856484028481604) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10330573028832560988168) (lf 878301994170105896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 7600896314765679738910) (lf 66524279136281) (lf 66524279136281)) (node (lf 778333) (lf 116009885728810) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 10737909816) (lf 2089087) (lf 2089087))) (node (node (lf 10773096719422698307588) (lf 1116999922857476160) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200686117047) (lf 6863008545114027376684) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 6494019600652427411464) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 936842186350624810) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 9150422813661565763608) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 9371900854828492554298) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 91268860837926) (lf 16040943819) (lf 16040943819))) (node (node (lf 5436219407) (lf 1008913529116033048) (lf 5436219407) (lf 5436219407)) (node (lf 63225878470707) (lf 1144016568389681180) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406036) (lf 14966423608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 738668408241160206) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 878307491996762156) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232307) (lf 8265069173412979130398) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827019) (lf 1062972119417978928) (lf 1827019) (lf 1827019)) (node (lf 211114689036352) (lf 6567806592340562624548) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 3691307015) (lf 1008922875703066708) (lf 3691307015) (lf 3691307015)) (node (lf 4362592313) (lf 7600923344060025405484) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 882780298319200264) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 882802288551755824) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001325701) (lf 3260781) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 8265096191712208519192) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9150593972437638709312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 96766418944048) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190509573) (lf 113262784528412) (lf 46731190509573) (lf 46731190509573)) (node (lf 16443023509) (lf 1008922871206674460) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 1004396184921784334) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 8781451897892126474254) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 927848737836482614) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 9150359772062875484200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761885) (lf 76974941208584) (lf 761885) (lf 761885)) (node (lf 3293449) (lf 7674728330355460833316) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663433) (lf 774702701744455704) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 9371900847131911159852) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 666610819571810318) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 127550328635448) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 7084306412609045069848) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 9150485880549023481910) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 936830095749414932) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449600043) (lf 864783491727163420) (lf 7449600043) (lf 7449600043)) (node (lf 5436465225) (lf 9372062998708729348180) (lf 5436465225) (lf 5436465225)) (node (lf 130857723297968) (lf 104463000387644) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 7600833264370896437278) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 1062972118612672548) (lf 8120901657) (lf 8120901657)) (node (lf 17114816747) (lf 90170691354660) (lf 17114816747) (lf 17114816747))) (node (node (lf 123156108132504) (lf 1144016570873266234) (lf 123156108132504) (lf 123156108132504)) (node (lf 69823216705591) (lf 8265042157312772997160) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714698912) (lf 936836692550746120) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440925) (lf 1071947978161750054) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 6863008534118911098904) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 9150449853951027707962) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 792723703766319140) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 647183) (lf 756694357796782104) (lf 647183) (lf 647183)) (node (lf 532529) (lf 837769590141796380) (lf 532529) (lf 532529)) (node (lf 1990867) (lf 78074721493006) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1062963870664851536) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394325) (lf 878307491728326696) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279021593) (lf 9371783745845017919518) (lf 66524279021593) (lf 66524279021593)) (node (lf 680011) (lf 950367284923760682) (lf 680011) (lf 680011)) (node (lf 140204310388927) (lf 134151156957240) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10773348923200854310916) (lf 954873085252239432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551866527) (lf 7822239236948668891180) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 8781415865796572561416) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 1098971775351881770) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 7822284261949826400280) (lf 59927477755949) (lf 59927477755949)) (node (lf 1053955576127045770) (lf 7600959383852160712768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 792727002301202474) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331226120) (lf 107212987154460) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11289920815357025861650) (lf 1008911876090232860) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729159) (lf 122608298328126) (lf 729159) (lf 729159)) (node (lf 17114800375) (lf 7010510423617259749390) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550660251) (lf 954857689941966892) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 9150539910550412492830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 129756532932668) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 8707628904894762926116) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 1144030864524427348) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575921) (lf 9371810775139363586092) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 1071931485487333384) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 1071953475719888944) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900803497552822404) (lf 3178869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 9371954879332323426328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 9150512912042392404040) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 936845488912203824) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876933) (lf 123158389325852) (lf 10268876933) (lf 10268876933)) (node (lf 134152365310100) (lf 1144037459110920220) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023647) (lf 1044951121556996110) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 855761998687207438) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521357615247) (lf 1008913531129298998) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221912093) (lf 7379517376979811090472) (lf 35738221912093) (lf 35738221912093)) (node (lf 794719) (lf 936825697434468360) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 6567833615037838524454) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241161) (lf 900803493189877784) (lf 57727112241161) (lf 57727112241161)) (node (lf 6778593349) (lf 7084387493895012302902) (lf 6778593349) (lf 6778593349)) (node (lf 15638257831) (lf 765690011374141454) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1071971067906097208) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 1044942872669356092) (lf 155655)) (node (lf 57728185999397) (lf 6198817661073102192664) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276696404162) (lf 9150422830154240180278) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 936826797214531598) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 7449485355) (lf 837756396002066460) (lf 7449485355) (lf 7449485355)) (node (lf 131405532684431) (lf 9150593976835685220424) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960233) (lf 97865930571826) (lf 16040960233) (lf 16040960233))) (node (node (lf 1677910035) (lf 774708756708950046) (lf 1677910035) (lf 1677910035)) (node (lf 34638441930791) (lf 7084306415907579953182) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002143725928598) (lf 122606956314666) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905574121688) (lf 1071934784022216718) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 105014031999119) (lf 864793393975787578) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592315) (lf 7379535391378320605224) (lf 4362592315) (lf 4362592315)) (node (lf 1827023) (lf 6272532570977943535624) (lf 1827023) (lf 1827023)) (node (lf 3227925) (lf 801731996895559718) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 9150341748868272947224) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 9371873831031705026614) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 97867273437234) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 94567463469188) (lf 3539327) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600015) (lf 1116985074618007580) (lf 7449600015) (lf 7449600015)) (node (lf 6510223433) (lf 1004380791356112904) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 130851279847484) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 1116979577060089886) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 6863008537417445982238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 122606687060006) (lf 15101272265) (lf 15101272265)) (node (lf 16443613405) (lf 91270203015206) (lf 16443613405) (lf 16443613405))) (node (node (lf 319523) (lf 927847087293972544) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 9371873823335123632168) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 7674584199774221926408) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 8560081977201117233194) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 9150404799263056248856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 9371846811632964010042) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 936838891842437156) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 864780748853870616) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 1144014369366392860) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632900) (lf 116009483730980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1071986463082397804) (lf 16712114405) (lf 16712114405))) (node (node (lf 972861642219094152) (lf 819749701120606252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308769138242289688) (lf 9150449838557864919070) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1007643) (lf 1062972119015325738) (lf 1007643) (lf 1007643)) (node (lf 9408965512754617893054) (lf 936856485370658884) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611185285) (lf 1144024269602144328) (lf 11611185285) (lf 11611185285)) (node (lf 1144019871287689374) (lf 7379535393577343860780) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 96761050234928) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751668233) (lf 3211625) (lf 2751668233) (lf 2751668233)) (node (lf 97318390292621) (lf 8265042148516679974936) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495245659191197764) (lf 7822347334334842257472) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 15906726061) (lf 882798994848776234) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 107214597963804) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 1008916274136809500) (lf 16308986035) (lf 16308986035)) (node (lf 581655) (lf 127557509939304) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 7010528438015769264142) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279055281468424212) (lf 1116999921515298860) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 105015911211163) (lf 6715389554328785485864) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 639588122027474952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 7010564478907416199204) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 1117015865977405536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953567392) (lf 9371846803936382615596) (lf 12953567392) (lf 12953567392)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 1062947375842558002) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1062977062656868412) (lf 1204357)) (node (lf 57727649128457) (lf 7379409281792660979736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139051561) (lf 87970863480852) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 4228259855) (lf 954849988058529820) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092566125265038) (lf 9150539936938691559502) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040927409) (lf 9395732536) (lf 16040927409) (lf 16040927409))) (node (node (lf 3691241495) (lf 837759151492251678) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855654) (lf 8264898036627138740254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 129757338665068) (lf 8120901717) (lf 8120901717)) (node (lf 8255332411) (lf 7674728318260832927758) (lf 8255332411) (lf 8255332411))) (node (node (lf 8191210140627843072142) (lf 954865386523361338) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356211743) (lf 7379562412976084877352) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 7674485120582419595272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 855775192826708006) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 7084324427007554584600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 107762878087236) (lf 15638241449) (lf 15638241449))) (node (node (lf 122891) (lf 3342721) (lf 122891) (lf 122891)) (node (lf 11142328850567661928462) (lf 864785690750451740) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 15101206729) (lf 74772361183240) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 1044939576550686782) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 774711505823563816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023607) (lf 9150404802561591132190) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270233) (lf 950357389318963242) (lf 14564270233) (lf 14564270233)) (node (lf 16779149532) (lf 96767761121328) (lf 16779149532) (lf 16779149532))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 106115691405471) (lf 9150593959243499175976) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925351) (lf 747672308961034248) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 8707664936990316838954) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350187) (lf 7600896311467144855576) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 9371873833230728282170) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 765703205513674790) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 954852741401444376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105564995944616) (lf 954865381221548060) (lf 105564995944616) (lf 105564995944616)) (node (lf 134704470204565) (lf 122607358804016) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007253) (lf 87970460172302) (lf 2007253) (lf 2007253))) (node (node (lf 2080612379) (lf 864785690750451747) (lf 2080612379) (lf 2080612379)) (node (lf 67624193466427) (lf 9150485867354883948574) (lf 67624193466427) (lf 67624193466427)) (node (lf 1810635) (lf 116010288382000) (lf 1810635) (lf 1810635)) (node (lf 8120967233) (lf 747687702123823140) (lf 8120967233) (lf 8120967233))) (node (node (lf 3691323431) (lf 1117005968225271886) (lf 3691323431) (lf 3691323431)) (node (lf 35738356260921) (lf 9150422824656682041388) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693605) (lf 1044909887320424456) (lf 7315693605) (lf 7315693605)) (node (lf 3440943) (lf 1062946276330897456) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 8265069170114444247064) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1071950179198681130) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 107215269134364) (lf 1220629) (lf 1220629)) (node (lf 12013838485) (lf 1008919572671741980) (lf 12013838485) (lf 12013838485)) (node (lf 1827033) (lf 1004392886386851854) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 8560081961807954444302) (lf 2039929) (lf 2039929))) (node (node (lf 1279072875734867988) (lf 878304194132918326) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1126004372998078618) (lf 7600833269868454576168) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321693) (lf 765688911594078216) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 1044925280483246116) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 1144050657881211000) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 9371873825534146887724) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8707800026287440527368) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 104457765879864) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 7674728344649111994430) (lf 1204359)) (node (lf 92919941079177) (lf 6346436649659320827928) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 7600959378354602573878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 81373256187924) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 2886000655) (lf 774711497837576220) (lf 2886000655) (lf 2886000655)) (node (lf 6510223439) (lf 9372062995410194464846) (lf 6510223439) (lf 6510223439)) (node (lf 15906513073) (lf 127552744915000) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268893319) (lf 900827138461597726) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 6862963501421172195358) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 1004399484933111844) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 792714902304587796) (lf 2056427) (lf 2056427))) (node (node (lf 123708011454623) (lf 1008913531397734458) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 9150449844055423057960) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 87970057486344) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522841) (lf 936839987327369254) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 3959791659) (lf 8264916047727113371672) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527523827993837576) (lf 7600923351756606799930) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16712016041) (lf 134151157153908) (lf 16712016041) (lf 16712016041))) (node (node (lf 5301723143) (lf 107212584484888) (lf 5301723143) (lf 5301723143)) (node (lf 401453) (lf 1008900880973791260) (lf 401453) (lf 401453)) (node (lf 679955) (lf 950373879711924232) (lf 679955) (lf 679955)) (node (lf 1675405039932047444) (lf 1044942875085570116) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10330573028832560971784) (lf 837761900606865448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 7822257243650597011486) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 122606955495466) (lf 761931) (lf 761931)) (node (lf 8523833455) (lf 104464342564920) (lf 8523833455) (lf 8523833455))) (node (node (lf 10773348923201055662114) (lf 1144019869408149568) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 140200686117023) (lf 7084369473998944649260) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 765686707470549000) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1044928579018129450) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 9371783742546483036184) (lf 59927477723179) (lf 59927477723179)) (node (lf 647243) (lf 9150593969139103825978) (lf 647243) (lf 647243)) (node (lf 16040943787) (lf 855775198061248550) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219401) (lf 1116982327987077144) (lf 5436219401) (lf 5436219401)) (node (lf 11289668611578869858322) (lf 900825483422728220) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9002984002601856041108) (lf 14161117244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 6494001589552452780046) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959676955) (lf 900814494413422636) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 9150512888952648220702) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 14160461880) (lf 2056415) (lf 2056415)) (node (lf 1729451534196670528) (lf 765702100633337892) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 88859811120682653817520134) (lf 1008922877850550356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 7822284272944942678060) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 936823494652952584) (lf 15906709733) (lf 15906709733)) (node (lf 3195187) (lf 936845484885508144) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187370117) (lf 3342701) (lf 110511187370117) (lf 110511187370117)) (node (lf 792728653582860428) (lf 9150539907251877609496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 9371954901322555981888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 96766418976816) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182728842672787832836) (lf 116559171977244) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11946721428) (lf 1117009263874179100) (lf 11946721428) (lf 11946721428)) (node (lf 1728711) (lf 116008006647822) (lf 1728711) (lf 1728711)) (node (lf 8121032761) (lf 78069352562702) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960982613777399822) (lf 954863187500105782) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738222026797) (lf 9371720700947792756776) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 76974941241352) (lf 15101305045) (lf 15101305045)) (node (lf 3358987) (lf 6494019617145101828134) (lf 3358987) (lf 3358987))) (node (node (lf 57727649128487) (lf 819738698689249304) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 9150593961442522431532) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 87970460827662) (lf 16040927463) (lf 16040927463)) (node (lf 3244349) (lf 129749620326456) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335435) (lf 3539273) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 7379454317788934766616) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 9371846809433940754486) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 90170692042788) (lf 16712016103) (lf 16712016103))) (node (node (lf 94567463469188) (lf 3408255) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449436175) (lf 900812289282998300) (lf 7449436175) (lf 7449436175)) (node (lf 6510223439) (lf 9372063005305799114848) (lf 6510223439) (lf 6510223439)) (node (lf 1071986469257216176) (lf 107761535320124) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10671546503) (lf 1008895937332641822) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322663) (lf 7822194193255813709854) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1071979317867429924) (lf 15101272277) (lf 15101272277)) (node (lf 17114816699) (lf 90170691387428) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079192) (lf 1144021520219095098) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 9150485872852442087464) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976446263456) (lf 6125057697579801018376) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473693) (lf 1098969576328626214) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498123) (lf 7084369463003828371480) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035269) (lf 9371810782835944980538) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 801730903021076516) (lf 1925227) (lf 1925227))) (node (node (lf 5301854223) (lf 774708756306296856) (lf 5301854223) (lf 5301854223)) (node (lf 35737416605737) (lf 864791188308672540) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 122605077102606) (lf 1728659) (lf 1728659)) (node (lf 2007283) (lf 1071971069919608912) (lf 2007283) (lf 2007283))) (node (node (lf 119307817394313) (lf 900827139132686376) (lf 119307817394313) (lf 119307817394313)) (node (lf 11511056563710617518104) (lf 7379562407478526738462) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1007699) (lf 950373881993625642) (lf 1007699) (lf 1007699)) (node (lf 1148555360443678942) (lf 104464342564924) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11611218085) (lf 1008916280780783688) (lf 11611218085) (lf 11611218085)) (node (lf 140200551833759) (lf 8264961094718503436332) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 792708304966385672) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 8707718980185845383210) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 8265006119719660945432) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436432453) (lf 7822320312737077985344) (lf 5436432453) (lf 5436432453)) (node (lf 1941613) (lf 801734201555959850) (lf 1941613) (lf 1941613))) (node (node (lf 149538950479886) (lf 92369915805724) (lf 149538950479886) (lf 149538950479886)) (node (lf 12550856883) (lf 1116998268757737500) (lf 12550856883) (lf 12550856883)) (node (lf 974937) (lf 107761535443012) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 8560036925811680657422) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 954870334929666092) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9371900839435329765406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 129757338239036) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 792723698397610020) (lf 3219847) (lf 3219847))) (node (node (lf 819747502366670982) (lf 1144030866671910996) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362543153) (lf 7600959372857044434988) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 7231979435594699227144) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 1098975073886765104) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900812293645844612) (lf 3195253) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062946280693858444) (lf 9372062965723380514840) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300559) (lf 9371873840927309676616) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 1044931879969292336) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295441557) (lf 136350381572124) (lf 14295441557) (lf 14295441557)) (node (lf 134152365310100) (lf 1144050653250650140) (lf 134152365310100) (lf 134152365310100)) (node (lf 1826967) (lf 1044957718626762766) (lf 1826967) (lf 1826967)) (node (lf 136905708437736) (lf 882783596854083598) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 105014166282395) (lf 1116992774085738550) (lf 105014166282395) (lf 105014166282395)) (node (lf 1423172670715281452) (lf 8264961092519480180776) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778319) (lf 1044912088491556872) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 792724797640802342) (lf 3457297) (lf 3457297))) (node (node (lf 31339370061861) (lf 954846689523630104) (lf 31339370061861) (lf 31339370061861)) (node (lf 4899512325) (lf 7379535399074901999670) (lf 4899512325) (lf 4899512325)) (node (lf 16577847527) (lf 792711609138413582) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 1044939574134423612) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1062957271447273532) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 954873085387358340) (lf 9371783759039157452854) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 1044913188271620110) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9814001136677396004875) (lf 3375481) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 4228259879) (lf 864777994168942620) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092566125297862) (lf 9371954905720602493000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960209) (lf 97865930604594) (lf 16040960209) (lf 16040960209))) (node (node (lf 2080579607) (lf 878296495940796446) (lf 2080579607) (lf 2080579607)) (node (lf 65424767508519) (lf 7379454321087469649950) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 122607358967856) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 7231979438893234110478) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 878307492936286266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356244511) (lf 8264979106917989695528) (lf 35738356244511) (lf 35738356244511)) (node (lf 2089183) (lf 6493893499862860808200) (lf 2089183) (lf 2089183)) (node (lf 3277077) (lf 801731997163995174) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 9371702677753190219800) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 10738565176) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11543879812) (lf 3211649) (lf 11543879812) (lf 11543879812)) (node (lf 11142112670088564097038) (lf 1144006672784883740) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 123709085573321) (lf 950352988990685192) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 134149814779964) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 1116999920575774750) (lf 31337759301653) (lf 31337759301653)) (node (lf 1107989974220062870) (lf 7084369466302363254814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950553) (lf 1071979318001647654) (lf 16711950553) (lf 16711950553)) (node (lf 137455329968348) (lf 93469226237994) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 417827) (lf 927848738507571264) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 8265096200508301541416) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 8707655929791062081578) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 9371765728147973521432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769540) (lf 7822347331036307374138) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 1044925282899525668) (lf 7181262891) (lf 7181262891))) (node (node (lf 113259295359110) (lf 878307490654584856) (lf 113259295359110) (lf 113259295359110)) (node (lf 11879686313) (lf 864793387331960860) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 122606553497636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114389) (lf 6493920524759159963662) (lf 16712114389) (lf 16712114389))) (node (node (lf 972865490711134344) (lf 878301994438541356) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1531963) (lf 9371810767442782191646) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 1071972721200316458) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817057) (lf 1099005863165591656) (lf 8523817057) (lf 8523817057))) (node (node (lf 15369347237) (lf 954876381639639118) (lf 15369347237) (lf 15369347237)) (node (lf 1144019871287656606) (lf 7600896322462261133356) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258149) (lf 7674647250169005228040) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 855780690384846896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899151881) (lf 3260777) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577771) (lf 9150485864056349065240) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495254455284219972) (lf 8265069192104676802624) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1941733) (lf 936842190377320490) (lf 1941733) (lf 1941733))) (node (node (lf 3422773267) (lf 102265520603164) (lf 3422773267) (lf 3422773267)) (node (lf 102816619585683) (lf 1117002666804314140) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 127558315245672) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 8560054940210190172174) (lf 17114783927) (lf 17114783927))) (node (node (lf 1279072873654468628) (lf 1144008874291871788) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001528610987) (lf 6862963506918730334248) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 666609719791747080) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 90163980468260) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 1144037461594194016) (lf 1384489) (lf 1384489)) (node (lf 106115624206496) (lf 7822347323339725979692) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845)) (node (lf 3227961) (lf 1071954575231516722) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1071984262045827132) (lf 1335429)) (node (lf 57728185999369) (lf 7822131139562495524888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 765693309909024788) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 7449600049) (lf 1008893184392282140) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092016033906830) (lf 9371900865823608832078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040730801) (lf 104463000387640) (lf 16040730801) (lf 16040730801))) (node (node (lf 3691175943) (lf 878304192522305566) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407855638) (lf 9150341752166807830558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 950352990869733412) (lf 5973385241) (lf 5973385241)) (node (lf 8255266875) (lf 6494001592850987663380) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 954870335869190202) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 7600923341861002149928) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961569) (lf 8781289765007005958152) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424537) (lf 1044926379994841126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915957384) (lf 7379472332187444281368) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729796874249) (lf 9371954895824997842998) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 114359947853904) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301723147) (lf 107215269134371) (lf 5301723147) (lf 5301723147)) (node (lf 1450033) (lf 900814488306286620) (lf 1450033) (lf 1450033)) (node (lf 123159329751240) (lf 74773166489608) (lf 123159329751240) (lf 123159329751240)) (node (lf 9224480056519836713138) (lf 1062953975060201534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988180) (lf 878296496611885096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 9371765731446508404766) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711884953) (lf 116009885696042) (lf 16711884953) (lf 16711884953)) (node (lf 137455329968348) (lf 96767761154096) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 140200686117051) (lf 9371954888128416448552) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990887) (lf 7674593206973476683784) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 93462515351594) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 7822257240352062128152) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 8265096210403906191418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 792724803277946918) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288457225) (lf 954870333587488792) (lf 3288457225) (lf 3288457225)) (node (lf 1466419) (lf 1008908577555300380) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 9395920952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 936836692953399310) (lf 2023543) (lf 2023543))) (node (node (lf 1946378259) (lf 864785697394393132) (lf 1946378259) (lf 1946378259)) (node (lf 33539064487979) (lf 9371846796239801221150) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 122607358148656) (lf 2056413) (lf 2056413)) (node (lf 211114689232992) (lf 8560036937906308562980) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362592317) (lf 9371783753541599313964) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 1098953083654176776) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 1098975073886732336) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001325703) (lf 3195245) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577765) (lf 9150512885654113337368) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 9150539929242110165056) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 1098971776962953258) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509587) (lf 109962102112284) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443138213) (lf 1117005965339246620) (lf 16443138213) (lf 16443138213)) (node (lf 1777863) (lf 1004393985898496014) (lf 1777863) (lf 1777863)) (node (lf 8121131113) (lf 801718803024461838) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 7822194198753371848744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761941) (lf 792710509358350344) (lf 761941) (lf 761941)) (node (lf 3178761) (lf 1062939679261163556) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 711652306021744664) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 8781587002582412951560) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 107756703416376) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 8560172060188781084734) (lf 1335431)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 7822320307239519846454) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 855765302456598548) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 7449436199) (lf 819747494782369820) (lf 7449436199) (lf 7449436199)) (node (lf 663631) (lf 9150593983432754987092) (lf 663631) (lf 663631)) (node (lf 15638077617) (lf 129751768203320) (lf 15638077617) (lf 15638077617))) (node (node (lf 12282175639) (lf 927848736225869854) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 7084324430306089467934) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 116009483075620) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 1062930883168141332) (lf 2056379) (lf 2056379))) (node (node (lf 123708011454617) (lf 1116994973108994106) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341815) (lf 9371810772940340330536) (lf 4228341815) (lf 4228341815)) (node (lf 8302034753247350751392) (lf 87970057519112) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375389) (lf 1044926379994873894) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 9150359763266782461976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 7822284280641524072506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638012073) (lf 747687707492532260) (lf 15638012073) (lf 15638012073))) (node (node (lf 253967) (lf 734173610880778264) (lf 253967) (lf 253967)) (node (lf 4362477609) (lf 1116987273641295900) (lf 4362477609) (lf 4362477609)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 16712114419) (lf 1098986070614114372) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954929289) (lf 864783491727163427) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023593) (lf 8264979101420431556638) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 950363986388828202) (lf 1007709) (lf 1007709)) (node (lf 8523735103) (lf 127554087092280) (lf 8523735103) (lf 8523735103))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 7379517379178834346028) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 7010528434717234380808) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 1062942977796046890) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350181) (lf 7379562404179991855128) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 9371954898024021098554) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1062940780920668198) (lf 16846250155) (lf 16846250155))) (node (node (lf 149536802717704) (lf 1116999920173121560) (lf 149536802717704) (lf 149536802717704)) (node (lf 11289920815357227327522) (lf 927847081589604380) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002017000365523092) (lf 14966423612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 747675607227482126) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 900827139401121836) (lf 10671579283) (lf 10671579283)) (node (lf 94902964506261946789871642) (lf 9371873817837565493278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826971) (lf 116011227922488) (lf 1826971) (lf 1826971)) (node (lf 211114286383168) (lf 7674611236765148987428) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 100616656707719) (lf 1117009266760155220) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222010417) (lf 8265006130714777223212) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 1044909887320457224) (lf 16443580645) (lf 16443580645)) (node (lf 3227955) (lf 1044931877553012784) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 9371900836136794882072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 9372062987713613070400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 855780695619387440) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981044251920580612) (lf 116561319460892) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16376021156) (lf 1144030862041055260) (lf 16376021156) (lf 16376021156)) (node (lf 2023635) (lf 122605076414478) (lf 2023635) (lf 2023635)) (node (lf 113643491687329514818043960) (lf 855761998687174670) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026781) (lf 6863008542915004121128) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843421) (lf 855760904141651976) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 765703200144965670) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174537) (lf 837753097467166744) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 9371954890327439704108) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 738668413609869326) (lf 16577798375) (lf 16577798375)) (node (lf 3277117) (lf 130849266171960) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 7600815246673852039192) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 7822347328837284118582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 91270203670566) (lf 15638257865) (lf 15638257865))) (node (node (lf 9463480452) (lf 3441023) (lf 9463480452) (lf 9463480452)) (node (lf 4228177935) (lf 927833887449874460) (lf 4228177935) (lf 4228177935)) (node (lf 6510223433) (lf 76974941429768) (lf 6510223433) (lf 6510223433)) (node (lf 130857723101360) (lf 114358605185084) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12282224791) (lf 1008913529518686238) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 8264916051025648255006) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 950352991003951142) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 1062939682751217700) (lf 16846315707) (lf 16846315707))) (node (node (lf 123158188531870) (lf 900825489529700416) (lf 123158188531870) (lf 123158188531870)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 843877) (lf 6272631650169745866760) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 7674728331454972461094) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 7379517368183718068248) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455598217) (lf 7822320309438543102010) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 90169349177380) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 878296495538143256) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703017) (lf 954863182198259740) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 10738565203) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 1098992667683881040) (lf 16712114405) (lf 16712114405))) (node (node (lf 720660063086346376) (lf 927848736896958504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308769138242404392) (lf 7600923336363444011038) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 679963) (lf 1044951123436044330) (lf 679963) (lf 679963)) (node (lf 1148555360443547838) (lf 127554087092284) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 95119098552453) (lf 1117002666804314147) (lf 95119098552453) (lf 95119098552453)) (node (lf 864796144299327646) (lf 9150404810258172526636) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 792708305234821128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 9003074050948594499626) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672508964) (lf 9150449835259330035736) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7315529803) (lf 8265042170506912530496) (lf 7315529803) (lf 7315529803)) (node (lf 7315693613) (lf 93467884060714) (lf 7315693613) (lf 7315693613))) (node (node (lf 1225023082331226120) (lf 94568939094044) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12282388627) (lf 1144019866924613660) (lf 12282388627) (lf 12282388627)) (node (lf 729111) (lf 116011631214660) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 8781397854696597929998) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 1008900885470511148) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 9150593953745941037086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 130856849883196) (lf 2056395) (lf 2056395)) (node (lf 3227907) (lf 7674638258362913259556) (lf 3227907) (lf 3227907))) (node (node (lf 1035927981128999074) (lf 1117015860944044067) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 11806208975238779568176) (lf 7822320301741961707564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 7674701293364533772296) (lf 15906676933) (lf 15906676933)) (node (lf 3473719) (lf 7674728336952530599984) (lf 3473719) (lf 3473719)))) (node (node (node (lf 900812294652502150) (lf 3228021) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288686631) (lf 756691601501437980) (lf 3288686631) (lf 3288686631)) (node (lf 114912858267791) (lf 8265096218100487585864) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 1062946278478807088) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408773) (lf 136352529055772) (lf 14295408773) (lf 14295408773)) (node (lf 16375906452) (lf 6346436652957855711262) (lf 16375906452) (lf 16375906452)) (node (lf 2023623) (lf 1071979316391034894) (lf 2023623) (lf 2023623)) (node (lf 136905708437720) (lf 936826793187835918) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 105014166282391) (lf 1116999922186387510) (lf 105014166282391) (lf 105014166282391)) (node (lf 1423172670715281436) (lf 9150404808059149271080) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1040479) (lf 1062926487001071624) (lf 1040479) (lf 1040479)) (node (lf 3522833) (lf 792724797909237798) (lf 3522833) (lf 3522833))) (node (node (lf 26940786647049) (lf 1008889885857382424) (lf 26940786647049) (lf 26940786647049)) (node (lf 6778691653) (lf 7600896327959819272246) (lf 6778691653) (lf 6778691653)) (node (lf 16040911047) (lf 78074721271822) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 1062953972912341052) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1044949469739221052) (lf 1106053)) (node (lf 31339370061833) (lf 6862900447727854010392) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026930679425286276) (lf 7379562420672666271798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1062927586781134862) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 3288653839) (lf 900806791724777500) (lf 3288653839) (lf 3288653839)) (node (lf 8191291231262545068174) (lf 9372062992111659581512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960177) (lf 1044932979480920114) (lf 16040960177) (lf 16040960177))) (node (node (lf 3691192343) (lf 819744752982736926) (lf 3691192343) (lf 3691192343)) (node (lf 34638307680295) (lf 7600815249972386922526) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 14966587448) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 7674701296663068655630) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843104918) (lf 900827140340645946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956091) (lf 9150422822457658785832) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826975) (lf 639585917903945736) (lf 1826975) (lf 1826975)) (node (lf 3293461) (lf 8560090982201348735014) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957412) (lf 6715389545532692463640) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874309) (lf 9150539923744552026166) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 10738565180) (lf 16712016101) (lf 16712016101))) (node (node (lf 1171471) (lf 3244417) (lf 1171471) (lf 1171471)) (node (lf 11142328850567661961254) (lf 819749693805658140) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14027448521) (lf 1004396184519131144) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 882809989965054014) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 1144003926154002462) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 7822239229252087496734) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272217) (lf 950356289807319082) (lf 15101272217) (lf 15101272217)) (node (lf 16779215084) (lf 93469226270762) (lf 16779215084) (lf 16779215084))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 9150539916047970631720) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 6494001586253917896712) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 9002803834970951778346) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 7084387477402337886232) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 8265069188806141919290) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 1062939681409040420) (lf 16040960235) (lf 16040960235))) (node (node (lf 113260302033034) (lf 900827138058944536) (lf 113260302033034) (lf 113260302033034)) (node (lf 12953460909) (lf 900822184887795740) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 116009886384170) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 666610814203101198) (lf 16443547861) (lf 16443547861))) (node (node (lf 972865490711117960) (lf 837764099630121004) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638710399027) (lf 7822320294045380313118) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827037) (lf 1071979318270083114) (lf 1827037) (lf 1827037)) (node (lf 8523817025) (lf 6494001601647080685604) (lf 8523817025) (lf 8523817025))) (node (node (lf 8412490009117514285188) (lf 954876383787122766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 7822257251347178405932) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852630117) (lf 74770817679368) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 882802288551723056) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899282953) (lf 3309929) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 9371846792941266337816) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254456089575498) (lf 9150512907644345892928) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 1941677) (lf 1044928581434409002) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 107214866432028) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 1144024264971190300) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 130856850129006) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 792711603501269006) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606868) (lf 1144021519279570988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 855786745484361882) (lf 7084324435803647606824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 87970326577160) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 855774093315112996) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 1144037463741677664) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953452704) (lf 8265069181109560524844) (lf 12953452704) (lf 12953452704)) (node (lf 1892455) (lf 8781532959386884407304) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8560145031993947045938) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1071986461069115452) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 8264852997332330070040) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302198343) (lf 9150449851752004452406) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 792714907673296916) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 7449485327) (lf 1116979577059786780) (lf 7449485327) (lf 7449485327)) (node (lf 1712209) (lf 9150593980134220103758) (lf 1712209) (lf 1712209)) (node (lf 15906709713) (lf 107761535320120) (lf 15906709713) (lf 15906709713))) (node (node (lf 10268893331) (lf 864780749256523806) (lf 10268893331) (lf 10268893331)) (node (lf 93696104703966975552176150) (lf 9371702681051725103134) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 1004396186398179364) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 747678906030800916) (lf 2089211) (lf 2089211))) (node (node (lf 106113677910169) (lf 1008908582051905594) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 7822284270745919422504) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 7674512142180183867400) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473689) (lf 855775192826740774) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915941000) (lf 7600833261072361553944) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99135754527527676485877828) (lf 9372062982216054931510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 127554087387240) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497671) (lf 113262784528419) (lf 2080497671) (lf 2080497671)) (node (lf 3288703017) (lf 927836086473162780) (lf 3288703017) (lf 3288703017)) (node (lf 696403) (lf 116007604027400) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 1098982772079231038) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 819747502097350696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 7084387480700872769566) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150593986187708924056) (lf 122606955462698) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16376496348) (lf 855780696961564720) (lf 16376496348) (lf 16376496348))) (node (node (lf 1351717) (lf 1116998271643877440) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 9372062974519473537064) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 855777391849996330) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 8264979098121896673304) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 9150539925943575281722) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 91268860805158) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435940873) (lf 1008895936929988632) (lf 5435940873) (lf 5435940873)) (node (lf 32439284424723) (lf 1116994970222805020) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117540287063797563540) (lf 14161117240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523817079) (lf 1071944681774759950) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378251) (lf 864785690951942188) (lf 1946378251) (lf 1946378251)) (node (lf 33539064487963) (lf 7822347315643144585246) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810587) (lf 950363986791481392) (lf 1810587) (lf 1810587)) (node (lf 211114689232960) (lf 6494019616045590200356) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 56628540153895) (lf 1144027568137027662) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356228145) (lf 7379562415175108132908) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 855758700152324104) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 855780690384879664) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110511187370119) (lf 3244397) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577741) (lf 9371873814539030609944) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 9371900858127027437632) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438291535) (lf 801737500090843184) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190542357) (lf 109964249595932) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443138197) (lf 1144027563506122780) (lf 16443138197) (lf 16443138197)) (node (lf 2023641) (lf 950352989393338382) (lf 2023641) (lf 2023641)) (node (lf 8121131065) (lf 7010564466812788293646) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960965571011592206) (lf 900827140072210486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126002723126591642) (lf 8264916056523206393896) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 801717708613107720) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 1071946878650122276) (lf 3227913) (lf 3227913))) (node (node (lf 31339370061863) (lf 756688302966538264) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 9150539918246993887276) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 9002947931467330224136) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 114354578489400) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 8560226103384309628990) (lf 1597575)) (node (lf 97318121824393) (lf 6862945483724127797272) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 8265042165009354391606) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757367775272) (lf 882786900220870676) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 4228210703) (lf 837761893560287260) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412361) (lf 9371954912317672259668) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857723298000) (lf 134149814779960) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10671546515) (lf 954852741804097566) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 7379472335485979164702) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 122606552842276) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 765702107344224292) (lf 17114816755) (lf 17114816755))) (node (node (lf 105563922088088) (lf 1116999922454822970) (lf 105563922088088) (lf 105563922088088)) (node (lf 34638576148511) (lf 7822320299542938452008) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764448) (lf 882793497022201864) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 1062940778772791334) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 9371720692151699734552) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 8265006138411358617658) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 765702106002047012) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301854223) (lf 878288798956634136) (lf 5301854223) (lf 5301854223)) (node (lf 401449) (lf 1144008871808172060) (lf 401449) (lf 401449)) (node (lf 1728707) (lf 1071979315988381704) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 1044949472155336784) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 864783498371137576) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023577) (lf 9150422816960100646942) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 1004407181917274154) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 129753110380600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348921001831055364) (lf 927851487487967304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200551866551) (lf 7600878308063751618604) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 1071950177185005610) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 7600923333064909127704) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 9372062984415078187066) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 1071947980175425574) (lf 15772246187) (lf 15772246187))) (node (node (lf 149538950201352) (lf 1144021517937393688) (lf 149538950201352) (lf 149538950201352)) (node (lf 11289920813158002606098) (lf 954868679756480540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778329) (lf 116011228561470) (lf 778329) (lf 778329)) (node (lf 16712130803) (lf 747675607495917582) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579275) (lf 927848737165393964) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 8265096195010743402526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728715) (lf 130856849883192) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 8560054952304818077732) (lf 3162371) (lf 3162371))) (node (node (lf 127005875314855) (lf 1117009268907638868) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575929) (lf 9150449846254446313516) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 1062924286098374664) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 1062946276330930224) (lf 3359031) (lf 3359031)))) (node (node (node (lf 756688309476966532) (lf 3482023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062946280693907596) (lf 9150593950447406153752) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929432590) (lf 7822347338732888768584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 882802293383659568) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268876947) (lf 123156241842204) (lf 10268876947) (lf 10268876947)) (node (lf 16376021140) (lf 1117015860944044060) (lf 16376021140) (lf 16376021140)) (node (lf 1728663) (lf 1004407180038225934) (lf 1728663) (lf 1728663)) (node (lf 136905775554793) (lf 1071934784022183950) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572064459407374) (lf 1008906383028650038) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064438813) (lf 7084369471799921393704) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810645) (lf 882782501905924104) (lf 1810645) (lf 1810645)) (node (lf 3408145) (lf 7010528451209908797478) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999399) (lf 864774695634042904) (lf 57728185999399) (lf 57728185999399)) (node (lf 5704851525) (lf 9372062976718496792620) (lf 5704851525) (lf 5704851525)) (node (lf 15638257863) (lf 747675612864626702) (lf 15638257863) (lf 15638257863)) (node (lf 3326269) (lf 936856480001851448) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 7822176175558769311768) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 8265069186607118663734) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 93469226926122) (lf 15638257833) (lf 15638257833))) (node (node (lf 94567463469188) (lf 3473791) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600039) (lf 954855485616750620) (lf 7449600039) (lf 7449600039)) (node (lf 663625) (lf 116007873085448) (lf 663625) (lf 663625)) (node (lf 130857454665904) (lf 127552744915004) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12282159239) (lf 1116979577059827742) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161190) (lf 9150359766565317345310) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 1004396186532397094) (lf 16711885013) (lf 16711885013)) (node (lf 16846250171) (lf 792724804620124198) (lf 16846250171) (lf 16846250171))) (node (node (lf 123158188531864) (lf 900827140743299136) (lf 123158188531864) (lf 123158188531864)) (node (lf 69823216705567) (lf 7822347321140702724136) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 6493992579054663139336) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 792726996932493354) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 7600878297068635340824) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 8265042167208377647162) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 90169349210148) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 878301993096364056) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477613) (lf 1008906378532012060) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 14161281164) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114389) (lf 1062977064804384872) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969714099905612644488) (lf 1008913530189774888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11511308769138242404376) (lf 7822284265248361283614) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1007691) (lf 1044957720505810986) (lf 1007691) (lf 1007691)) (node (lf 1148555359906676926) (lf 129753110380604) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11342749829) (lf 1117002666804314179) (lf 11342749829) (lf 11342749829)) (node (lf 1144019871287689398) (lf 9371765739143089799212) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7315726437) (lf 7231916385199915925512) (lf 7315726437) (lf 7315726437)) (node (lf 3457321) (lf 801737494722134064) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410602) (lf 9371810764144247308312) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7315529797) (lf 9150485886046581620800) (lf 7315529797) (lf 7315529797)) (node (lf 1639370194860933164) (lf 93467884093482) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 149538950479880) (lf 107213926793244) (lf 149538950479880) (lf 149538950479880)) (node (lf 16308953267) (lf 927851479636181020) (lf 16308953267) (lf 16308953267)) (node (lf 680007) (lf 116012436521040) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 765690005736996878) (lf 17114783987) (lf 17114783987))) (node (node (lf 837756402512576650) (lf 1008913530458210348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 9371954882630858309662) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 1071984269629177960) (lf 1663131) (lf 1663131)) (node (lf 3252619) (lf 8560081973902582349860) (lf 3252619) (lf 3252619))) (node (node (lf 1035920284480454790) (lf 1117015863829921888) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691323553) (lf 8265042159511796252716) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676901) (lf 8560145008904202862600) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 9003074054247129382960) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900812294652502148) (lf 3277173) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228259883) (lf 774706000279355420) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967695) (lf 9150539933640156676168) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 1071953477733564464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 139651063988252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 6715371534432717832222) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 950352989795991572) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933528) (lf 1044913185855340558) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282383) (lf 1144014371850010678) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9371765736944066543656) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 1071933686255829000) (lf 778271) (lf 778271)) (node (lf 3178773) (lf 7010555472807673069606) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128485) (lf 1116976278524887064) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704818693) (lf 7822257256844736544822) (lf 5704818693) (lf 5704818693)) (node (lf 16040911015) (lf 78074721304590) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1071961172301299772) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37be1488ddc9b1f06cc84681b10b9637bc6c78dea9b3341c483e8d98a16713b427790608feb21d43fa487f81ce06b40228da305d21a8c3548def0b9e21fc84650b18e1e1ca2857c1a10b8a1bcc0d9833d0f5e224c3f150ad835a0c4c0ee50ab8ae61342854c2631af1429e0488240a14b15dc394508fa11e0302851c00701812036426880ca14317d42de487f8f6621d443f86b0a13f0fac2608400a13b06b42d585b103c6004c17450999bda0a646ee4881835a2204848c0110032078c2d682e8910306b484881e30026015c1748d8b0b620a0444050918b5617fc1228ded050636da6c7c5db008a368c012802f0056378c6c783ef0996102a846c1a10b9e06ca829c63d0cbd37163d888830fe60dea440c2451b6d1f0e02e81e08ecf010482940458f8606ec02246fb8ece22020c1c6fb09de1c0a022cdd3212237148468ddd062642440c18db7008a37040d39098a11b060c6db804504fe37026e2c0451b8237241ea81831b6e37141a6827f1bba1f0c0e081bf212208540c18db7211a01146e081a705060a046f68d8b0bfe015c0f1831b213a1a848468949212217fc3e181c1042a37a46e481a70c8e16f43798bcb0d6e1bea84ec3a912a2415c84dc15d02b6008a84cc283050237b46c585ff212f015c0f150918306011482e47578eae00120c1c183212e36b43e18215212201140d382410c9a194c34d5097830642440228dc1034e09043299095851237b2849c057048216ac0f1509183761f0a847c17f1b31423612380451b82069c6e9824b04b235e46db8deb01161792845c5e90c21422632a8562a10b147426850818116028a3e8c8910fa11dae3b5879290d718f42f4865f0b4221ac448885c8e4f1c9c2a6872ea0f3017428150758dde1ac2405c80b1b6b21d443f47c39af200ec6da82670f8541ae1f7840a9b6b01140d381c70bb2177c3504cb580ae077a659cded1b160244818487383b6077400885ab04891f4e2fc8de88f8736dc0228dc120ba0a043e180571b151f0e6db80451b82069c82e828303be17fc6f647b98ece21ca241c8910f7101661f88059090617f420e46498c92192c2b1475f8422069c3ad81c70b461694840475b800e00240ef85ab0481011683c80450422069c3ad80090022071c2d181de8eb735e43acc03b013917963268240889f038c1694045a0f236b4022844f1b6e069c6ee829f053a41aa227c0451bba0a446d640458bca37bc6da8dd31bd601146db82530c7e36b40d187591b1e37241768dc501c60c041a682d30faa1d7c3e19075046901162f28def0bc636b43ac90791b92069c84281c703ca087c1768de91b8a0c040228183811635e2022cd8f1b8a038c0d18cb3196a090411e85b30cae194c1a283631bda0b4c3e9875b0f76113c15080451b16008c07484ff030612140654db59ba636b483c8dc9034e1a443438de91b6a37b40fb86f3211236dc326824101220a846c550898bca37bc6d681a30eb2363c6e482ed1b8a038c180834d05a60cf43e888910fc117966d69079034e17946f4821f0bb2071c842c03b1af117966e486f10b8207dc2f590850c21010e1f780430bca101a843c3ef0086179420450859b921bc42e087591b1e218c3ad887b0d6612f42608de30f0f0fbc02185e508151d8e3b187868eb341e40d3803f0eb237ac2ef81c7043e0bac1788de91b8a37bc2e090848eb300fc83c8dc9034e35e417582f11ba637146f781a50d4a171c84281c70b4616942ec8de90de21ac443c87590f721f448418dad210e0b541a2834d1b6e022c121508785fe0772841c1a503ee0c0484150858d4a06946e481e50422087c6d68de906021bc435888790eb21ee43e89083889e000c16b508183be41fe0088240a0fb05fc0cb507b8aee134283cc26b1af141de0d380430bca071a83acd7904d60204839c03b013d41c61ef8d98a0df21bc44187b0a0db195c04b8242a0d7362c6f690698122419e3298240a0cb1dd46f0c8990f4137362ee87248193139c3d2888b107d031e0638011019136e619a832b066e28526dacdd307ae37226c6c6f30dda37326c4c6790b79360e6c48d831b1a0a5c6dc4d8385460a646c14d899b6a362414d8de0a0c717fc3238680a0c316042c8873b0aba121282fc877103141766d68dc104fa36da82dc581096a146c2814da583e6079c6d246ab8b0640e21b0c08b04c6026a04cc6ab035a0c5c174835f06c2026282cc6550481415e1b7871f8e3e1c742de5027a04e06340ab8022a0ab0f5419d444f8bd6074a224c44f09da1122829c3ef0996178420546518ca2193c2b150518a56050a0a2c52b0289413e4288619912a20d230bc6190b3a185a826c56f098a412e0b29049906e411e4458798a08b15ac0b2858b20871e5c44a8850a083114c231503f88ae123281ec7130b791da63b4882ea07706545425039882a122a81bc71b0e7d40d638a872ca067369c6dd81f71b8540c63298244a05f15fc28c8105066e05d4098902d8f4222643c4502b8dca0f0a1b4c52d0289051e3d48859114104f60a384f102790d9e1b4856106cd40a631f865ea04f045c0aa818ca04b40945668373156540961ba83791791408e2bf814b0a61198e33186690b7940860ac8186a03f01d422545318716407226bc4af09ae14c4263501d821605c280dc5690942118a046c089011a158a80cc1a10369) (ReplayFast.packedGroup 6 0x2dbc29185270a362da45098b6d2297041c1989143895e15bc077812d0f16225441a914187ee1312496c4f109de01fc5b891450e8a44645b9492ba28645045b983b30b0e24ac496870f0e7a1cfc28086df030e43a42a791498cca451e3648724a287161c8a1914580fe2dc43a58b66a283161c8a09143a0ce2dba8a0c07f0e8a2dc289ac07f16e21d1c5b350fb8b0e0ee481050c781f61342827c4b90ac540f636e86fc80ff413c5b9857d218e1b0481e807f16de149437e86dd16c62a4c0c98afd02960e9480e87a11132213c36b86db030644d4509892b125a43ec89fc627226616f203fc6c1030644d4509892b125a18c4313861b16d201fc89ed1330b7a1c44394511789c604aa863d117218d44ee3d088990f2a059289cc0650255445e89a8a130d8224ac49681830c62189c30d8b6900fe44cc2de86d70e221bf4392851f0d1e2db4201911707ee3d0a899c6610e261c9203fc5130aee01fc5b64d998b0e44ca0aac587075e0554027818a82ab161c1d790e11b32055401151378a1e128c2c551358d8214b437e86d7030617d43608183125624b431385bd0cc21c9a899c3ab2041371625a8dc4a15712d485547ab900e1eaa81ecb670d82060c8278b73125624b43a48b6f0aea160429286270c36164c37e868f0dae40f439251318ac21ca2897c88b0fb544b6429912b91161e32894c6db224f1b5c2de51258b26123c25484ab16d62da422980b7081e11ca891c57522431c54394511f8a2e01942078c9d026244762738789113220f243ec88310f9446e33d8484a23316141d981870ac21cf2871c57902a6162c4278899020a0e6c8715117893a18c45b450e5a1ca1e8288ac7190e2e16f2889c4b90e2e1ab2888c29b1fb1443e2c2871b07721d0a886c4b509a1442e08590c2a213200c3d48172899b12d4266504f8d821b6482786fca20f05441ba8166a09f1414296851f0a4a14a48275105a0fa1e2a6f4c14b020a37a40b85103a05a04b2880c1052185413e5b78b6d16d2284c03fc5790ace12bc54980ef093a0fdc262904f1b4501f603e800700fd43fe38790fd8aea1ca284ac627212943ee2b2857516de12846d150f98c0e1c02875c6d90b0a1ad435e870f21d543be1d990eea1ef03bc84cc4af213143d616d8366a1e71b64878c58521df1c3c39e50ed85b60daa875c73b21d319cc33b85bca1cf14b40a050e59132213a871c7a102e143862c383af21bf04740c350918a5a424286ec5870322419a865c581219542de28684af216d436e42b88591005436607582f2a1af1b7486ac5290c621c0244bc899112d434e250858aa1a31b7408e90cf85b60c82866c3b5023a4082865c51f0ae6165a864c3b71965431e5b790a98b0242a2862c4150899430e2bf838502a605c2860c0651acd42fe21b90bd906a42ee44a8814a173222c41b50b7898e04b485ac835112a1e2a857c71b0db216141d6873ca15b20d444a87a2a15314948335099898e20dc445879902cd425e2f9873aa12b1b642c2861b0b7a1c64339873aa12304540a0508f8b0a1c3c36c908d8e7619dc33986fd20ff1ad435e85bc8f5321643d4507d912a1e5a833c5750b2d41763d088990ff537be08a86e5064137b61958f329bd7052c8118de982ce37263d088990f2937162bb851f09a1370636c8db78d8a36b628f86fc9b47144c2c54d9982ae061a0dac02f0369363e19b85190261363604590669b17180c300850299671c6c440c6e50e791f4e2e086ed0c211f0e0d486030f8516d62da85ab00a6077a3d8c03901450f3e3e887ac84ff1ec4441886f0cbd020613f808120ba1f4c6c5827f1b5a0f3c0408dc1035a024481890948fa709fc6d68081050e370213fc3cf0102370413f8ddd0626220231fc00701390a2e326808b04d2090a13fc0811b820a2c13f8db685170f3c0408dc1035a0a341458cb2879f37240228da3010237041a2863f1bba0f3c6e982551b8a1f4a43fc5f9212d1f4e6e480451b4602046e081fb1b1d18fe1a2835f1b9201146d18dd3010237046db824907aa07ec31f4081810235e23e0c6f30c21190e04a8562814b06b48484081810202860508009014918fe6e28d8e879714b40a1426f8bfe194c83f81e2846b193411f40838a02050a040c081215236da040c2471ba637240228da3010236b40f48d8f0f5e224c3f1864302460a546f683d706861bcc3458de8810337240228da31ba606b40408083040637a42fc9071215a362c14b8ddc8107190c09182471b1e1ebc44987e3079606b483e81dd00ae17fc11a4081848e020c2ff8081046b37b414d8d8a8107190c0918dd303ca091c0228da31b1e1ebc44987e307961eb444887c1043237a40d681a103c6004c02b8d8b01061f4c1a282350c7e09bc6f547d3808a06b417486a905fa363443f43cb9b920bfc189833b07963772321c1ad1b3236b46f790711bd2015c3e990a91b6e091c6e480451b46374c04081e305fe0c4c6ee83cb215d020602b907d0fa6363c3d688910f8216b40eb85ff1bda190c14c8ddd010200648474081835a01146d181a105d20d1411a8081211d41f60d681df03b617fc1899098a0e317e410c8cb48fa737240d680451b46079410187d303bd37be6cc8dad215236dc6c58297053637746f685ff058a42b2137c26f1af1363e0228da30342363a6ccd0a91b6e37bc6cc82931b15)) (q (ReplayFast.packedGroup 6 0x11b45eb4b658b0a1b6439e446d8e2a05641dc836b035a0c7c5d982cd00fe1444236832f0da228ac08388350f1222643eb81cb061d20d6096813101d603bc0348bd3179e1aae25a85770d96421218fc6e5063e443a236c3b90b0a1c540ac836d02220634048836b035a01fc5d99093065e01fc16582b703963dea172c71516ca2d9c5fb8b2102b20b941da90ec85cb2f6403f8bf505ca28dc0ac856b0e2a2efc41a836b06da0b3411881070a260ccc2bc82b50712072c18487d70fb622644458789109e1f2c0988da3054a0a9c034848f014e19ac2368be30d562faa41acbd905ca28dc03f8333177e1b040ac85870e2a0dfc5b781cb02fe041c289856b0af225944b387270e52199433085490aee2fc425780ef025a1e243c5878d1132225444587d7106a214c1888309098a368c36682cd07ee123c24986ad17c62fac6c4903896df01fc5df81cb17b20ad451b833312ca431c1658b6ea18f046c0ed8f2085cb05644b287150222431c1da91710dba0dac1b6832505ca45ca863c07f17b20ad403f8bd9218e2efa5b3cb6516ce44d43a48b1ca0f71afc83d5135a2c644d48ba874917e545d638a815906da0dac0d6917105ca45cc08e86dd064945ce04880570eb632d42d78022a2c70ed489ac7492269457e44c87890d821ca42bb8bed228b14348a9513580fe2eec15a90c7864e0b2c834c0a11ce1360625a8577218d2d9e5b2871500fe2c545eb815916ce41a41b58d8114560cb4861c2db1765360638a815906da0dac2c3894d12a204440c680911b021b74172832500ae1d6c0114d818e2a05641b6858702220634048894d1766424c03f82cb07463602834c07f076a2ecc1968a2b1b8b14b43608dc4a0673e0410690329b8b25344a88b738e4e1bf4332866122512d9e5ea81590e2a2d9c1b68b7322e2024408e86dd129a09042d58cb506492db636a83a303962db25b9cb73176536060e582b71efd2dce0508b7187463a325b3c07f06fe0ed45d986d503962db45b38a2a96df161c0c28f1f00ae076a5b6c1070a260c443eb88990f1204b407580ef17a62da63608dc496cf01fc1da8bb30396161c4a6852d02220b2c05082b71c9a33246c581dc905f15f43ef87db10b2222c417889d08ea14fc39b4b6596ca2f643a58bf496cb1d1c5094afd83960c42549c4a70d551f3643b87cc94271d145ea458da05a05c203fc58d00fe2dcc8ad8a9316d2284c5b3858d00fe2dcc3728b6f0b021c3c5b2873d0a360eec5b690c315f92da65b7852716cb163403f8b730dca2dbc2c085750e1e164c39d86850e550c7e38d83b702b245c4834836c80ff2dbc6c0807f16e215f489a819503262a4c5098afd0a3204140a5914516ca0e7c0b887a111321e242ba8b6316d2019409580ef063e457a8a2cb6f1b0244d4549819315fa052c0ca8a13020a01fc5b885190aea1c545b1914516d20194095915d8ae2411e3c6904702c92dbe5b7915d22c545c62c3811d02b206328b6c5770e59450607c80229b0345041f1858d22820ebc57e916d0b0202d4833857516c6149c2cc8b6900fa284c2548065018e360218fc51b16d90c7618e8501063d45be2b780ef020a42da8b6d14122ba2dba8b5c6e521e145962a6854f06d5457e07580ef16da134625a86cb09a143362c390cca187041403f8b71066e14642b780ef025a42dc3c486af11321e84861912316c945065b3807f16e24594509833722c645042918b6900fa01946c951418b02457c2cb4837895e15bc07791070f32222c41b9140a2d31604892516788fe031a8b2d1630b02457c892516396ce01fc5b8874b16dd457e8af8b66a1bf153c2a390dea2c30edc867515f80fe2dc43a5857516dd45762c6807f16e21d145b9915b8b0a1c3c37283b10e791fbe44a87eea2af12bc1fb84c2a29b22643eb51258a4e165a877c899107a139a5b5c6df0dc616f25b1c5810956148c2c94805900e2012495c89f105b21dc416458d96c62a4c495912500fe2dc45b584eb09de14148778afd0afe052c085914d16de163429185270a362da45098b6d00ca0cc42b780ef216e04c43578789113244843d08b65072e4072877c07f16e2064c5b7874521de2dca5b5cb6b15fa45345b78195142601fc5b883310a3245345b785810216052c2bf85750b26455c03f8b7106621464085857f074a40743d084ab11322da43c4915980ca04c28abcb730e1e4514096878911321e848a7c3a1203945160778b6d214b1b2c8524b6b80fe2dc42c3819316de15e4288856b0e8a2dcc38783b30e7e19ac33d8b6b093602e42c5884f1132209c2298474a24b44945b1807f16e22d9c195874b16de148c2938b6900fa284c16582b900ca36ea892cb6300fe2dc45b38a93228a2bf481187a710ee20b43a58b6f0b0215fc2ba9124a28b2d8c03f8b7116ce0cac4958587228a2dbc0c88a130aea164c25580a116d201f40328d7092572a4c5b1807f16e224ac57e857f0296042c8a7850522ae2dbc293851b14262db419880ef0ade04b485b87890d5e22643d08575203a44841cb8b64a2af141427784eb029615ac2bf807f16e21d145b9870f0e761cf433d837f16d640748aac7a11132213c249858aa2a703bc096514fa29e2dbc8a8c58120cd453e549914d8ad601fc5b88511029615fc496c3a1203a1e8444c884f21a524ae549807f16e22d8c4958505125a) (q (ReplayFast.packedGroup 6 0x138c23851cf8c0e1bd28e6c60d00ce0fdc21b51c98a423602440c587077622028e3d1811025432606d820701ad371625784c494272f5c8bf8a1289b7114c233413389b615d4861807f1b8a43248e5813309b615d42c0816d0e2a2d8c8da84ef0a36472415a87290e561abc35d86c9238e473439d86830d0e3f24306895512a643a28e6ca3722de2fc28e4c4db026605b42ba90c9236a01fc6e291c923970cd41998a34a393136c28d8575219204cc6e287150e521abc3a391c7946a45bc5f751c58ade470e07790b6a193136c2ba90c32191470603380dea37741f43fe51898c8e2daa864c4db0a4e15d42c085932376123c0998dc509b615d42bf807f16c612a48648be117d20b0405b840f08a646248b950c98142136c2ba8b63026637142c0816d00fe0b048648bdb016e0b2c0638dfaa1930b0403391bd11321e8481190c9016e46fe8b180dd102e222c3bc50c997d643245db51bd80ce1dd406f51bb8266371426d807f072615d42c08593029615fc254874723732fa48dbc2c1016e05cc8c1d06522e5442616080b722120f726e2c4db0aea04cc38a807f1b8a1e448618bd68f2328ac082814b0afe05b428c919b0f121e4444c88590f4222340b8837f14560ce428c85750b0246d4277873d23062f628dac581032e165a6e2c4db0aea430c6e251a9891e15fc5b184a9179e2f4403380b7081e114c06b918988e6457e8c087749b8b2f5c03f813316ca136a5b7c57102c92d9629385750b02164c247857f16c612a42c68bcf17a2204c05b840f08a622648c4458d96c612a45e7916317a1136e099871500fe136c6e291a90b1a28cc199810516ca457c3d04b65829615fc811817117760e4c8d08bf48b1b46a426d858d0a0e144c5b28a308b1b136c6e2858d23421d244b286c105b60bd417b803f038e177c393458d80fe04cc26d8dc5235205b40cd87150d821d242c691b50b0a1b6439d91a70a3e2ee44ad895916dd46d65f88b658aee430a2c6c1331b8a46a43a4814b09b601fc360816d033615fc38a91b50b0a1b645b2873b06fe469c294858d064e14c408587a111321e248a988bb117a2dbe15a81cb16dd16362bf8bb5144e01a419981050b1a04c28dac14b0afe28dc5df8333020a03bc8818530a353136c29691a912ba257c8d9c6c116e542662b79098a36314b437e51a989b646a46e251af8dba46b636086fca357069c17a51a98a5a1b043a486fd0db2259c4b28b72a34f1b6437e519d92b6256487551958aee0fdc5e94dc5929a2f5426d813300fe1b0486187270aee2f4c2838dc51456465419681831766174c16d892d85ea467417b44db80fe04cc0a5892d09b62fcc19a857f0e8e2fd42c290c917760e3c0e585310da2042c5b3c7a5225e0c423b0c005109a1d823edc3b716cd136e8d3856b026624b40a5857f0e2a01fc8d48bf70b0a43245de83270a620e2c08587a10f4a2264445884f0fb6072c18886cd09b61cec2c5867b09262fa28d4c749125936063658d80a34f1d2c49651a58d061c9a8d1c063026140762bf83a5203946862c290c8925b2f544968bd6a33f12bc07584c6a32f02842508e2c925b04cc8cb85110ad6052c18f857f219224b45d9519d807e071a8cdc105067220d28ccc6cd0da2140c08a8bb2a32f161418f514f8afe453a88dc415223546562bb8bd30ad6052c08280ef208e20d2172c8950f2e0592099c2e50aea430c09951938ae2037c0b5918da0fa1dda099c2e502662c7c58a85750b0201fc8c78197231a16628c8c6af0e51463e58f8b150b0201fc2938593231b0b042478b6309522c5c58c806722c6206c06f877d900e1df2099c575218604ca8c5d12b0ef146264138472a30322644134fc5859646047e250c38e2a1b0439441338266056403f90c3066a0c9c5de83b5230d430e8bf90c30265461e38a90eca18715d403f82c10596430a8c0c39107122efa861cb63196701fc03e8dbb0c97018c0338a2c8bcb06ac2f241338b0232cc5eb85750a4a25344a881590e2a1b043258724825304cc26e81288c971bf40c184f50db61b5c2e985630c9616f2659c1590aea160438a807f22fe28ac28c83392302430c5ec873d0e7e32cc277850109ea19ac5d98593031a158c083848f08fe029c228883517a21e4c2bd8475100e20c28c2c3a315f9430e8c0917f14560ce428c81590e2a0dac8c1888d10b21e4441a81072185460e36785750e521abc5b186f50c1a2f3a8c0d17f14560ce428c837f07720ed45ec8bb30d9e041c0e583110fae22643c48834a2ff15d4892c581032244928bec107039644d4188914d0ff545ee2a1853502cd45e689587fea0f712d483d5177893615ac2bc845322e61dd43bd889910ee209c42a847309b2162a8bac4dd09b60c428b9c49501b5458e306851500ce103c24c8434a26b0ad41c483dca18f1d1c5fa508d8e9642163a48bf69bdf13c428086fc88db1b6c30d86f8863f1d145ec42e585ca161418f8b15163a11b40cd90c916222c5403f89051206161438a82b503961d2c58f86d90e762dbe87586770e4e07743438f1e96cf0b6c6f7446d920a240c2c287150e962c7c36c852d21190c7e38a83b902b20dac1b681ad063e11b45b7807f16ce2eea5b7c46d0e2a0ee40ac836b035a0c7c1b6874b00fe1c545b28bbd16cf0c9c2c2838903963e2c137903688db1c541dc8b6517aa) (ReplayFast.packedGroup 6 0x2eea41ec0bf0266182c8d7807f056a0efc7e247d7979a2f24656857d0b0215d42c9814b072612a48db8bc48f7b1ef419387490fad1ef63de87a08faf46bc5df47bd870620f41ba856b0af20ad442b83dc8f431d245e6460b817e04cc03f87a109d613bc3de870f0e7a0dfc30585230a5614748e587d7239615ac3a58a3517962fbc1ba80ef056a441c403d1bb07b9182e03f8133017e1e843de860b207232cc03f47938cf628a45e18bc7178a01a4077840f025212441fb87930862201c40d50398e1e13bc275873b0cf619ac28285270a422f7c5f98bed17ce18342bd840f0922114c1fb8471238e10ba3dec7bd0a462db23cfc8070f3d1ef63de908d208a40e428d91cb1b021d1c51a8be1129a2fba6c0ca3717c62fc44a6c06910d715bc07788278252441488347bd8a4e2db23d0c0bf026601fc3de91cb1b023c7c830870f0f421f5e5e4902517e605443eb888110d51e86830870f239615e43a58a351796144c0a88375129a209c58f83850f4125361ba870f11022ef44a681070ffe222c3c69153214a2fba869c5752369360603f80bf0f7a32ce8e5807f05820b2c659486b94662eec1c186d122f91ef605f813300fe1ef4830910910d63c7c5e4902502a21f5c19a8bf28faf3c7c5e48b1d070a1c3c2c290d30fad21ae38785790ad61d2c5e58b1f104e05441c28be91b022fbc283915510d5442e33085bc8f4321ac3d082b511321fec1ee5109826602fc3de90610e1e01fc8bf888122122f248128bf31776054419a91350ffa22543cb8d8117da15bc0b45109826602fc3de90610e1e220403f856b0e962f2c5de815106ea0c9c89a90c78ffa421644a879702d141865b68f1f8aea2d8a5b6cb6d210a2fca5b6c74b218d1ef605f813300fe2db483085850f7a2f7c5f08bc30aea164c8bf833502a20dd42548b1717b615fc1c291088f7b41842c280bf026601fc3de85750b2645fc254918f0afe052c78f8bcb17d20e148db4f1f829615fc24783350c1a442c37282c11e3e14c43d0889923793c7e78f8bb6a2171c3c2c2873b0d121a341608fc88f7b4184387858500fe04cc05f8b6d179240945f98151066a14543de8b1d0afe0e14869873b0d9a1b945dd910b02161e94445883f1b02209c5f68be7095e103c27350d38afe19ec8848be68f7b01fc5f9860d066a4094387888117760ad40e591350ffe222c3de8067041d418603f8133017e2db48308be10e8e2f8a830c07f026602fc8228151207216042ba859322fe123c254918f0afe0e148dc874717d60b0478fc0b71e3d41165e58747179940e68638bf2995b2f248bf8b1296db4234305c70f0c161d2c5f0460b8c1605441ba8cad0dca15ac2bc8b6d10af200c42c8857226d32b62c285790e7a1cec1bf867b195a213c42b889910b21e844018b6d11021d2c435cb1f10d62fa2656c50f0ad615e43a5858b092e2fa25b6c74b129b2ef4438c327226920f63a48be28fab220c3ea460b8e962f2a2c6c799225604a205fc0bf107a2f5429285750b02164c247858d14561bac0998bc102a225344a8807f16c612a45e7807d17a2028428b80690af615c42298c9d0eaa22a443a88710c161514382870917b21b64875873b0d121be2305c453081e15ec4238845112a226440a8829103a10d423884670c16414a41ec58d017e04cc03f8a2b178205445b68bd90b0a1c3c36c873b0cf62f4441e851f0a522f4c5e78497195920f636c8951129a20f25b6ca2b02a22db45d991af0a3e14a45e98bcf093a32b60778513195715e48224b6d94560cb45b64b658db2284e29691ac8b1b02fc296807f0b1a2f542c085750b2645fc8d48b14911b14b4847483da1d61bf22c6c0bf00fe16345e788358c621e4240cc6dd0e011e4636081828b1b15ac2bc850f226e019c25188531116205c296894d12a21b0423686fd03061b5c303913f232a10da05fc07f02662f5c05f888d17aa15d42c08a2b067214645b18bcf00d2284c5ec870f0f222c544408bb300fa1b440838cad195620d46c987890f1e226443b883d1032139c2c69163081a164c5e884ef0cf64182509c07f02662f5c05f888d17aa15d45e081510afa1c24515807f16c62f3c034833900fa284c2c684a910262f4405088990ae2114c4228c9d0a89284e2c085930a362f4c2b780ef208e04a2446ca2b067214645e081510e8a2f643878a13162a466c3c48899104e1e844468bd094271c3c2b5857911022ecc08388350f1a222c42990d2817f02fc58a8bd7026601fc5098b6517a93c7e03391be94272f040a8856b0e8a2f64288870f162a15fc4138bd122aa223638785850afe453c5d986e50e7a0dfc435c0bb02e5209e2c2867b0faf1cec39f86e5077902fe05f917f17a902fe5eb8a1317b21c3c4408bb30da201fc19785110ad615e42c3813317821f5c4138bcf017e2f4424d858b10a2225440f845308ce196c39540bf91022ecc2c3894d00fe19ec25390390e7e02fc165817f03b60adc0e58f1e904f14442bc870f129a2544306913710ae214c42c888b111a205c37a91630d5e2f4489987250cf619945b5873a8faf1b4419785110ad615e40a8894b129e15dc0508bd3094212bc822858b109e214442b88531132225442c888b0fae209c4228797103e223440b8169239a2f3c74884a717a2114c82084670a8a0ff4260870b06960d4437a830d10d6)))) (q (q (ReplayFast.packedGroup 6 0x16628eac5250b35474e2298472a3a3150423951cd8bfe078a8e5c3f507ee2f4c8dfc6cb099946f626a804305f946e632d872686a30d443fc51b78e1e1cfa268c0eb09a1210e1fb8dc48ec31d8442140818102011417a51a98aea148c2c951a5881e446a8cdc5d7080d465685a812aa30b15cc28d8592a27f19ec89bc70f0e7544d6656873aa237114c23850f78ad645c2871c51f03061334886862d209941ee28f80bf0d7e42340c1862d16d215dc83d5093899a443407e8406a11b18dc0c1507b899a41360208406a07744d421a50278a5218dc22584fd0dfd37a620a8444817f02fc5554da5865a41ea6c4c0550a0522ae08c8022915311842389181103922662bd908c912b191c6c44155823a0552449c57f1bd122462b790f69117161c8134889895e4132441c509227d21ee36a918490ef144c87140998032026243ac4a7223521ce2bc9136836b17440da4235835208d2436c1ab10e521a60d5909290bf06ac11a426f835609ba42ec1f11b49113e0d2844e8eb706ac3ad423f835208fa42cc191207505ce2bf817285af069416b42d5834a0b5216cc1a505b10b4e0d282d288030fac20044c9895e13220d9c1a1036506e60d081b888e715ec23944c7895e131a261c4af098505de2bf817682df15fc0b741758afe05d239bc57d0e6d11e62bd847888ef15ec23b44718af611c223ac57b08e906de0d081b6836306840d8479d90b21e72209c88308251d76441875c8f07220c3c1476f91061dba3f2c8830fc92136449887a9013224c404478191261e023d7c8930f5d212e449886c904721dc41147c790ee1f1a3bdc8770ef51efe43b87be8ee7222c3b9483f91162222408c8951021207e44a881e8f8b22543e247f9913220fa042c89901091fb644c87ec8f9322643e447658ff21d92424c7f91155211e3fc88688ee321343b8484590ea22a23f3c8750fcd1e1643a87848b4322442d0475791221d5a2d0c85d0b41210e42f85a08a8b212c2a248419092151241fc8450a892046423854489cf2104273480f9086139a3b9c83f09cd104e40784128ecb204420940858ee60212002c76500091d763ae8004a31f17ac0e9c1a303a545f608581718afe05c28b8c5130b1715e42c545318afe14c2659c585196520662968818a0cf1614833487f835221fa853c1ab214d32d60d48cb49b1b06ac6c650598356416281bc585206d40fe2c1903ea06306ac818440387de100a204c3ef08111ab625c86ac81d312ec07441c7834e071a0f0c1a903c1078e0d481e2847b06ac11e45998b0216622cbc5810b2d16562c085948b2716042c941df8352077a0eec1a903b9076e0d481da89ab12d426a44cf896a133a269c4b509a511661f98458880b0fbc202440787de101a243c583090d166e2c0859a883b0fc420e4245835609128aac1ab047d090e0d58242848306ac12044898b061222242c5830909122e2c1848a891b160c24647438b0a1d0a39dc5850e751cfe2c2873e85d306b41744369822a0da20c5c587031506162c38184a043161c81041878b0e061a0c4c58703111cf62c2873c8e8316143a05153876a45c2889c6df22250a2e0d5828aa0e306a4838506d835641b23afc2610ebd44fe24f91cca26b181c0c1510b8dfa060c23686d7227d442638c87170cee425486fd07f030542ee28983bb21c62c520c6c5870319425e20b8502a11b05bc2a08472a0f7041c6d1c5130af204c48968da2a0c314a4822c6310df140e601880769f8b0eec86f4d81820e0c42659c6e3212d32b636386b921d132763878880978b19845b549518bea18e2397c6650d921cba4a6c583082a140a381c3b5023a0c82205c52912a218c425587030e0213f4222844d0bc200dc205482590b22092435c6af0305215e2079041086242ec40f4827822a050a400d0bd085d1e860c890cc8f2715fc08281708c1715bc0779106856b03ac0a041618e261c442de4133817e04cc03f860b02c213ac277852d0a3e149429488270f421c3c39d867b0f260ccc45e8a2d146228bc36082b5092e060c313868b0d120fdc2018fdc8f27182c0b085050a5a147c05f852500fe04cc29488270f421c3c27784eb0e761e4c03f85050a3e14a4296870f09de13ac39d856b06ea19cc33b81511002215c41e48179116205a262c4af01de441c82484c490af1abc83f895921ee22ea41ed1a50305209e5ef8bc917da28cc3ebc069066621aa3d0c7a106661d2451b47a18f421d246c041618c161f5c0b04801917a256c4a689548faf1b648d647bd8b7a41fc36b86f88f2f0f748bc81308f1b1994885416182c220d430541618c1602fc099807f0f7a209c3eb81610f1a2f8c51b806900fa02846b8478d817e182c03f83870f1a434c2ba80bf00fe182c41385870b26123c1ba82c10c960f7440088770ef6037a3c6c82717be28cc034886b17da41ec07581290f1622543cb8571220d058605f860b0f7a01fc09988270fae2f345148bc3179215f403485810aea164c24784a900fa2f1405082c10ae2114c64e8d6d01be1a343ba87790ef635fc44c888b10ee1cd439988450f1a20042a2812902c20f723ebc7d70f41209e1938333235e289a3ebc56b0e922f8c51b8d8100d241ec07588268f7b182c05f813300fe1ef43eb883d064e215c2c085750b2645fc05091af07822efc3c8838705821a5473a4857a35e) (q (ReplayFast.packedGroup 6 0x4a963a28beea5471d145e651a38672468a950c4a125054a7e0458240a53b2ad43a28ab6a53745343c4503980a640e294cc69103054a5e2508876a52b494c949d0e90e754a4634383e0a51f00dc835528d87e6158a945c2c907c14a2621086f4a50f0dfc1f05279874e49e2942c67b17b54a0e2b3858aa50319ec242527f9bc2213c439522da35e2a9a35ec70f0db21cec8d387010e561af435a85f3245949f62b3923f20f549ee1d09279816a05d2867c4f109de0ea4867527782a649d61cd81728c5f05648c346258c4a18bc2de51898e56176c87891890e7d49ce6f0867ea4e3176c916c6470b79489e03183391b4546663af836697af0b6c5e9c71b06d528ae05b8a2b08e92f460318da5154d2f3e05b80d6962b02dc0b74aab90a644ac427914d020e04b409880eb00be0bdc11682cd03920c3a33fc1532459102e2058a310a262fb2205c50d0a0e28ca05fc0631b49020e04180bf0a4e454405f80830a4e064458a8aab029615c42058bcf093e19fc2b9918509522f44229840f016e11cc414907d103e059491390408cff020c05f840b179e127c555857103222c540a5852717a604cc257850907ee22240758575249a164c5eb84a917a2103c42b805f2331102e04180bf1556064458a814b0a4e2d8c09984ab00ea18d42b98449089a2f4c20583f523ea2f5c075850b111119f633f867d0b79498e39d873d0cd60dfc9318476a4df055c05e8184a03b052c80e526d829605c220ec41d0a05479e05b91e6a4d702dc8fb51e18986478423452698ada41048f084c2a4cf0fdc71552658ff22072931c8310f5605ca930c7951bc2460485dd0bb02dd466605f808303222c5405b857f0a4e16040a191990202226292fcde102e549762f084028107020c8e480bea4b7199420352598e361d0a92bc0eb0285495620a848497ab0584392494b8296059a041cbd51296020c0758bcf17a6472e2b38507093a0fdc8e552538cca2f12928c4530ff1493e36b86aca48f13bc280813e97b300f420244378a020502041c94b179e2f545e985670a0e02fc24e83f70b16213c42888532302186440b84c3155604cc9268bd70dda1d1421b8bd900be1c3c923873b09de020a926c6330f21492e2f08408a49302dc0b952478cd619ec8d28bd0a48b14b4921c6330e01490602b81e2a33302fc8fa8143020213dc8cc8772a47f43942c5523b8e1e48e636c873aa3eb13b427f81428c5b18b42de494b97aa2f4c2b38507155604cc31a894b23ea03ac91c8bd7232e123c2c580a110a238bc30c84c70de238928fac0bf129f01d409e494b955604cc31a80bf00ea14ac5ea8bd30ace141c4a7894b247648fc07584a11956162c0a6814f02a2213c428918120fa48540b583f507fe0dec224844b0fe6129c8fa875d01662f4291fc0bf247b01d4828523b8222067291cc6350f2148de250858aa46320b442a512da25a131a8e5cdc5225b1864428858aa177138c239507b872e054c8be4a2b8a8205ba05fca2b23962aac05f92310aea3c7c5e785970b32019428d848f09522f4c5e8856f17830fdc42b44d18aea482a05fcbd5094213445158aab17aa43dc428881f017e2f4c2bb856b0a2632ac2a0815108ce2f045d9c65b10d71c5439544d194562aac5ea90f710a6205c4358bd7017e2f4c2bb856b0a2603ac268851d0d962f3c26a806507ea10c421b84e30de6368a435c0bf20f62f4a18fd12d21ed02fe5ea91cb246e02fc5eb8aab145643dc429912b246a2ecc5158aab0ad60c7c38786e523421cf485d8bc0817f2aac51580ef0ad6472c05f863310d6214c87b9237891e465a91ac10706624512919c3bb030d48c68e58a2b0a2614645ea90a917ad48be1fa8462a17f0fdc2b690bf1b8948b61cf8792a40f00f4203489fa40e227a915d12b113148a62808186a3f7129c8fd52258c66060a21ac40f016e10d444c5195a32a131a21ac8170869482e2918596a39728ac905848f244a2f3c03285171556067c2c7859109522f442b891cb10ad447621888171131333608383310da247e4666911ca44f0fd407584cea44b482c255819e83af075c3738604a44700dc03c522190461e6a31bc1830c6e18b4203486b9456143485c886b098d487e0278078a3c7145c1fb80ef23c61504444521d8772486e38d873ca4331cf439d837f0cd605d423a9217905a1e9a8cfc6af233d482e515819f1e3e46145e98aab014203bc90552158ae241f440f8165242715042315211a16a04a2907c6e105be1ab2906c4e720be10d2905cbd314562f3c032849f07ee35e470c8eb100661012904c4550cea1212903c82d08e948160ac818ca40700cc03c50bd886e0b7685e84c28233046416e5201a30211da44cc7a5105622628ffcb6b0e7547f6018809f002201e2240c651090211628fdc415090d44f6236913ca3eb103420a91f4a3f3041c1988130a3ef103c23951f5a3a62f428f9c037080947c604380a29157047c45551ef8a4a164a8f6c4ed0b2547ae082814b02dd47a64278de102dd479e0b291e59b9205ba238c92b08e1478e1fb8dc508c247864118838a3bf072411448018ada0fdc4008dc4a1c7146c8a84117822e008a846d08d0d7e15dc871508d8d7e42328eec18502b20efa8edc05f08610b7616e80e8a3b31784203503b8c32205c89584c702561abc271903a8df71bec3f551d78aea) (ReplayFast.packedGroup 6 0x2f56368850b021615fc2578bc30f461e9430c883f0ee6130c20683f507ee28b429184ab088a181c31a86f5065e01fa5e1c10b24f52f060418433032622842b780ef0a1a15d478f8bc122b640ec5e18b21163e240c4828b170d9e01945ea9047098e20cc41d88970ed604a419c807f0e5e0b24945872b02c20dfc382861f0e6e42de3358698a08f1abc3934bd58ade196c24f91e297873c7c2ba8bd522724b64082814b0a1a03bc2b786af224242c45e18065208e04aa858c1050cfe1e94377912b22892f56082915b0a1a03bc5f192d900ca1abc09591210f1237849574bc19e3e14340c98bd5178242fc2ba810525b21abc89090b70dde45143c48de10cfe40745d84bc19e3e15d428681930ade47bc24784a921622c5c58c8065178142c62ba91ef25b21abc0c1868f0e4d2f5678f85750a1a064c5ea90b1217f2c4458f914b162d42c696c86af217e4b548588bbea17f42c45fb4bd58aea064c29291ef25be4b64357846d0306469c313868f12ca259c5ea503b8a1a03bc29292db0dba1abc86a87010c0e18cc03f92d9162e018c24f90be886722840418433232a102c519903b144e456c51b92a1146546562058a332076289c8ad9194a5cf153c8c3c3a9230d49f630d8182a07740ec51b927d25431d143608a34a4fb40ec8caca370ade1c9c32d86650cc24654428907d103e0284250846908ce0fdc2a08453145a059451784c1094e3af28cac8bd1176162c3a2849d146a28b4893c52920c211b4893503b917622f4387903b0dbe494c39391950d9243a28cac73f07660f7c1d68a050d3a28a4247927ca22f4394941503b8e1e43c439d83b30cf62814517810b0926114c05d92188867102c4508083232a10cc81d4ebb8672018c09444339d7610cc5f980ef0ade06641d7928b00fe0ce403181290f1641f40b2814902a2461c5e4443381de102c2b786dd21aa2f7c36081830c0e18cc03f806907ee371441c883b20be1dac88b84329d7703bc205856f254206641d783e125ce1c9c34980a109423aec39a8ea8a5c31d1458f50b781de15bc58f8bcb029644ec33f503b8afa03bc2b784af010640ec4af895d1776041c36a92e117e60cc491a90b70f121e2c3578de121de41f440f901d081a2c74393865b0cca05940a4854102a2119c5e4848f092a1c5489083ab06d62f9c2a582e325c7225424252e1820e4b84196924d00fd4b86077856f216e1abc0c1863122862f7a81dc0832076066497480ef25c64b84196833100fe0b241f083ab17964bae0a884a119554ba608392e18e8a2ef281dc0ef0ade40ec96892a18d5e4a82968c1830c6618c403f8bb52403018c2508da4a32b2284077840b0ade020c970919522b62fd45fb8199075e4804950c4c70c32214495052018d5e0f8494587270d2601fc19c80a109423a428cac0ef0ade46544af895d17762fcc5fa810706621b4491a870f216e1e24357914d0e4e199492990f10e760dfc874830d059a444a8cac0ef0ade06648ca84e3020e2efc38783b30e7e4ba4335867b0d5e2edc263849b0172480441951958ade03bc97584c7232a20ec031876b00fe4b4416492ed87660f82975d2eb07664b44895885325414bae35792e9177e2fdc19892e2a5d31c3c39f92e787c21a1c39352e5a4a61c9a971c56f228a44ac4299236a5c34b844af895d256a2fd2970c0831142102c077856f03324b1481d883517c54b7e5908903120a4ad281dc06510e6128c81d52dd8a5218c422251098db21cf48848740a31317e40f146bd8aea064c58d895912b61af48c48bef178e47e4816907aa3131c3c1d691892241479e29291aea273143407785750ade041496c86af22424b6c5e591e70cfe2f8489c87a4a5b7149481e52d98296412e28680ef0ade412c2635139a25644e296bc7f90f2946e635791b8a5ab0414077856f066248d485b87890d5e3784890907b21622f3235ec5750d79479e0a585230b2612948f38be88d7b149435e52d38122008a434c09110d14b465fb9235177d4b3e1d483e0a59b174c39352c5876643ca88ec3af02b2454c16d836706d6024482c4bd18ca60902450c08317a2064c53f89f1156204142868f1f155a019488e8ab5258a2a9c8ad8ab70d9e22849648aa89143143425781050afe1c2433f8153073e1e8c3d287a90ee62284206840f0e6e2abc33584a9090a1144965c56d10214b262ba87150752433c39583e1258f1a4c2c952c59e3e2ab4032810523f21e246f0927aa23b3c7c556857523de123c2548aaf07ee02dc207911ca587485c23b52c1859208b2913c54b0b252f460418ab317a2456c55b92270e8a2ad2913cbd1244e29fc95fc3af25671b041f09299a5321c9a913cbd122b62adc4f88ab115664acc55486dd21aa2ab4205867f1bc2213c24e928297a32acc558856711be23744f8840b154e041c5e88ab506621b4495e8a7f0e8a2adc38783b321e21cfc27784fd0dbe43a433d8aaf09364a0c9138da300fe017c03282c90c562ab422585e115554af60b68198a577494c34e52b9a1e21cfc36f925321d24ade364872697a3159c36081830c6601fc2508bd0a56b1c3c87586d9107a1cea959c8df11ba1b0439381830cca1984319861b125a0b8c2de52a7a54e28da958d2a517e14abe8ad8bcd255b054c1cd8792a55744ac095503b90a240ec42952a9839208b2953c7451469))) (q (ReplayFast.packedGroup 6 0xf8416380a3038e090499482e905e63a2407588df12b64c3c4af494992f2234447c91c313a525062bb906a925f1c3c39f892f0d160f82497c92f128206ac0d3800d00360b0c04e8272928306ac0d3800d003606b418390f3013e38ec74189609267003400d809a925f0c1c7c381ab035a069c0d4892f12923d447b182911e9124be0d581ad06ce456c4978933072a43cc4a081ad060e1bcc7f049499f0e06a40d681ed12913e1e0d581ad03523e1c7f382911f513d1e2ee85e10e4d208624e88209b373d1c0ff81f30416366a7a3cf47040a07b46d34f479e8e367a7d1d0a301393d5e7ab8fb31ed609247ea4f579f46092c12a8f569f473d7c1278fa2a6df19ec25686a0a6db0cbc0e58e4ea6d70b1c0505369a6aa43c492992b69c7738ec72d824f1d094d9e74e824f1c854d9617e935981ce0ba29aad0f125231b7c38790e90e7d3e0e7508e5f04a238fa7bbce69049e391a4b4c09d04f125261018f82928f002400c80fe8027001c00980fe860f1c3c39f92910e1e4d5c16690f10dbe1cfc395872722ca1b247bb894726ae1c3c395915b21e21cfc1838727059a45943649355129225a27bbd3570e1e1cac8ad90f10e7e0c1c39382cd22ca1b2405093551eee252694589489eef395472582531ca125a69ac8f77068e3dd24a4c6e303b90c1e3879357059a43c436f873f22b62524183935d0e561c9c8b286c926aa25a40508353068e397a9b1c179011e03029b0c01d001e028a9aac1ab0ca64d541214949a6ae0b3487886df0e1e1cfc9ae872b0e4e4594364924101424d7c74c80a11cc20d344a3c947129243a29afce991d5a094c7304015802a005c5b5535d8e1e4a4439f535b8bbe071a9acc34d06a63e3a9abc2c707c14d5600e8b6aa25b141c89653538de63a2a9a8c77d10b54d3e0c78186a22f141c88b534d832a45429a5c0ef261d4d2670f824f1c35421684287a2a68f48fc0b75345a5360c426e6c5770d8e37342665343a0fa058a9a0d04302d125a64b4896b21d14c8e03680229e8f07e47a352418ca64552744ce5b1c7609447444e87811a4c8c04d4e839d061bcc743416b8bfe49020b1c1630a6e05aa99fc5770cca1b1c392533d88ea4cee299858a8d7b18d435e5339807a4cde043809ca66b022c04e53338d4211fc34c474383c61b8c2ff8742a26b1cac89a8728834b068c0d2830ea5434a8442853318f4e20b43d2857f016e103c3b985398a7211ca172c7a30ae20b92997c51902594cb6331872aa65705640cc53298a9a153c1b653278abe0632992c3a308e14c8e01c803d099d11c6338840f08a611c439b51358e1e494c89a5321810e031218fc31f2289132625184c8a63f129c33d869ea63b184c98dc8470f6d20861fb840f0ace208298cc6350d3d136e24a84daa62f0eac0ac836a831305640c4531589e213fc22553138e8a2802988c3ab031144ee2b5913aa61f141c2b784a10b1632ac4288541103e186423391b9098d4c363b88866a617022c984c03101394c1e249930588a611d2981c2b31ce54c061fb8e16a5ff199c39552fd8e2a0daa8c8c1072321045e08d8116a5f70194094510381de14340a59102a5f3142c28a8a60a45319c47675119a452165c27784f1223148a62a7854d076648a41d9873c904341049348821102e1bb4217520d8af6103c90644e7a0be139a8e1c56f020e470a97bc14b0f254bd63338726a5e7146403291f8a5e3017c22352ef8f521f7a974c0bb25874b0c0bb52e38ac21cf28f0c56d07ee4782881c10b220645f296fc66704f54b2696492e325be3962971c24904aa397a96fc24f1ce54b2671c92c91c6d4b56124825704aa3ed2968c24f04a23f5a964c24b1c7d4a2621283a7073a2c8a212c3a1072a0e8c59c44238a224b22097c4af084620cc41d861921de1dac443812f084a1bd2447c66704e922163a28a4489af04148818792899301946d14423895e135c2648423025e1e243b590ef111e4a22211c423085643bc44286f4a59b042c0838a10a593142c28c8a708beb17dc2fa8502a3bf477c18852b58ace131a957ca730a263252952c5d502c14a8640f84668bab1754966528f8cce027a93dc1070259478e36786d1185946560048240a3230414595514b87ee49a285fc4a90b3109a613485e4a0770b0c13d48a1847216f235ec415094e1132325c511195510ce04188a1086628c4325819316361af45dc808322b62fc478f8bdd00ca4b245e3867f0f4e127c3bd80b501ad1af678f8bdd00ca145c2ba8193163625644ad86bd17e240743d2912b23f22fbc360852522152f560c184fd0d8611345e0d28f0889192e5188bed257a2c6c325915b17e20ebc95992a48c97192c5f7895912b62f0438783b32571192e2b58bb90d824b44325818300ca18cc6d2807e97831d145f8464b92b2256c5b98529093a2f72219c8a1010615bc2198193178228142ba8f1f17aa28dc81d8a270c9628d485f8f1f145a14242ba872f0142100c1fb849f24d23ac489cc4a9145d42fe516872f0142100c1fb86ef1d1d40ee78f8a2d0a1215d42bf88bd117615bc257810b203a1b543d187a50c321dcc206840f145e12a4397903b0d5e455a81dc7290e4e157438892e297ab15d40c98a05117a22ec8ad870f256a289c51a919117a9192e29292db0dba1abc86a8701145a181c31983f7093e142403f864b2179) (q (ReplayFast.packedGroup 6 0x4d9c7325027859218cc116501fa4e620ca7eec2c907cd3e7605a8dfa9f0306bc7c1825b1eed0d8e1b185629ee3127c7a84f5f9c7609d275ac52b07de0fc431a901e9bd3161425b83f11a171b946854d618e2a158a6afc39f249135762478d291aa3124c24e89b69a8f15a4249845325424de26a1c82310a934fe69f874b0e9227aa69fc9b10e8a26d269bceb50dda3aca699c3f307e24a02697cd9b1b863d7c0f58f809a530fbc1f892dc9a4b159c9a093789a37260468cc52d235d345e10f892c9a27087c9e44d0f8a5a12dc1f886dd1a1704542814d098222439a682c3b30145340e88b817099ef0fbc7d44cf5823a0c92676c1bb058608ba675c9bb204e24fa674c3f71351339e4e183f713b533960dd82f499b33f747ce81f103ce378c9de8f708c5b129c6f444cb8ae6133a1abc4cb08110d561ab854306a9188e311862c912314344484cd18be6193c2de4cb78a4e419a27cc09117a1136e212826907c232dc9d084f90b0a16042c384eb09b62c8458e91ad25c1136e1bf84db274232dc27c85850b0213ac5598ab70e8a46b455a44db8b0e09a421283e70b0206640a593a1196e160c2a984f90a8e13ac8d691c90e56196c6688be717da02dc2b781730f46207c26d4cd18b0633643a28be917de126c05b850719a133662c1858517d62fdc5f8849b016e1444668d28321ca05ca65bc269198a32dc9f18cbb9976334469982551a1d33461258d1699773534689824f1a51027e0038011013d32de9eb8cb704aa096c6a84cb79a26096468c4ca7807a328e2ee906a8aab127c62e44fb936a26b43a289b0884b4e4c9d08d07010609a46828d091982092c12c8d0327c6342a185cc6f18d61d1463642df987630dc3a28c3884d315542a98269196e0dfc1b68cf5059232dc2aa855304d20dfc1b6842527664e1c0d484f909f60c8416f830b273632ec65182971a5e343c1008d430406329c69f85b50ba64eb265dccb70aaa154c134837f06da4e6c9d08425276613e427d83210a8e355c1768cbb27aa071a65dc03b006a3394650820d19a110962c2858725124f9c212839b180932de65b826919764ddc1ef85830b0e031c6744cbb8b06161c0638cf6996f32dc13493a11976336414d8d3719d64dda66ccd471aba0a4c12782531a4a339c68d8d6104224d6a65bc2692742029c2c184f90b0a13ac65d8cb7053633b46978cd90e0234fc3798be90ce22fda66cc5f90432355c0ef807f1a1e014c1008ca6996f351c1498d2519b2355c10c8d1b196e01fa6abc5f9042217640e3800703bd33666ab858309f2161c2758d5f0e021bcc5f480bb163d32ee343937484d34e8413493750c9a09040458cd927424dd432682410116428c65d93750d0e4e84326824101160a8c673430ba74216142c393e916424f94876830aa7d34e842c283a707360e845e690ed177d4f9e2c28587084a4a2459653e58b0a161c59083a316214f4e3388c66a78b08f48aa800927a509a613483df272533f605d867119f909a66608547011609a42a9872a9a0f4f1468353e3811609a29f0c1ad03560dba6a1cd431a6609446ad4d43849e096c6a153df85b60f129eec05300ed4f6e2d58240a6374c6c30853d98356090c2d980229a2f092468b53d79ab6353412b8d16a7ab177c396535b80764d6a9e9c5a5038d4f4601e906aa79f4ee40db53cd811608f29e5ca7b0e9229da9e4c5d9278f00ec0e353c587924e4a9e1c5f903b9332e35282d8998b332c66a825519894f0686183c0879f0f3c0db53bf8e922eaa3c9c1530f25208628a8820a77b176411093bb806a071a9dcc7710f694ede221807aa76b1aec2de53af95b22b6c3a28adca70b0cb48814d1f8bf2078267dc0b719d133d62c28587270a4e2c9d74cf18bfe077208cc0f7023133ae1ef8d02996f07946ab82030402357c9d38cb69947079467a8ceb0406080467d93a7194533b667682a1052a33c2676cced0536347a9d9c4f909f60c929d8c05703b54ebe9c285850b0e2cbc1d38c3aa1db15542a990eca75b17e49c853ab80a6077a9d4c05303b54e9e02993a58bf2077a9d1c5f303bd4e862a9854725fd4e7e3a28aa095ff2bfc58783a116fd2bfe1d383a315fd4e760a38736a73716149cd83a707362e229cdc5850b0e2c3c1ce8b00960f02e405a8b0686a30bb4394434f869e0d429ccc50f18b54e5e2e786a50d614e561c9838d070e2c8a9c9c5810b0e0672683cd0907ae341a9c8c1df002e16f29c7c1d906454e36550874915494e2e1cd839d16894e262ff81dea70f160c2c380c6a70b16142c38391071e0e0c59c53838092074a9c0c5c50bd24c740d953778b0a161c1e2937707854a262c2858725114dfe32985ff0d014df60489030a6f7052c2b58164a6ef15542a99376a6f3141c941537785b60dba9bac5530a8e1caa9b9cb9109262e329b8c5ff19692c4e296870086170e741d38b1286130c2c2728308a6bb00a480c51e180ba015c24350a38c9a0994853443d887a010a7f3c40f092e11ca7f0c031266d3ea628f85770d7e13327c3c679083212127b1c43f0bae00dc2044bcf892a2f3a7a8c50923c13d2602b87429d131364271858b21ca05c2741c6d10c1a1bd271dd155048a022c13d492f806e175c21f8406860f099c83940a3a2b61c3c87886df060e24bc9b485a9003a00842d9800f26ba1cac2bb85752516) (ReplayFast.packedGroup 6 0x40447dc824d1fb54fee0d693fa80df01bc82854d5866e28e2a69c5670985534615f82c100fd533e02f8142a99b18d422250bba30237842a1853f217520264048862a99706dc12e54c9816e28aa676c05f19d928ae51584e308ed49d60a99274a98f019406e54c580be209a99dc7a71bc220b4427933b08e54c661649318855305cc15487cd0f4d14de39d873d0cd60dfc99e81730a6e15042c5923108e9530e24d85690b16213c6f09181297948de2b49236a09f16f438f904ea98314dc2c554bf8dca0ec43a054bd88a652ee05b90baa97346044279170a96f181c968533d8f4e3784416884f26794b060e48635258149d605a9274a96b103c0a992e8a9670ddc61b54b18832140a8bec3a1029645f2a57c14702ed444e88990e8a95b0ddc04154ab81de131a948c70f267e4a42a54c37725c14a46948873ca94f2e443a28b94a94b094479354a386560cdc520435780820d5a4f9c32b066e27caa50c0cb0d0202ec914415b81ee056aa4fc10b071605d2a4ec25908cd4eb61c993aca93709540ff54998d9642aaa4bd06709de43c2a4ac1ad03560d9aa49cf4720d545b6365916ca37b15dc8de549186f24b82a47c40f092210c2a46c73b270e43a257ec10b07422bf2a45c5dd0bb613325b3c10b0742453c0e58b66a91300e407f548790621eac0b743fb87f61d82a42c49301764c12917c453245d520e0278022a9030fdc44442e1805206da0adc15b05c114ce2998168a8ff01c407c813c8b43168443c547da0ca0372a26d44d02e551ee25180dea8f308dc1b74d5f82a6357aa3bc057018151061fb9441234951d6859867b0952152c2a6848509fa1cea8d2c49123494886229922108c551ce19b84d6a4bf497c3fd5261816e114c9308168a8db124c8e95441a88251b2a38c3f728d951be3be883aa8db142c2b684c2a8d701d435e50978dce425aa34d1c9192d517605b845328b9519e19a832b16f551961339080a8c71b941db92588807177420154618e1e0ef439e53b58d924ed2a2fc4a9230951760ba921728ad116632b8458a8b7125482054598572036aa2bc49508e549ae24f845324d551567e182631f5942ae28d90aaa8a7148c20a84a5088d51462548beaa89f127c06f4bc1894a10542918bc12059513683280daa16719ec25490bf2166164aa24c57f2891512e372873aa893114c05b84951fd205bc26f88110f45511e22992caa88b06ec96f53df86de4f7c1b654438e1e4bfaa20c82d1071446e22991810ff2137c88d543f8bfe08b2a1ec5af0b6e1ba49f9543b844a21fc1175439878e0f8aa1bc04f018150d60338a1e85870b0c1f354338d0a1ceaa18c3f7149950be7a38402a85b462c06e5365a29a0c4265dd36505e9023665d808ca8570bc40219280a853076c0ee805b1b15509e04b8244a84b19341214469834e06ac139446588ca14cc2345423a8460e7c1cb8c2ca84731541d28c00a37b1b2c8de519b89de13c4191503b837640ea21dc43b233511ee23d8562a8430b1c1f3541f89de13c4190541d809e01daa0dca7507ee299aa0cc5e304d64f1a9e8c5e127a10c5e0828b14862b0c5c18a8502a82f1b943a0541589d6158aa09c50b0a2a31f2a08c671281f02e4982540d874e0e6c62a531f8cf64c7a8d1c7a52256468aa05c70f0e55502613a87131c754c7e0da931f0aba115431491fea80f0eb481b536fa6de1a62a02c49d1901500e05a82b301b5500633d870f0e76494c39553ff875a0f829fec05300f546f68de910ca3330ea416d83e1063a466417951bd8a3a46f29fdc1a705e54fe605a8172a7ef08cc1ad53ad87160e146025395a72a4eb459c53f5800e0024060502d8a4612948624fe988a602dc0b78fe3a42e11ca6c7c385020a1e4c8168d8e9f77187c31591149f4b3d849578fa49f5706ec112434986923eec7f4834d1ff90d261a48fb5068e3eaa1a4c35306923f8a9f9c3f1096e140a9f8d3f109262b7a9f8c491093a2baa170c2e101d14fbe74084c11c1d043e2d285ab0c7103a608780e8886f13bc21b53ed835a06a419153eb9fa23f4c22f8fd6a75b0e149d653e9889a111c2eb906aa7cf013c018807aa59712bc96553e591e623d401153d791c6238401142dd85ba10ba484c2fd05e61aa41744907920e242401145958a4612942ca48438ada210a9d6c381070e2cb29c8c1a927214e060d493ac83ff07fc9c04e83865e3a0a970c57102d1468e28c91a28903152c24048018a122002968c51925c144b62b3912ca55f092496851f988464aba5ebc3b717ad252e28c91f88ecb15ac4a543ed87da1d92209c3ed08254a862c292a086af17841ab5039842e40e29a7c111269d0c1e0458306a5f3146497c5233812208f243ac525234d18be08e923284cb0ed431741b58b0a21d20d0c1a1036908d61328234a767099442f537582224dd2265c51b09954d36293934ca233064c88c539b8aea47ba9c9c71521494e1e171911280b3416c8c284ab00b14dde0ca90e2a6eb063c6cc53678ac612060498480a2c31b948b048a988a622a2970c6d106621bd26a1c4a108d2350c9bc52dd82b206127f3c4531fcd4a8625b83f10a5a1b6428152898d821c9a941c5130a1a274a940c51b0ae61332939c8f51ea223ba924c6d91625445e00785a91e9b08740e34d9b8ac21caa697c52f0a0521766cd8d2f10ba3d340fe8daea1cf))))) (q (q (q (ReplayFast.packedGroup 6 0x4702adbc071028556d605a95b3874e05caad8c0eb16dd46b628091acab5f198c3935459ab4e4194a2c52618296125493055ada97a1e52ad5d2752b53128491f55a7871e4fe2a3dc06528f55696a6395a3855a0f9aad0c39d0ce21c2439b559f8a521132acec1ad03520c72acdc1590e360ee41b655998b3e074aacbcfb31f2a0a4c77f550588a6541423955958cce21aaac9c3b921e5564624e9378ab1f281453f958b2b0e2c72ac6d06d0c9a190c121558b8d9615dca4c92810e4e03f42ee8b63080d561eac380830246562c58f87451642456c3878b11214a041c1988b1b09420c7aac5c083120a240cab6c6c125121b0cab684332b134a641f3558787921d2c58f9585a49a04caabec37f243655f2044c0890139560e1c58385180556060d681ab06e155fe0888184aafb0e3c1c483831645342e2c28d0a9b13044c6c442e18b9e0b82abdc11502220ef223dc18108f5531607594c4aaf315d42c95577893e35e2868c3b521a155d62c78b62aae71b148555571895e182c3cf880eaadf4684a8692410e7555368d2850f0ad25532957d56f25aa4abc7cf556f9eb63db41268f52aadb147c2bb913caad70ddcab4c0a11d15559e018928eaac30bc4ab0556580160ba2ab1c3ab075e0ba21d8c58507621b9428185590e7942f624f83f7217955861f3813d05920b1c9dd52b78cca4ada974c67524a9493e207849925d1414e0c890528d6f1adc171924eaabf05fc06348098fce2192200c0270b8210ac260840110121852988cb85170e1d2c5c052dd83264c4294ac11103224b72906c40f0a32483440786f30ed64562397c70f0aea43fc395872f0d764a521d6c3ad01455576120836eaab7072c7c75559881e4ba2aabc575288555562ba870f28661caa78cc5250aea3c62aa9c15106ee4fdaaa8d2530d0e44daaa7c52d23655536918858a88f31e8c3d38811105a137c23c45438afe103c05d854308e14d9e1dc921b0e7e140427a93672409552e2ba90c2aa9301740ef4717a12a1c5c91c412d820e0cc40964f3796d644da154c0bb05513c9633392889e331b048854ec98a4a1b6437c46c38d86174c0c143619e620d84795824b04b23b221b0c3611e32096c1278ec99e6e3c949f18e2486c3389401d9549038e084479091f106c23b241498f24aa9316942ef8f3704a63c9494f8e24a95b0dd4a5654358bf232d2405c5cd10152e5ea1a8063172d50d6a1a8a60aa6b175c20450538a4e166a405c4c1213e202c35941b98b96096c829906f037110fe21f9534a3bb47741e25547813602240c255458022002403d4f838022002403b4f779f063ddc1298e36aa87038c07a55418d4a0b5aa9fc5c5036d547e180951eaa7b07a40db553ba6723f8422355398ac20632a9bc393112549ee194927aaa6b175c31c51598a2e4562a99c569094245c2a98c04f264154be0ca9168a423484442154bda30237840a594bca44315c4855928101d60fd491081629fc702ec1c781731d123f8aa96c0e301e554ae2f09206aa53115424647c38f8607842fc844aa6f7239c471839711b147960a591e526f5549e0488244a68f052c288856b268d54969a880daaa4708bc113805303c554861dc8159243640dc28084f90319547e24187d12706167c16b551d89c60c42a89c15302160e5c0bb5511809e01e400480c4a163544ca884f4980ce127c02247438e863d2408d818ca03f14342b790b1203e52aa32ac6550485546e1d783e2a9b31b6c36b85bd20fe5362a8cc67b2475545e242848908360302a8ac01103bd544ea89951504aa3a82a8ace7d2a27096c12b8e72aa23391c71c82591c7d10766c5841caa1f1b54188550d8caa45520a2c111031e0512a85d1811bc252eaa84c57b0ad24942a83c453092a02e423a9505a2be45caa81c5770e1e1c929d3c191022247749d354c78946531aa80c4a1247e2f0aa7fc6d1065e2bf2237c4df08de2042495d1a10dca091432a873a8a87150c29d80c902ed13960ba817309c613942a0854308f224ac39b54fd893653a423b94fb909e4cf29d3c1110322062a848c71b0e750da6296811506d2424436e8819207a0bbc11193a7064553e63359440a9ef1b6492246578cae0902a7ac0ef09ad53ce0778892a9e3054c1c28172a9a70dfc0b954c9822a1b749f654c1a9820e7c1c28c68a98330cc1c98c4aa67b05d40b984dd298128ae8c08de1299111de3d3933d105a136423b4741816e37848c091d106fe1d043358a2aa72b4eb49ca4e838a2a3a0a240c55f09014ad628392b4a84f141ca6954138a22504a421c5091085427632b9426814b0c4c1af80a5213a0912097c517025d333628c8ccc9d0f12d4743533189324cc2238c49108e14c9636a9324a17b142485e51438a1a450a42bc49110ad188631086f8a9d7143c25180b729d553b628f94eca9df018c5c154ed8d7e40f2a43c0b7290e11d2961c71b247114de39e837f016e126c29b84dd09b248642a092c2a9d7103c99d54e989364742a73c0bb0a6d539603c822c972f01945cb54e380ca2e6a2d0c5a10d6153869188472a9bf0cb443d54dd80c653726d2c0691b4953761968130a9b7005c00e83f10182121aa6cc627030547468c08de1016e05d40b984e323a1516605a9458a9af01d431a93148c5318a4a6b53158a564c540a154d78c3a16f2946c4b725193f6e15f80da9f73) (ReplayFast.packedGroup 6 0x1c9c3488f352b562f2a94bc3c9097a10cc942c3e71b5b1b0494c4bb187520f8a513c1772c3e250c4a28a27020a2c445dc8aa701de02d48f24b118aee147c35f910a92c352ac35795888c4b561c50241778c4a36b425e89610866020c1d68d0522b605dc2b3850707ce0b2403f8b112a0248045024b1197622c4494b8a2692c3189404183ad1a0a456c6d6817712c22ec4588919d8ace141cad549618c4a020c68281771b5a2d9405192b712c21abc35d9047163e240c48290e9094229fc89b930f09de1404929937901d6050c0a0885107be186434c869d28e2110c58b49618c4a020c0bb8dad12c2411e28385672a012586393865b1a0a240c4829253227e351c58c462582ee1d2c6d686250cd619ec4b08be9093602e49bc884f23024c124b0c6c1107a18960bb8dad0e9648ec4b1913712c2494c1e48625091e128c34e869717c218d41654625a4761d2c4b1913712c2494c36f84fd0792159c283937910a218648ce8be90c4a2f841fb90470985189698f84a705961a5c9048624a33b48ec3a582b9017245dc55a514f8662470a7e6c56b029648fc8a74dada18e36b40bb8bef0e961444041915b1a0a2ee458d8db78ad254026d6c1770db248ec335919d1b5a46c48d38a310a522f7489f928529722f920bbcfcd17e61b646db8fcd17e61c3c0bb88811776341404192e517922d945198ab32c370ca4b224fcd82ee341404182b91f99431e38790a49f9b05dc68280830e1e22045dd832b12be25748638bed0d96540caa892531f9a1cec37686831f91431e0bb8d050106586c2b790c6ac8b041cb20c60b220a4512863c17725ca2f2468280832c3652b40a8870f11022eec19583810f27431c1ee4177963a4b945e481770db243cc5b286c106fe28cc5598dad234e1e4c5f685290f4603bc5ef963d8c32210a0bbcb1d25ca2f2438781770e7619ac89f8ab317ce15c405d963d295a4982b1ed2e51792456c5dd95130f4e20b424a930482ef4b945e48b1d0dca2eec1cb86cd17e6054c4af895d24a62acca818bed2c7a05dc03f832f16cd58fe3398658ac7b28cc19894f4aa071b2ca81417792ba257c8e48bed24a62c743728bbb02164b945e4839702a602d40bb87a30c3258f404180a305921ce439386990d5e51c431a8bdeac7b0f2419583bd033a3cca972c3ad2342020c5dd963d14662acc099963f17e60e24b20850125ca1abcb218b1d021649b43d1861923922fb4285856f098e130c07583f7247a2f7ab21d5212b354b964ae895f25ca5906387895f12ba1cec3398677276a4adca46563fac7a2d945194db79b6e2fb2b1ed1a117760eb4041832902460e24559819f1e660ee458e910327262fb2090c017004204849f955e1abc24562b1dc16f109e58e626e858aac6f0f7482e9022ac6b3df477482931f3d57ee1fb88569ef33dcc7be834d1ef152e62b494b8a50b57ec24e9284880b0104202563389a22d8c2b98432a9eb052c28694f4ac6304cc559562f8a26537608394dca5df041ca6f92ef24f158b62b4950124022c849ba92a6ac57259c3a28962ac53077467886e3226d589e94e8ab2ac1b58344b0415f803a00840af928cac4b43dc24784931f0e2faab11cf8717d158862539254ac3f583c5dd52a7a54e28cab0ec6af21fd586e3a58ab2ac330654559561792be048c03f80a100c635d4757807d0dda18a475550bd8ada42f28d1cbf5146604148d19278ac2b2c843a28b1cab1f0f2421981932b1d497e92f83dca9e715bca7956138296493ab08c57124c14a8e9518bcaac1f2ef43a28bbeac1b25743a2896489af052c26b560b832e438ab04caa71622581e0a59458ac0715d42c9848f1e3e42cc15c8b172c062c6286dc3dd21b64de289ac5770e1e44d2b02c2b92c0702e4b00c40f2a0950b60329159057202e4a1655ff81725412afec49321ed467635f919cabf712442498bdeabf315a42c554b9a9724692aacc14b2ab157de15c95f58ce2541a869c52521a5545e80e8ab2830313bc8da408f8302023ca8b80c6abe7121c34055f184220b2aaf7c127004e01aa426c84d20e957b61a282e8abd71bc4405c02d1015547e32d824701423c5a84fc02d213d5296071951e9e3b0bc43934f1b85fe0ba2665c0e319953c5e7138e1f04a638c22e7cf171e3a094c78d42e18b9e10ac10282e10f661edc6da88470d62167c30a530da61a096ca52530d9e52093c79f4f4d8142389a7a2c0351e993ce630a930d00d53cd679a8f390de63d1279ac6ef0dda3cd2af3d5e32bcb579caf255e99c3e092470d55e79c4e092c70f55e59c42578e12380a08a6702dc0a582bf01b61dd43bb950b20fa14caaf0d17907b94fde1b993f6894b148c252922724a94efe9df8baeabbf015c062445d88ba036aaeec19f033a0444902510387160ca488155db8ade03bc1c2837511255766032849901ad1c5e043928e8df314b436c87170df1575e388920eabab0acc06f55d386f20ac41ee4dc581de371243ac6c110e9574636c921aa21b15bca554f438a4a15cc8c286c5221a133407e8f42ab9f1b2c94055cda97a1dd45e755cb81d652626ccc1931b3213c4ae155c980220272ae3c56f01de0592ae2c6af2245570e0c99150ab8312648fb55bf8ce21cdaadec57128b556ee2be856f095e0544305870925ad3d0e21d81829c5b107c1fb849f1c5a2f647a155b9857a)) (q (ReplayFast.packedGroup 6 0x2ad48598be90f7e2c7c3b38593091e15c4a5e80b724c21dd41ec91728f7f02042ba90b317d23c7c5f0917f193a28d45de8499020e0ca4a1647a9a0ce47240cb4767810213bc28d852721e22fbc51a837f0ecb53d41eb94f28817020443a840a883b41e420e42dd8a120fdc248840f05b9189619491c2881b03bc032884328de037a205c96712ca0ad678c8080841f0444590417782961d946e481708103083c040817708160ad40c7840d2c4e25140a58625016a1d9c9bc884f10b637843be817306fe0f8415680da8ecf12841074625881a02048e4820f02ee4ac2206c0812392083c68c86c125121e448d886c30db61b5c6d6924d0cc21a3c318942f081a16f40d691aa881b01fc00b895b12aa347c25083f719b1102e312820e856b02048e4820f02ee0f8c1bf840b081a1abc360960f022a546c4a29627029602d42b581730f46378430c884f10e61d9c3a28bf1056a2f8a3b3cbef17c20ad695a852b0569102e04083e72392083c0bb876717e2141c6d682ff041e02040bb8bf7059201fc0e5962d065e50e4205805f00ce05145f1476785fe02041f391c9041e1d1420686c117de0b2403f81cb041e05dcb13808101424c3c70e80eb275204f2206c3e7041e1c9c349919686d3110c828420f944e0da45dd817717ea02048ae8bf3041e4dd458e840d07ce0b2403f94ff0fbe1ea4a8b440d86d22eec1078a2701024dd458e915d17e658640bb8bf5203a1e9489794ff00fe052c3d1907d25c218645b680eb0ae2042c1d3834507921b548e4837b17da1fcc3ea840d0dde332c186440d8a16130ca3883f529ae2f7a107d15d17e6289c0bb8bf506d22eec36a857d01022f243848399041e2c74085815323922fb4257850b2872586480e856f0f461e943d5854520fa186489787731146114420687370cd611bc5f384852532129c1668bdf061a1bbca38420f9566289c040818f06d22eec0bb8bf517920e64384915d17e61b544ae91c907ce4adc5f682c90a1615bc03f832f0396083c39b889b113a186489787d9059a0c22107c3691776289c040818f02ee2fd48ae8bf302220f9c164807f03960cbc8e48bed0ade142c15692b717920e644ae867117ce1d9c83e86190fb20b3418487dd0f7e43640a0813d0a56017c5ef860d041d43665e481512b611f6686c892c8ecf0da45dd915d17e6289c04083e7059201fc19791c917da142c95b817717ea1b544ae88870fb20c24166892d0d5e558474186f505e62f7c303852b0ece18b28aec95f12ba553c0404b6da6ea2c740a582e52039289e0bb8083144e2db21b4c081022a05dc5fa836923464b3c9ba8bb1163a58641d380b5029605cc3d187a720fa1dec9ba8b1d02960ab4164915d00fd468e0bb91a301010da6040817706d2468e0418b6d103218ccb18436982ee2fd45e4839d0e1215f40408369059a468cb0c818f02a22c7493a87a30f5641f430c88a3252e2fcc36787372b4219ac5f3929923922fb294cc4af0ade15145b7845101d60bdc35794712c422f7a94bc95f12ba553a8d1c369059a2f24a8d8b1d1566257404092750f4618648e483e71a324adc5f682c917e624b42b7850b21b31abcab090d9098d0da65598bc92346568c5e48151010204540bb8bf507ce0f8c1b483af128a0b2405a807f2b661e8c3d3907d0ef645768ae8b6ea34705dc5fa839d0e1215f40409619031e054458e95b5016a1e8c3d387ab20fa1fbc3bd88a306ba47245f684af0ade20442288d1917e61b3cad0873717ce19ac1418b6f01d60354a26805f091e47d4242515d81d6035402f806720a22f7a790c11505de0c8a6c9c0b729d653a4a7d4d178db6186c3804bc78db61b5c35092710d3d2aae1649245244a18cc36d82f12a45258608394de810305dc040808316da2584513d585156525860408625810605dc3a48b6d2b0a2ada040c3c90c4a10cc9c98080928b05dcb0a8b1e810325141e48625086602040bb8961146e144c4b28967214a1c4436582ff256e46f4588816126b22fdc49686d106620b2430f8aab2a6525861e486250866429438886cb128a020417f81770e8a4adc8de80eb26b203f417a81c7244a2f2cb1392eb0a264a9a4a2c3c90c4a10cc0408a3315662f240a8810712be257458891bd17e603ac198915d265d250e68b82f48c4b0f9c04082ff02ee0b2403f8dad254e0cb40e580630817364c9d48f2081030f240bb80812c3e250c4a2956c8103258420580810c4a29fa040c3c9075e020421983e2810305dca7692a7075e047436590a5237a0f8494587270ac203f403f8693031a507403184a10101258620583c902ee25745fa8a3317762c741d7911d2a362f24219857729da1b2c5f991332bae4a2c1ce96168817289c5dd8ab307922f1ca76843314662fb40bb8bf517622f241cf840b020a15bc93687a30c3225825e3c17717e62f1c95e83e6978f0b248d1807e944f05b40bb8a27252e2f1c5f894ed25322f340cc8bb0a53305dc51b896512ce4ab46f0884f256e429494e855d2c4a05825e3d2970e8a2f1c5f7929927262f2a94cc177254e58acb0687450cfe3784427929d21ee123c95b90a50aba05842499622978f0f24a7690d7086628c45ee8bb1178e19fc3d3877b016a569294bc3c9097a10cc5d885670a0e05dc94b92a707ce4a6435792a30ace141c0bb92ad0f461864a559626a533) (q (ReplayFast.packedGroup 6 0x490a2cbc0fb09a510d6292924288631254ae642b5903a119a092c081056a0494218874701064d34b198aad024a020415a84310e8e020c9a69633086a438c5ee8a2d0142389419886ef176a4b64a8d87a8886b020415a84310e8e020c9a681252c6628b42ba87df11be165c556810509bd10c604081250ece3c7c5f14125856a1d9c21a8747156e020415a8767086a04943a38beb28be2fc4218833701de01949084435810210c40918945086910c609282b50ece02042ba8801146e10c43a387de90030ad43b380810a4e54bc2c980830e8e514221ac125010210d42ba808122d210c42cc4435810215d404090e3024a107c85f80a117ca0fdc0328d6723e638aa218d1390101083e0328515020a10d43798954824b103c15a8515024a083c24c80650862204c8c080b923a5165eac78080841f049415a85150ece02042cb80eb1002149c4ac8ab70ae256f442b881d00be46040a1926b041d20060508453024a103c15a85150ece020451b89f10e8e15c4ade808310ae2074033918100fe49aca2b82c92b1e03347104597856a1d9c04085971002438c45d8a37140a1d1c0c980829177020487182b50ece4ddc0c880830e8e2c82400c499024a103c15a85150ece22ec4ac880117e1256615a80810e8e4d3404148bb8932049420782b50a2a28c4400c8010dda49a22cbc1250b2e49ac414881f0c3256f44218ab08b2f12643b3859712a62ada2cbc0810ae6126409282b50e8e020c935952f105248544f8415587ea573a092c08107ea573c0aa812507ee2ac20aac2b50ece020429383f717e21d1c2ba8596824b04941fb8a30824b103c2bd82b50ece02041fb8bf112b625643a386cf010610cc2ba85990142123c0328ccd197a3894ae68d67241a2ee458d8155024a00cc70542b5856a22ec0408a27032228d42ba8b6317c2019428b8ab50ae2127c0508a2f10ae2fa4254945f154f35e48f98eb0945f020415a88bb0aea2d8c5f083f507ee573c5f74a27856a02048bf82b5117602048718bef146a14342ba90bf24162fa45f08065120715b4afd48bd8daa0e8c23848bb810214948bf95c31176240c7a18081273612a42478525117a04cc91648bd8102149446e92250c661abc38086dd176a2edc5dc8517229522ee040939b0952123c2ba852511ba28b445e88bb145e2c448858a310d5e2a9a481c0810a4a570c041832922fe4e6c360808111ba060c912869500fe01f4a6880631b750ad615a8a268b2f020c04085972a5e10ca15ac2b50102149446e8b17120a240c9cd857522162c4424784a90d5e2c6c58c8aa787ee1424934477380ca02dc21a88990c0e1c04366853da6621dcc29e8b1491bf2a9c04042b5856a048c04090a92b16237a553cb6309522f6a53fc4a923a9137e2b8814b0afa114c24a8fe9162a521c26f87a30e66204215ac08111ba0ad24a9c14b2b5a2dba46fc197079210ca46ec52516c612ac31890d50ae62f5215ac081056a28b4556857111ba123c2548bdb016e52f4930877522e64d341ec808291bb4e6c04042b5893e0ad405088dd0296237ca2c808291bf02041e488df032a4ddc8ea89531c5612a41fb8be491bf020451784a9230a10cc8ea48dd81022abc205c4a927350ad693588310f561df42058083016e0ad40a5917302e60ab494342b591be237415a440b816e102c1c9867109c9289e3b3808117ee2c7c5138bef21c615cc8c2848f16c612a45f08be924d602dc41887ab14fe28d40ca8ab50106052c1c9817294ff0194ae68ab4944f1d9c5fb8081144e0e4c2ba8f1f17c22ad42b78965146a149c2c9848f09520fdc5f4945b23a22072513cab5010602040a58a27269a28d2513c08102461434077963329022f824b2c56f01de0e4ca9b83d729e925761dd941692ab02dc24c840f020a48ac8ac4953880a47cc09e476781021d9c041934d128a02042ba876701064d343ef915109de55524a2d58b08651f7e0409185086616623eac51700ca10d23d4cf1f162d1d9e04085750e62102c3b387a91e3e42cc5568aaf0faa45fc53f80b724d620c43d5949f29e22a9c8d08aa88fab15d48598aaf1e3e2ab424c89f1066e01943ea8c9d154e1f66083942c8fab27c41e4819714fe525c05b837f205d1ea604085751e3e42cc3d4917f05721f545178a2d081e1264aff47d58e62102c3b380810f5232742ba90b31e3e0cdc3ea87d900ca1f745f280ef24211f7624c96048fb30ae45ed8bb517ba02e491a878f0ef645ca3eac73108161d9c19b80810f5232742ba90b31e3e1c3c2c090e3230a146c743848f0faa25544a98bdb252202e40bf8dfc8fab0ae40329605176e037c8c592f28f530204398840b05721f743d4838f0fa91ea615c87d90f5202042ba90b316322c6c24c87df0a4e580a3efc40d14091f761e4870f0aea0f5c39580a10fba065c8da859909de50ca3eec70f0aea1cac29385930d2639c23eac14b0f521d9c15c87d9010215d41e4870f0b021f542938593091e1f7c0af89450dca1f724a2c5750a4e164c387913721e250cca3086730cee55ec39293ed27691f560a580810aea42cc3878197236a1f542cc84ef081e123c05a92628f5302041e487a8913b06a40d382268fbf46843eec0b52c120cac92f47d981023c7c4a989550e5d1ea628d87a88fab28bc58c94f317c91efe2b8814b210a14c23b3c0810aea) (ReplayFast.packedGroup 6 0x41c464893b12f212fc210852913a620dc4dd49c787ee131249dc94f015226240408107119204043a4893b0c1641f44288d5d26f124ee2c3893d0db24fcc28f8c9d12e9020649d88f1127602a44a78989122a0544054894f1312357479290f7010221444dbd07d292124ee054894f131214344db82ff097e14a4464837502a2224430580ef0ade5904357879920fa1314199912b10a2060c0958633127e24ec2149378919323e43a488c911fd26de054894f131226dc47c874911fe1b6491d8d5d0cd64de442791810d8241848d288ee936f0dd40a888912c821abc1948333244a24c24c4c4d30a4a12fc4ab8965131226964dc961b12dd26264d28107065226224d2c88912e926260a8837525c244148ac4965801e008400e801727ae4f944778107065214348ac806507ee1e3c82f948e92af12ac694494f92ae0d144b2894f0b0215d40af870f127a576c47f494f929e2454aed88f8929f44046f0884f129e23c46ae90f6929f054c1c2894e92e3124cafc49658152255c1f789290e1e3ea42c28919068a23640af860b0aea41f448e88512bf9255e09183c90e92255c869891c92af048c1e490d30e9223e44b28914928b15ec1f78fa908a64b2c4dc42fb85f6257c0dd893e927b0fbc7d489da922b0fbc7d489d291e30fbc0078021003a005c7d493e49193003c010801d002e4f5c1dd90f2915f01944a2458d86525902269c3ef0d8a4a02097c715025d108628f86dd27e50c1628f86c509a502a647880a9134a108446483ef060a272428987490e9615ac4e789cd1f5235744e3917101de2144429907d2256441c93d8989234225c2182c0a9134a108446483f3096e160418285751e3e26dc45789cd066e1d1c4e7870f0ac60524032858d16dd22be78f89b7084223241f7800f003a005c7d489c7013a01e41fb80651aed108605489a507de003c00e88af1392160421089cf127a24541c98747139a3c7c6878fa90aea26dc04e89c707ee4f04753493d8842273c45789c90b02149c08893f3127a25c436e89cd01521d1c4d2493d884222bc4e481910a4e04442c082ff215250f2210c8af1392149c210819120cd108645789c907de10844e380fb099510861f884b7115e27242938d0b12e210845b289cc884302a44d288f1122a15bc25790230f4a20fc3d186190f56042c2bf85810a161b44195880f0aea1c3c0af91230d5e1bd426184211e3e26da457c0a9134a22bc4e6874916ca273a2cbc6c50b2d22be054874b134904be2c38159251902a60978715015227344ab88c9163e25c41988bb5138e24f45db86af115e27242c0928d11e205648b78914915f02a44e6812f075a22ba49ec0a9139a04bc1d689cf0aea24f25dbd121025d2ed69c9812e963f04bc1f792e7219e46fc0978957001e008407f919892af04bc1d689cf015227349a6893d8e8a2722097c93d139216042ba812f139e135e88c82f78e1e057a097c0a9139a24f44e4934d119214644ab8971020e0cc42ba86d1004216dc1748989001e15f41cc88f1060a135c48a819321c6482c4e380ff136e04bc35782f6927b02a44e688af0b12255c4b889890152273468280a30e1e24541bf90a5021641ec0a989c70f4a340c89794ff127a0b246a883e71d6a06624abcb1f12ae27222cbc5210b2d2c7e9a688c9131202a44e688f11636271c8ad89cf203e24540c9951a96370fbcae749578152456c4e78745139922be3a289ce9027160429293f28b9f4c342e740a9915e204c48a88f1015226240a88cf7138e1b048ad8d1925b6273c46489c9073e253e0828d5d1a0522be409891511e202a467b800f0b6e00844b882e90d820bdc07580ff16ca4d344e788af1391204e0548cf7257e00842db82e9001e16ec360928919760bdc07f818f07ce09b440940a991e233dc4e390c30aea2724054934b119122be0a5913b203902a69ba80a9122912fe36e83b18b0e04749f940a9803a003c04e80a91392128425f84ad0a560ec445789ce87630fc41d892a112e227342888fcc915f1d1441a89cc897f005c00e816d0186128405a8e028153044408a891512e202a458d838b072e26941d68988860b0fbc07580ef0996271a054c10111e249b46f0884f0f4641f4278814b07de003c00e82e5013a03ac18284cb0152271cae388c8860b0fbc4e484a1163e02be2bb84ce815304544b8810105ca03ac00b816d003a030c93687a320fa1eac2bf88af07de0fa42d784cb138e12bc07680f112ae37cc71580af01520fdc25f8005136e38944a781e1127a38740e7830507da203a4abc14b25c206544d2949106ea255c4c48b6d8e2a2c862ba92fe85cb052c172926c963f271c9bc89c89637273c1d28970963315642a98502962f18f42e5865f20de4d7255bc64d214d2ad671e8e5d04a23a52559d5250b152abe1bb8168955b153c6cd4a2d8e2a28b2554c38318a928c6952872a945f3b943798ede945b45943954a278aee44cc26683ef0b791f5608287d4940b3a5c4f8c6f31d81256e8c680de92b305fca1b49558a96123231fc0870c7e4c824a2c40f07ee114ca4791c708e5250e411846289cf103c273948e9113054428b83f701de2222496ccf71621237e7268e7103d238e245dd1ab1259204e360928903061b0c4a183e6900308948c4822e8fbf1aecaeb45a1a21a37142e685a08f531abc88647678dba)))) (q (q (ReplayFast.packedGroup 6 0x279a4d2cf1f11f124c625b83f10a56342c3a3874b1e3e279a480c1e101120204054890113c623f40a88375115a275c24d8d2492033c7c0f048ad8a3a02ce2db85bb0b5e16a4059482387ee274a2a2c111287913ee194915883c3022405487dd03c1125e47e874711fd0fe6333812483c307840448081015227041fc874713850fe6477815106ea114c24a857125c249843cd89131046119c32d917f118e23bc64e9503134907860448081015207843a587dd137507864f189c10a1e125c47e837502a215ac9a0858a81671b2c5134089810202a41f7800f0b5e16a400b89b1011224e41fc80b3133e01ec31c860d00ce458c6f2881b102e1dac42981e1135a151443941e187de33a487184cb032203ac4628339025102ce1fc8089010224e44d880a9003a16bc00b84fb135a02cc4b681e1018a0cbc05c866f83963b5227dc3ef001e0fc400b85230956414c259c077088d0fe64888153010226c405483f9096326b41fdc51129850fe60448939015223ac21880671e3e267a1f4c6cf08e102ce64e8d3e815b15d417b4089810202a404489b509f623ac0a887090a6e267c20788eb115a15ec1f783e9001e007404e8453092a15c448084cb01d62dbc3ca918122361fe4239866f0cda12c42598cdb015a02cc1fc83fa920315c4229857b135233a42578741a4ca56f229bc3ef07e21d02044c3450a6e02244d647418a4612aca6640899e3e267c2c283f30e1e12dc2ba85630152003c00e801702be02248bf88c500f2031403280b91ac514de04089b10152126c28885450a6e3ad44cf858b109e460405c8fe68a6f1514054849b07de0fc446291710a6e213c02f80652302267c31a844b09de114c387873b0cd602e423a45458ad623aa29bc8c50152126c04089b122e2213c429912b129625b437280a9003a005c3a08911018a04861dd8881023a54e2040cbbb0db216144988545010202a4879923b06fe19ac29b89ad11a2456c9628979123a048408381530a52493c4dd4537977648ec335870f0db2161449880810152003c2d780170ad22f248ad92c503c60484282852900f2409c29b88bf2a0222da29bc569001e008400e80170a6e241c90089009793126c91d866b118a54cc4279181281d2ef60a8856b21ee0ddc9a04bbb81522ef424d80810a8a24c45dd87090af60fbc2298569179223148b888511f5226a4965815111d52f260548bbd09360204498834508670fbc00785b3003a16a47d492890d823c94947922503064a1412181c70d1e439c2194bbd815202042a28931177616dc01085a9135a234448a86c1177a24749598f25244a558c45d4bbd8e1227225dbc0a90b6600742d78017017219c434080c503c62eda5ddc8d713ce126c5dd88fe862f054c18b4bbb82a243dc428907d16de0c161f780eb01de0c144ed4bb9909e25c25dbcef11dee0c0476e493192620d1401085b705fe0ba42d48f25249a1b0445d4bb5824a2aae7c08f76926314b42a280810152007400b893112da343c25f89110186067467d49318a8a24c45da8aab0dba4912555c9790152126c1bf800f0042007400b8eb512de364c483818f155634225dac9310a8a02a40078021003a005c68c8979093653dc75a818b130225bc483839f1b25062e00e8017031e0444062818a92632ed4498854512f202a40078021003a005c05c82b722ee4f5a5dac52d001e16bc00b81150dba435c81e807b03be3c840a149cfa47e49b24a7c3ef129d159e2b388f90ade24522b3c56b0ace23c24e6c15302a223622a2c0810152273c5da8545139a24422a2c5811a1e25b41a2857b07de05b40a980b72a261eac7d4857511d6057c4d48705095e15bc2298544976b4d344e74b1f816e37ca4e7c525010202a44e78b1f09a62ed4ae18918976b02a44e78081163e2ed4229800f09a6008407f8581068a15ec00e84af0ada42a40c988d9013a0544077849516de38643ca858f0ff21c140af4bb58a4a570c45b4b1f89a626a446288eb01de008400780ff003a027424a88891c32382caba899e939f02a42ba83ef1f52054c0b68581068a057c382870f128a27244788571119127260a9856d1191251622981530af6233458f88d691930414a244081810223242928945139246bc45f49c9928a23242c089cf139202a41f7800f0042007400b8d0f1f524f5c4ba83750ade49824a2c0a9139e2724464858102a60d1429889450e0a26262ba815e928b255c0a987a30f4e2514416926a9193273c4e488c9010202a44688bb51312279a5dac9150e12114c0a9857b163f4b2c3d18d5e939f232404080a9139e10844e689e70e1223e41ba81510af6114c2b892e10f2a1fe42578914939f23444ab84d31166231c466837502a24b841fb879b104656f24e6c1912151272646480a9123a0fbc4ab891311b215c41ba815102d21e6c41195bd07ee253e7d48918919323244a78345139214b41e484b707e21d2449486d91a1651824e4c8c9129e0e140a987491aba27244c4893c9393340c080810b2542346a4c4c3f1096e14b468586d907920d14a30494f8102232445b80a907de35747d48749119a235c28386d90e1e539a464c749119224f447f8d5d02a24de4428907d292224ee7928124919302041f7842111663ea46ae837502a234944664837a0fa4b82210c11125410206054894f1312161c040810109ba) (q (ReplayFast.packedGroup 6 0x112c02f80b9093623c44a789058ad2141c2c5885b0efa035a478c905086223c2482c49b26f2216c3be8bce92030fbc7d4849b1a52240405b8f0b1d9a24144c683f7130d24161f78fa90b12067485784e519cd24061f7800f003a253c48983f7013a3ac2219c089003a005c219815912020eac062818d09e246b2480c0890152126c1f783f1120215a47d489a911d6141c2c5885110b6207c3be95bd19d2267c29486310896017c05c80d6920302241f78fa9120202a424d83f10e9224f447f937910a2216c40f877d2b7a339c29486310896017c15c80de9203564c219c081015210cc962923b130a1ea633582b92a0d10ce04080a9093624043d4843313091ea604087a8920302044cd85870b6e008468782e912d6161c6878bb6917f14a422548b787564aca272c0bb0ce20e9c23b84e490ef03aca6747a98e92266a3a0c37f24d9135e05d95b2896703bc93d42f7820a052c58a40898102265c054808905ee135c25945858b1e04ba259c8d5001e007400b84b3013a270403c849500ca35e46b3858f025e065a275c09d1261135e17b8017003a135c06180811b32265a26bc0a90102265c17b84d70112235447e8315124a04140a5816f0f4e20b4259926b1381135e05380b7124a0c560ac92dc85ef0bdc05c80a885ef007400b80c50102265c17b892522a625f40ac8089015213ac18a819f07560634280925909ae27aa275c9e311fa022446a80a9093643dc42791810cd64c1226bc67107463c2218ac1891d9e0ee433889ea85ef022446a89e30152126c05b810511fa052c8f490f6811302044cb80a9003a005c04480c305ee24944f1849b016e23f40a5834b0cd60c540ce84d713c60d2c335940709be27aa26bc4dd09c6042c99d897d02e6518c39a89ea869715ac0a5849b016e11dc515963a862b003c00e84ea85ef022449280a9016e005c00e80c305ee06544d888fd0572052c8c195a685ef02a405b85b30b5e32dc4f58681245102260408997003a005c04489e3018a4a52044c081132e04440ac801d002e02244f583b9031703140c640898102265c9ba87491361020617b8089010202a40c5858511aa0c544f587090cfe1e9c6f0882d109e0d2c4f18b1b1e3e22fa1a5c51312e10c562c288d5068a0c541a589e30aca135a2c2d34d13c6126c2c2897d22b627ac384849b02a647244eb84af26f254244274585a69a278c0a983970216340c8e489d68317022417b8081015224942c38d0513d61c242c2934d0222278c24d818b12fa50f429593251381161617b8081011202a446a858512fa546c1d788fd0326278c24d8bbd26ae258a2c2c08105ee022468289eb068a16dc01082ff05d22eda275c09d163d135e24988768697161448043158aea160426b42f785ee1d0447c8151062a23440448345015215ec007801d08a615c424a809d07620d2c45689e713a61c2425792d72b8d0ec6468800f002e01e425689bb00ca35e21a5c8f90b0a3414051915b0e1e24741bf897902be0cc42bb94f513a50c5e2498fcc85ef0d2c2b58511062a0224054849b0b16213c6f0874505ee0c5c46b8d0522b60ec445b43178ad6144424d858b10a644ac4288619109e37845de831709d6259c4ed87a925e913ae0078021003a005c682915b123248d448342f78ad6144424d858b109e37841a28905177a0c5c2bb80b309d60bdc6828967128b1b2c97a42f785ee24a2482c34511ae16142bb89019a0a0bda1a5c5690152022418a88b3093645c44278de1062e2364682834a8c97554c092434b8e8a23fa18ac7410152007400b89451d6a0c540b6815301860fec0a9800f003a0274229893f092a02dca858775219237f218ac9450a561d0418a890112390c5648289450a56003c00e809d0152114c04480810af616dc25b802107e2005c288856912e2213c428907d062a23642c3834b0a8a0524965864b27c915162a283b3269d0d2e3848d0511fd0c561a2815125c2330465e834f0ff2388c1a582e9062a38a2482c0a9092a003c00e809d08a61d0404483450b66063c4e688d9123a15ac288897110a241f440f92e108ce0ddc32d8905058e091413b494581521d04256800f003a027400b80c5092a02e4701464b8e8202a41f785210aee133c0758901092a192a480c0890102161c0888d05287a062e1d7818a8c97273446c864b12391d06044934d0e81151687085448e83240404480a90af612cc4a288b3116e231c0a885712232064c22988d721c61c2446684af07ee1d024a2c4b3001e007404e8901011224c40c988d91226222458d89189263003c00b807907de008400e90e301fe24c447793e507ee01946cb4931926243044dc493181de382a480c581068a02a40b684b316362624382870f128a272447a89b900ca10c245fc9c924d626e241bc01d01390ec683d8317117d0abe0e582af1ee507863a2891c815f3ec47d082551ea9022648081e101121d2c4d280af07623c7c0a8837512f2234419583811d6a24fc160851d87ba20dc3fe43b1876214740598f1f13a5147619b9641020e3c7c4bc43b18a56148c28e874b134a25e4a5188d12c8a274a057c9310e96269478f8a270dca161446880af0a3a274caed8c9d123902be28c833702a20fbc9f983b102022474b20838528e6274c07580ae89670fbc00783f1002e148c29b84ab0965289e78f89c38e8e) (ReplayFast.packedGroup 6 0x52c26980cb011202a425881710296022405483fb001e0074040809d075a005c0b8816d0186134c05485b30b5e279c05b86810ce23822269c17101023c7c38a85750152134c89084950e562c6c357865b24e5134e5b68125031702dc2298571092a52f49308775103a52748b940cb810205c40b680a90792032c0c58393091e2db42198124872715d417dc5992af2149c0cb418b9e3e23bc248840f0ace05240078021003a005c05b926b1fd220c408587ab27ae05cc8d0839311fd032e04480cb0e96270a065c08102e202248d0874b11f225e41c7814b0da214c41958b670f46378449f86190ff6574c4af866728861c9c2bb86af13a62524a388eb5137502b62779136810305c40b680890102032c4c2818b132616043a380ad1335062e04080cb130a1d2c04440cb82e2022404080a90196264c47380b709360d2c9a3866b021625aca5f87451335032e065817101120204054934d130e126410788c082e302040b8818b09a60bec4c98537130a064c2ba920b001e230400e84ea8a6f134c04082fb0316264c04481710a6e239c4609119130a0cdc58d870f110226344b58545ac3a470a29bc74713350bee0c584d30a6e05c40448545135a099447c88d1066e0c144e980ef001e008407f851912f225243688107025a1abc3c4912b229a1ffc1c48311061a574c0e582cd05f51516044818b09a614dc4688171060a23e44e980ef04ca25e4198810702b21c541d5836b059a34144f386cf0a3204b43c4914d07460c3229bc94f02e1148e280921c89a705c42c380890dd6044426985230a6e149c3d0943c8a6f148c0b884d326ea062c04489c31359148e0b884d30222007400b83b9018a4812269c171031602044c985270322419c040899b0112134c3a3898489a7161c29381910dd615142a7952e8317062c0b844cf8da2041c87743b7899a0bc426743058aee04ba0f0d5dd0311062e04486eb0102007400b874b03c2261469f815907724874280818a83c302243a2808103c234144cd41e181121d149ba8d0511fe235c09785772696276a0b8c08902e20204486891d03c224a41d6874b122105c6040890d011202a4ae28f1f1226145458d8f1f122612448a589188197148c1f7800f07e2005c26885370956111c0ca807681130c140408089076e2432044c08902e202a4065882309a61ccc4da86d92ba24244409837f0cd6255c08088eb2c26267a399c4d3104605c404490af11fe4d342ba9121127a235c35792d889a705c42ba80cb09a605c404485250b26123c45789a91046160418280a9016e159c86981491a1e25b40858732915f33dc04444d3811205c4054952f09a622bc466810509be23d2457c08902e214942c9848f2a5e02a446388b30a1a02dc4ab88af11dd1cce229857b02de1e8c3d392cb105a1ccc98248c78ade05c404485250b26123c41180a908a652f440e8bb308cd208e065808902e21604182808101522614473814b269a2304269898d0ade15d40af87051191032e044817123ce032a2c2c3c921a5159e2c083f3096e15d46b040cb811205c418280810152032c4b5895712de12442b389810db255f484888130cd60404aac88e28acf255c4b78393016e49ac41887ab11c614ce0a58172897f2db4092443386f214ca065c0170b5e078c00e830501960e2c1e480a90b6e008405d83b705d20ef47778ed906023bd21dbc1712a9602220b8c305086602240408993123a05c44f390af135a12fc1db8979122a23e48818b6511a112fe2198081132602240b895d113cd0ec61d286d5273a40720b8c433076226b4182891d0102264c04480a9122a23e40b8852d0d8234646f7897902160e9425f80eb05c912fe0a1805f086105c648e88f90296159c25e83ef001e008446880ff020a4a0c07784bf02e253d43d187a50c3244ac36091991b8a04ac4bc805f10460cb467544bf874e24721d8c3b10e6210cc182891d015216cc00e85af002e52821d8c43311f20c1448e83c90e62022405485b3003a16bc00b819b076225e468780cb0d0233f21d8c433060a2474044814b203a1e8c83e94911e4a257a182c433011202a41d88305097e234421095f713cd12fe219830507620f240448123033e23e4091800f0042007448a84bd01de03fc04e8e0a860b0ec404480810152003c01089310322134c07f8585118e149425f80810152003c00e801712ae02744b283052b26263406280ef017237c2182c3ef19ce0c1470b48c791ae564c46045858322134c1f7800f003a241c46088cd12ae0274463849507ee1614758490789a6149425f89070a4a12fc007802109a603fc1f7801d12c625d44ab80ef013a4c044b74963820e0ca436a84d30af6003c00e801712ae027403c8963223e26e24b1c10706521b542bd84af0a1a45143c490ef081e261c4a7c575025d24c68548088920f255c4b243b181120ec41f7800f003a005c4ab809d120e267c4988191118a134c03c806519d235da498c3ef21c633a471549078326432c007801d013a255c04083ef120e261c933898c920f007400b80c506290ec62198081132626b41d59357086602044c983ab26ea003c00e809b120e48142808433011202a486a89bb09320ec2483c01d002e0312480d23126f123c628791a523022ee2219c0890866005c00e80c30b12020405483ef07e2240425685290c62))) (q (ReplayFast.packedGroup 6 0x1bfc26086f1174e07dc9d58d1c80ff17140f685eb0c25011e25a8bc8805f152427492c6800734b40018d1d008e349c0fd807f005e1ecc3f38d27037233bc02b8d3107aa06ba0dcc0cd01a2331c6528d3b036300c4029821b276d06be2fc81df03c6086c17f8ca50676048c0938bdf198d00be0238d2703f634c412a81b1036600bc2e58d4080ff011c6938d3104aa06bc03f8275024901fe03f8d00805f12d401782d51a7101fe03f8ca5096a06e401b8ca2837301fc65280471a4e34c412a8d3d035e34e40dc8273024906e60018d1d00a6011c69381fb1a6209542e281b30f661f9c0188bd519fe06e420f8079024616720dcc0471a4e07ec69882550b8a06cc3da880d000634740d484b9096e526c4a48d451a9217fc938407f9a7a011c69381fb1a6209540d784b500be08bc03f81ff04e610ac6538d38808f000c68e81a9097212dc0dc8d450bfe12c465280470c8e16f42e985db0bba34f46a48d390de20b82023cbd30792000c68e81b91a8a12c46528201005234c40d78bcf03621ecc3f38be3008e08640e493c2808f06bc0018d1d037235142588ca5005208045e98d31179e06c45f187b31b6a1fd43f383c9097212ec69e80471a7213846a486f1272e25ac69544e1896a4f42023c0031a3a06e46a284b1194a00a41008d31179e06c43da87711a8210ac22f8cc71a761384677804713712f4e69883d7000634740dc8d45096232942ff81a9097212dc27984f509d22f4c32385bd0ba6176c2ee8d3d1a921bfc69c844b0de210ac62f49b997c226e25e9c5591747152439541c985fe0cec091812717bd06e63358d31000634742ac855709e613d427481c9037212348388d3d04061cec38083d70de62ebc1648c74837307245e9866b000634742ac84f509d21cec0dc93ab0bf234f438082030de62eba0dccd310cd6156427a873b09e615242748ca5005208040dc8ba31a821a4c3488d3b0b26113424c849b17312f4e0018d1d03ca085c10c8ca51a7a00a45e941c997b22f6c69880031a3a0f5c0e48be50bf208649d58ca5040219c45c64be589ea13a469e87010de64f4a0e4c66b0aae13cc0e4848c97b71cd469a83df1a012f6639a8d3497a717143e0d53f0bd21f025e4c41f08562f6469c41ff800634740ff80cd1a8a4dc46774b9b88562e6a3ddc17f27e9167637983db0685000e25a859d000507264e18d008007331c0e4808700063404169c17f1f45072668082d303920c0469584b905fe12ec1748d31068a1ecc3fa87bb1a4e0f5412a837a8f772f6c16987bb1a7200bc00181c9060234ac25c82ff09760ba469883450f661fd41ef8bc917a52f6e67782a11a8a329406780cd1a761a346934bc9848e2f6a0e4cd31198e0b4c3d987e70f5a120c0f483d70676048c5e48cff27f6049c6528bdd19de012c150918f1a8a34f414381c897c709e409247bb998e1edc42387b50ee207a425a803d0f7634f47b19535194a107c014804900d62f86269812317bf2f2467f47bb896a00f42f586130c22107c378924b1a910b4e16984b50b39000e25a80030b3b17442e58d391a820b566538cc68007000c3dd87af05a754f401280290056329467f8bd51a01000e69a830303d212d400187d10f5a0b4c8c781d31a7a1674a9e802f005234e47b18ca485a707a425a8001009254f4a9f8ca50ba234f47b18d3883931a2c69340039a6234d418184f509ee072419281e90ab6156425c84bb06da0ba4695834705a60b54001959897bb00c425b84bb010e520a5edc3d706f52f4e165822317a634f25eac4b5097604dc07f4bd38b8a17ac0f4953f0f831edc42387c0979f096c1278d40979312d425d9488977713a4a0a4bb9a94a1db25dbc24b1d412ece73e8e5904a639ca58fcb1f1c8e09247344b1f849a095c71b4b15a85608aa589c5e900520814216931d203107160e282f4944f019c30690bc93d7005c00e80c0938705fc1ef955f138612a40ce49db8a12455a4e7d0e524e927366138bc316b101d62958075218927262a58484938705fc1ef89ba93831d1c64049bb872606724dcc02903624ee403549a5877a512c1e1499ba0560ef21fdc1a107f640121b1c36506c512c610b84b093131b8485040e781ce03fa4c3d3ef1ced25d6af48e2092e705645e9496f881602024b5c33d06f60bfcaf644e1810e11fcaef446f89c211ba096c51902592566048895885bb15b416e47198e3258fa4b3c569240125962868dc492c71b94ab7495f816e53f24abc50d2219253e22a92e89293173484f49318aea42fa411c3f3104512062ab8480922709ac689490d84e24d6a22cc09708b1195e04b8656920f34cc04048ef85720acc04148e38e365232463c4951fd123062b48d42915f16249f84823a9b60202409cdc925c11e8636d85f916251cce2d581e28acf15ac4e7453786f205a2298c03123e113ae858827b0249134e093806a8963014c9c443fb8b9640620b9c17307f640cc10482071b5d0fee0b98da91ef6082c7c6417382e60fec0f881f31b950fee0b98dbb03f23f220b9c1ef03ee07d46e1417182e20a241438e0882e3395c1478df68197393473f82a11bf5030e87d8501221d02a64b989750e921d2c6148c2721d648ec36c866b0cf6418460e84932a9a3052044c0bb071e05ca040c08102e202a406584d3011223ac47c83ad11fe124c272408982e2) (q (ReplayFast.packedGroup 6 0x36be83f910a9b5336a477382931ef536a613e82811da9358639c93be9abb529c5c947398e961d1c5d646e9a2263cda057c0af0dd2093c6ae46e99ac23da2353c7390d4e1ba26cdcdbd049e36c26cbcfb7051e3b826c9ce0f1ada049c7384d918e2a0dba405c6ed10153586057824b1eb935767d882491fa5355e1bb8b849aa30fc41f98485010135260928d45a55e35146a4824b04b23d626a4cf6104a63d3a6a2d2af25aa096c7d2424d849a04926a1ce8b1ce2096474a428b81160a2c32ac6550e553506a118b29166a0e645af4d3d82a252a269dc7152a19090e04582429a73121469ac4f90cae121a699d195038d1d06082895710660f846f087409a6315b44ed4d2d8e8a2ce2442c885148534aea188a489a4f19dc9da4d1fa8124bfa68ec85f2a1a1caa68dc69d0be61a82689c6cb0e4d1ae62bb87110d721ca2686c74514e5342e98989fe9a132d6c3a28b589a03003400f80ff27f533fe1d38c96998f331ca06839d16bd33f66278acf12ae294267dc57b288d33de24e856699df0ce48e24ceb8d8249f25dbce811d4a092c7364bb38aba3e1c0b0424d976609345db8e69049b09641268e5e99d30a1c7ba4cdb944a1d145114cd997c62bd2666c52d1a2e41fca6c91b0999758a41574cc7a81a2cd2660d51f1e5132f615e8d90994f00c42989546952b2c7c54a4ca5925e060a651c23d246602540c244d58aee135260ac115028613bc1904a95952a38e41288e5897e31d145284beb8bea18e25f4c0190016026a5f3d2e117cb410c4b84be395e61d145784be18e8a2b325efc745151d2f7606980cd1c052f6e056915097b30ce4a7a4bd580be037a5e9cf311b2a083479e4bcf820a144c2b34bc980ca2c125e3c15906d92ee65d48b758e8a2e9a50fca1f073a0e545bf4a1f96ea0e8c5c4411387ee287a037c11300dd1ab617186ac9737204c80e4b7d890a121c33580a7295e1cda3f4d0eb0fd12156a99810523d105be3ba877b1bc22154b1c816e952b2c7c73e48258f3a209490992e093732bac1ba8c4692e7201c29b496bab062cac1c08b369293090432b915502ba158a406c3ad22a91fd654a83351581185630a8db906660c9c52147e98a521b6482247b5a44a0b245e387008c47188c0c1477fa5024134855476da092210a3b1c3b912e51cce027847f0dfd1cb618183011f811bfe04880c48c2b185450c8db91445185630a8b7706622e4a30ac3291b722df22edc391071e2d322cfc5c5040a40622cac5750b29108e8fc84230a0e143453b44e18d5e2242269c9cf089d06e60dc8daa89770fc404089eb0cf61232227c56b10e511360bf8ef2880317e419143d5992a06445ac41b983723e521a8c29305363e62139c27305c34b2409242d584ea4abc09241d38fda1fea0e4cdbd03f23f520dcc2051e9506be296903c81e7004439940e389ea13dc1904047896a13cc2748ca3080600dc226400384264eaa000c0031a1a07242ac85490e56331c0018d0d121a09c40008d31035e349c27a84f71a5a0f5402382ed1a56038c9de82131a7a347419183010d821bcc60740e399fe000c686804705da34ac07185590ab60dbc0008cc704e234c40d78d271a5a0f5404184b5194e34e4016890d03ca13dc2748ca50286049c52383770d8203cc52e877f0de6529469e82151a39011e69881af1a4e34b41ea8cc7096a329c69c80031a1a24340008cff09ee13a46a481b90982296402381428003000c68685590a920d440004047998e06bc69380031a1a069c02341b99a5a331c2ac84b50a9206e469c8ca70e5906e66a485590a921cb40018d0d198e049c652812304e24ef48fe8d3d083e57aa000ccff05aa00046968cc7035e349c0018d0d034e049c652804797ba084c67782871a39000616a81e5008e33fc69580e31a5a0f240dc8d1d06020cec3f087e309061f443c082d72a5a167c00081d283730b540f280471a5633fc69681af1a4e000c6868213042a329469e80272a5a1d8c3f4859c808f0b540018d0d037633fc69885590ab60dbc6958d2d198e13dc274812506ee0b841808d1d0426085465281431a7a06e4093804714910b860018d0d0376079469683c91a6206bc693844f0fa21f8419e90550de6049c69e93bd19490b560018d0d198e15642a4890d0e5507fe0dd81248393156417885490e5106e625a84f309d21e1c22541af800634340dc80031a1a07240d79419198d06be0d78ca5000634340e482f119fe009c0f28211043e34746968d3d009217ac0ff8d390856134c3b6848303a60c041768d2a83ff01240018d0d05e233fc01384b5210e107c17684d3177234aa0e4c1af0006343425a8d49039207fc0f28211043e34746968d3d0b821bc43c38d3d0bd6329402480031a1a34e4215861510c2120c0e9830105d634aa0ffc0031a1a00fc6a48ca509e613d42749077038e34e469685d91a7a1bfc22586f1041a2e6a0e4cd2d035e329467f80270006343425a84f709d2049c0a181c903ca084410f8d1d1a7a01242f585c10de2100469c9087083e3ce20e4c1af194a049c0018d0d096a41dc69c84c1143e07d41068d1d1aae34f20d7c0031a1a15642a481af05e207249ea8f448393000c68681af05e215642a4826d0e5906be0018d0d035e06e61358cc6835f33fc69680031a1a087425a84f509d23d149de90770b46178c69e8d391a92) (ReplayFast.packedGroup 6 0x322c63f8125058e4c7a36dcc27086b1444ad543e9a2b602fc9a68c2516fa41ec64a87a30f4a41f48978d3d29fe2fb47858ba4862b30f44788c44861f49ac90b8d5e817f02fc18a8d99061e02fc18a819309a22b8488c8af515961c241ce90a912622bcc1f48ae8862b0c3c4fd80bf1516041478f8ae1093e0c5456583ad16da2bd4558927920ca500a18ac30f151602fc78f8ae1093e32e44fd430f817e0c3c6cc8315017e0c3c21a82c9058e028438a85751e3e1cac5308b9700fa1a4cabb4435862a283405f830f02963c7c5b6812514c2028424f8b7114d212a41598e7887cb12547834315817e0c3c21a81590756064c18a818709a213c408d859b09520f94990951105922e5c6b34435817e0c3c1d687150aea3c7c5b6872b014210d416486930d0e1a445cb807d273635fc6bd91d707be35c46ba87350de6326221ac7150aea1cac3308b6d024a3c7c5b3928b259e0dfc65189cd086a18cc292939b0db6548c25481a7010236ba4e6c7150aea1cac330872916da049478f8581139a12a4abc882309d2252496481a705da36442af8a4d9f0e4ed24e6ca4d2baa1dd43bc8de122563ca44a589cc994701946518b4701d604141724cff9192200220bc4170d01328e02f82b31b25293624a849f18ed232600395c8856b15c422994bd056922de3ba80d68e1b0e9c2a1430f817e15d4187819323ae482c24790bf116e293461e870d188922de18780bf0326570c2788773a84219fa386c453017257648af91f68cff04940508ca30466387a187c0bf05863c7c18788cb119a29345068a61093e2dc453484a90e190c3e05f8f1f05860c3c33f8b33188a30f4a3a849f00ca314405a8b752b6919fe18780bf1e3e19fc48b8919169e2d1c254849f0e1b1c345908667058e2ecc2ea86a08e1b04940508eee8cff0c3c05f8f1f0cfe4e6c24784a90e1a31da33fc0bf061e23240828f1f0aea15c467f8c77190231fc254867f0d9e55e43d184ed20fa1dcc557855d116d33fe24f8cb980ca2e9e93a80b516eb1e9c3bd80d6919315d4387947525fe031c09280a1016a0ddc6ff430f817e3c7c161830f16662dc461e430f892a02fc78f82c311922d1c5ba8b5b061e3c845ac430f8e121b3c1874b759e3e2d1c03284950af611ac2ba870f22b621d497f8b27018e2d6405081070da202e465c920c96e302dc218926b172e20c494587ab29a523262ba8571119258443828377116f4bfc092430f873a11c2161c14b02a22cca05fc0bf061e2bc44fd8513058654cc429885b22561df45b883ab116e4a2c55e94dd153d2dc61878af113f602fc1d68af52a66213c6f08a8b020a49e245bc3ab22a6047436e80a7064a0f841569071298e1c042948ae0861f02fc1878a71075a343445b830f14e202fc1d68e291a190c3e05f83ad0e2a2dc4250953310b61df467f815907560dac1668b7525164acca99885322560c3c3a28ba6861f54cc429912b109e453464c8c2906621b44979894b020e259c1878edf00be4b045d44b758756454c94580a701ae018c5cb8ba921ae2dd267fcb712a66213c6f080bf075a066467f8f370e8a4a144e64cff976202fa5b8c0bf19fe0eac1328f4f256630941d583ad192e32541988b7099ff02fc1d68c9716ae06640828cff05ca03ac8cc8c2525de3b927a7d35701413ce613180a09e6f2d6c8be8c289e532c9c17b8c1c9e431b049448f2503060494050868f1ddf0ddc74e4ced8d8220f491d40bf817e1b040c18f251b5a4894318812501422d9e5cb807d056635b2325c54b0aba1ca205fc423058602fc6268c4f0e8a31448ad8d0517fe36dc59942c388462bc45f18af522b6341455e8db7151502fe5b3864b0ae2108c05f8d0d1a0a56ac50640bf8ae21284a998bbd10a6049441f912b25ea199c35782c3017e3bdc5d340bf8e8a30a405f894b19da4b42161c4a11a0a028c0cc837f05862f3c5848967164d2d9e3258423192a30943688a71066205445b38c971e122e9477781251e17199c77b4f09a9ba4a6c4b04ef785923bd60dd903b04ea3bc6045809d000e00c44004eef848e55aa5b3cd0516ae06645b38ee59fba2e92325c4230c9615c48ad8d0d094256ac5de8d09024a0b1c29d464ba2b6325c384839d0c960ebc9ab812501420ddc74c464b94e2192c5ab4b7d8a5a274c4e8908e8ee7054c384839f16f91c3629280810e1a271478c470d820a145c2bf840f0ee514ee1d783e083a7074c9fb44118a761c343b0810d082243ba6e4cdc924e93b7e63f8745190133061a28125194608cc6604ba7984e58bc5d34ced8c0e33b45d44aaf82a22aba76ec383073a31ba325c199255a0e6c1f387a3058e1fbc3254ed9a6ae049276ac3292ba502a60548c0a9a1b343453a4ecfa4fe56d2766c07104493ad63a48b5a9d0f12340404e81857a0cbc7e14e399d021d2471c4e8198da1d146374e6d894656e2734c19907c5395e082838f24d9391e27b92048d5b44a42a5854d1f0e41fc35685bc9c7331bc3a58c989c5306649424e2390b61df4adc45238a4643ea3dac6330f69083e24c820e9c4305642c393669c334174ae94e1796420492707c1911f8a44926fbc0b908e5044e0898a1a9bcb3afc722825b1d3d107622c836286330c6418d841c876f010c1db4dcb8a4e0644088813e9b8b03bc8e54db983da3e226dad07f0e4d36c67d682931de5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ca3a8c8b0e1e3c7c0c0944b18fe19ac8d244cf899229cc18580bf16b2395c3d1907d071e052c01387e312be0f0c6278375032e3cea264c0bf0616009c2648a0d02961d1c53a874b14e251d438785751e3e29a48da8a61017613bc29c44c9817e0c2c01383370992133c3a589d313a22d5c3878e57071e37843fd95d3024a199c97a92b9256e1cac35d854b21d226942a1d13716d608e438c44cf8992133c18544c986160cdc05f8027099251d42a191a10f2e15d478f8b6d236a049427795d3226e1fec33587788a8751d419b80270a861c3c2ba8f1f0302512c33587790ff6574c3d4d44302491e5e1c4838f164d1de66f091811cae2d3c8d28b468a870e0c1c78b3289930cdc264874716b62db472b838f1c320492264c74718a22d6c78f8d8f00ca270205fc30b004e02fc2648a730a86148c2648027061602fc53985431c7232522a1c54319320ee4a3a90370f52322a2a1cb6d1e3e2fbc4778c7f06f2145c032879704ca309a264c0bf061613242a1874714ea0ee4a3a90370f5229a2264c0bf0616009c26487790a47067c2914779861602fc26484cf804e1fba264c43516da3c7c0928747190213241328c2889930e2476a917925e502fe1858027017e29cc627815106ea0e0c2648c950ad638e464e80a906520ae43c944c986ea054478f8c7f0572019447a40bf861602fc26484cf0a871d2c53844cfa8ea29a478f87dd14c1132618580bf09923274267874b1899133e01380a90616133c3fe84dda0fa256a267c74b13a2274c1ba8389066e574c1ee8bed055a199c97a895b256e1abc35d879921d220fca5b8698899302fca3a8c9d1e3e13246228bff099e30f2264c2b9066e05441ba83830a3902fe26e84c90e9602fa264cf1f057227040328571093e037c3bb907d0ee61d1c628430b804e2964636851906162cfc26485430ef231ac8d088a39b6e302a3bcc0271352269c39745438992009c52c8b3f020a14644d489a718de1b3c1d3874518d6160438a8b6d0aea3c7c8da8c5b09d2448c39585430cc2318c4a493df0abe1aec3c684a91f0d13260138a59167e052c61a92ad1bc2213c2648c6f0ef254cc63547798e1e009c59f94751e3e06046318c5b0dca02ec29cc40f0922498a264c02714b22cfc95687ab11461b3c3a295a118d6318c0cb89308617009c4d489a7061614e463584c90e360ee495c44c994b215ac6368c35193a302c08386d106620e5425095330992259c5de8da3109e316c5c7808300be453431a82c50376477a29cc30b004e31b452c947518c6327478f8c0b18b6133e05c84718af614649798499081e1e248c08539099d0c2e013830b004e31b452c84711e3e2db462d8065138a1de489592f304ca302a4e2c083093e5752238c02718de1b3c4d489a714b230d476e87091e3e316c03289c50106199c59087270d9211c463184a91765271615988f292bf2db4a488bee92b715c43b94797820e0ca41c6879691eb127c06f918d25c123ce69e849f12b506062ba818128c1223618587e30fdf1d1c71c8c968fc732543a48c988ee705441ba816883c30ee40f046dba376058a35ec379024913960cb920a89bb1d1c53a44358e2a15d471040bf8e8e325a054c0a91849009e05f802711ea23ccaa78027017e10d4545934d1a0a336221ac02711e623d405f934d15e2128421a83ad15ea1374666866110d613942a385490a962ba436d8675157a58846db850f15c113760138435075a2bd405f934d17c510d601380bf11e623d456584352a9e2bca22ac4550cb110d601380bf269a2bc42b48434804f02fc01393750d7a245c48c954f09b91b6e2968d17022a0ea436e928b0a06552419244dd89ba1af405f802726ea0eb468446bd817e009c9ba814b075a1af436d87730f4641f45b780eb0f0314b436092890f224fec41e8b730d1e35423b9c14b2b6a3cda36dc02709ba1af425083ad029615c405a86b502de036c09282b70cce3bdc5dc46bd89ba1284013814b0ae20ea49ab81250d6b500c05a816e89bb02fc0139375269a2d5c0a583ad192e27444e9954f192a56d43d187a50f4e41f4897877b16de03ac8cc8c2529fe2e9426e8f0b17d9137605a94030566125424f80d5191231f402f852b0d790fa60dd903b07374cd413a4027817e009c1f4898b131a4d346268d0507350fa605f8027031e04443b942e5831e546a013c0bf05864d34013898b131a2ccc62682e5073731443a2954f189d0b96250857122b6028c5ff837f02163a2405a93471fd2313ca8c8c44804f02fc9a6802716ae12841728f211a110b9648c8917017e0b944468b5885cb456c59380bf269a2d5c2508919122e15c428886d10b162144429907d107e34f40928667058e1c9c35792b70d763bdc8748b090d320cbc8e74027817e15c41f48027078e4d5c0928dc9155d009e08a8027094215c41cd95ab174e141426e805f24ae0b92013c2ff269a0b0c09183c913a2274c64b8cc70e1249d405a87a30f4a1eac83e87ef107e228c69e8b6f024a199c16387272a9e1abc64a86cf2b421cdc644866b0d3a1a6424784a70c0e2e9ca268c7d28261bd4013806705060cec1ae87e30f02550a1f4c0bf0586456c05183e906fe1b6c29695192476469c92486b5010219ac84a895f13891b6e2b884a11d121b6c83d810b0f463fa42b3907d0a22143c69e89d513ae) (ReplayFast.packedGroup 6 0x19f6387873b0aea4a4c34291468cd30184372831f0fb633b42b7870f110219f4334837502963724970467d99da0184372831f226e1f7c08a93ed124a4adc874466998a62cdc0a5913f1892114c2498fe2862f19ec549406180c20c5caab86bc862f018438785750e560c7c29395792aae0ae405086931ce50a9e284948080c333b41e48061132a0a9c283870f0a860ef418b897b12fa4ae218bc70f0e7e12ec95c867b12420c5c4e54543859e1c3c25d94430cce4adc2a589d721d2150a153cced00c230ac5ae814b20461e8c83e82a718a60dd497042a799da30ac0308b5d20461e9c3e687a5225e1e8c83e838b029626541e482cf25c20f641eb82a717560674155c2c51e550a9e4f189df03962bf418486cd059a424433582ab054e02ec1188c8f1b2219f43348aac8fdf0aec3f74995824a01841bc83c9033a3d324b5c14b204616364db87a2859f1aec9c34061863e33b42b78061059e141c42592f528861abc2a582b9114a16341ba84a10b16214442d86190efa276c06d8c41017206d4624458d99da16343ae83c918064c44250832721b5229633381bb058a223c96f8f5f011602742d5800703c63b32425c3b9292a1d8e5f1874d938246da167c061048e33b4398856f13be278c6158389059e314c15c815106ea1e4c1938bab0376199c162874d1ebe3f5c7ad88a50c76172c425865e859f0ee4acd8763243608e417186e3276a56ba030c31f022233b42b7812506f20184b2182b9059e1d760a88566859f33b42c6850706f20c7c1e4856f180612842c590db1a4a2144193854120fa207c9888163203603ac1fb923d1881018609283790e6227844ee8c2b2c860e241588c5302a208cc55789730f2a1f243f68355059e0c0415282a7014e02ac05c80b10cd6323c3a68a93114e320c3ae806111e51d962d1862b2a4516361c1838918050f4e73a8e7f053e39321e8c0f92b6d0c7e67683d311a623541e886e5063e1c3c2ba87df22924a4a1e9c50d07a20c7c67683c90ade0f4c2c6857522d613941bf876529e62cdc4e38b4a8ecb0c7c67684bd06ea43fc59b86af1cae42b467e458da3420f421e9cc9d07a30c7c67683d111aa234c39743d1863e0f4c3b28ced232225ac1e894f30b191d961e9831f19da15145958e570f46186487f86af12ad151619495c523850f4e18f8ced07a60f442648c031e3e222460c44c981de1434194927b22561ffc1c482b907b911de077850d020e0ca493d96410f1658f462043d3886a0c7a1e8cced06ea300c1948544863f33b41e8831f14ee28440a583d30dca44fc89b8a6d0cd6022405d84a108ed0f4e676831f07a2284453b84bd084636dc521431f87a20c7c67684bd08460f4c264458d9656163459b44c999da12ec2648b2b0c5f0e3c3b244c999da440c19491c312421abcaa8872687a333b41e4852309920f4453b8a5102a20dd42b3c4a11a49132637283bb0e7a15840cf862e87a303bc1e4852319da12f42118c3d132a33b41e4831f0a460ab42b78c8906fe0f44601815106ea1e4a1e8c0ef097a108c8e1927b0d5e44ac97a87ff1daa049218fcced0ade0f4418f8a771422052c2b386e5227e29b426484531fc5159e676831f07a2284453b84bd0846290c966838b0ace132646988d509261274536931f14c90c7e1e88ced097a108c18f83d38dca46841e990f106fe1d9459b913f0c162f945a943d398a6576c5ae431f87a233b426483d312d61d945958329063d0f4e1e88ced09760f4c1bf876512422cac19491c30d5e4adc3938bc511c50f4e1e4819b174e0f4a264cbb918550f4667684bd084615bc1e88a7711aa234c26483b914a22ffc89b92530d3a123c2c584dd10a12ffe6768a5106ea054453b84bd084619ec5f38a6c932f4bd409244c98e1e33b446988d525710f4667684bd084603bc1e8837f07720eec61e84c9132b0ca49758c02899333b461e831f180605441ba860b112241f435787fd25ea132218fcced020e3114b20831f227e19ec4ca8997091e4aea1e8cc9d17fe32241eb83db07a23f3a644cced187a1c3c8db867b010231144bd92b8988b33b40839641063e124c6244c3d98a6586c6154bff8e36056457095810cf602045f1c71b25712ef608e91609773440c5ae4ba787b60f4479743d39e560f4c7994b7d8dca4b8c0c64b738ade451485a896496e3013c37f4b678dca0eec67a4ae99dd244447cf4ae1877240da55ec54b0cb12ac690e83b90a024812539cec51e220a4c7864371877205641b842b5892a0ad2534c0312a8a0272514cff31fda117c7f749d7955a4f82499c1ab034e04cc4998a9493a7274c79849d584ea35224e9c3db1e5927361ba83791e4a28a24d3c9a7148112ee1f984ba938b060c30d8627212a445490749c18cf602024d3c3271441257e0d6800d003e069c17cc0ff05f1256e961867b01021c6c36c86c121864adc2a793e111c523d671d82d48fdf0c9c1ee47ddabce04923cbc05f10011de65858b3507060f241de8b29064e072c6aa94291f1514e61fb8e9a899f072c72944c9aba60492185c4530176498c2719218817f0c2c05f84c914e62d6472b8de1109e133ca998c94899f132405f8a7306162d641c78e571bc21fec26785392342309c76a8b6d17dd14e626480bf16b2313c29c8423192a15acad5453989920c2c53980bf16b2133c72b87a7105a)) (q (ReplayFast.packedGroup 6 0x14615838d00c20f2429c80e50782067479d40e588c6001429c8c531856039453b806107920e3408886a70cce2ab41df82b9031a3f3c1628bab2762556a353c709000a0e342b7866d17e514e60028c2b08c6039453b838d0ade1c543df8b5d022214e497a86670d5e1cac15c95f50a92152c647880317560c9c43881cb0ff61ff48a686190612276c1668c8322ca588429586790d4e2532401c1bb058a4b7c4478fcf06be08dc17986ad81f2027229cc3c917e6028415f8e271d3239cc0bf82cb1bfe02e464784c9097a320ca17853881cb586c0724463800a01842b78c9b0a0e118c356837518ae09945b0814b2b52569a3f7c6af13b51ab6030800519361ab43ae8c568d5b118c0308005193609945b0814b0acd118e03080051936141c2b7846306ea0de462b8bf70cce1c541ec872b0e4e152c35784a10b162acc42880a70c32276c64391fb0172324a264c52b28d5118e0028061185e326c2648a7b0a0e0014030856f261e159c25080eb0a82162c428885b103e201423183f507ee321ca6b8871175d0aee33a93b4800b1ab41e482bb00091de64ed90490ee50aee2968d170d823c943c8924d100500163568d19100e1fbc1e48005249a3c943c881330c6225ac3bc82bb0e9230042f88c168ef31d245bd4005800a201c35687ef249a341c29687490ef1203e07c81c305e5201e3e686ac8fdf018400286ad0f9a14b41e486c11e4a1e449268ceb235e18c49ca87ef10074e6c2ba84a90d1e1a548998081126636ba3f7c3c9249a3c940998379235e1fbc0a592e10f2a41f46f08851204630b4ac88c1a8fdf0f249268f2502660de48d78b5f169a2cb458783270576127486d47cd8e2a1b0450987912186189c41e87270a9e198434793e11aa244a23b6c68f0d2a13aa396d02320ba1fba356c0050792434c0cd83c91e4a49340998dad06f2274a334c6c11e4a0b6c95b88ba800b0184002852d1a2e45fc1e48f2514261e448d7924d0eda534409986d70c620de41df81dd059619a41c880a11ce919a61e482cb077e53442b786ad0cd20e243e68f7f1cea1cb45f482e88cd3301460d81510cd11f362b7879321b605442518c428d5b2eb46168c5507020c9c356476d8f221b0438a8159107a1c9c9f0868f1aa2553a383c2c5024919b60a8866d155d10362508bd484eb0b0431641a584ea0d7c383404d985a072c5d6400580c20134002954b23ce4e6c2548081091e14942ba8f1f0ade1b0479289cd249a0494a6881a5081a292451e8a1b02a20e1c1938972881b15bc1fb88251006103451c8a150be3019c479440d871a1fbc45c910a834b06945224005809a479c03085f101de4e6c2478f1f1e4a493435e800529a210348c9806316f117c68f380ef1e3e17c43cc8f250fad17c607785f08d5b05443c9462d893e4702312c6310c5912ce3b68162834b28942b784bd14ce506c24f8825100621c2072c57d0a1a12bc312810709660ca436a838d16e61e243c5912b21de0fac2e6914d112e1864a8781a501ca0c322f8d12b217212cc4218c1a82cf03bc2b781630f3244ac85c84b310822592026c061009a17c43a485f102ce293c3848387149e05447928a33292219b63ca87ed27ed17c60b38a5314f205441ba86c10be21b748308a670cd3127469245f186ea05442b78a4507020fb67929225146e289445585f082cf059c3a4816707da0474334837506f23c945e646698dba1434077856f097a1b048d787df20c213b467593ed0306189c33481510c16131483e8ce710a216f42c5848f2412472c5f38c7a8cd3472c62143ed927614342b7837907da0544b0d84c507ea0fdc5f38c1b07fe308a1f6c0ef11ae30120b3c16707da1b74077856f07921b04792922520c2409409981630f3242e44218c3f173205441c383330be30aec3c943ff8c6214a431643ed87921b047929225204a04cc1f68c0116f60e1c30583330576201a1f6c4b32c360e34895897b1709059e62a815106ea586c4488c2d0d5e1b743e6404d80c21ab40268749119e234425e83c90d823c949128a33256e1c9c51083790cc20aec894906114c650bc1fb82cb1fa10136030897d0d59001628680ef0afa15bc2578625020e12cc19486d5071a19a45b987890f161dac40783eb0b9a0ffc8a6889720fa0c34a8781a502ce45ec352804d0be2053c0a68737000a1d8433683ec92fb056438a83c90d823c9413292250e4e4adc9f081330cc21d241bc80ef02c61e6489590b90966210c4bc9127182d25ee3ff87ee91af12cc9a1878a8d5b056438a84bd07921b047928265244a4adc39393e1026619841bc86ad11ae44a4830942f2836028474d46ad87923c94360922502660de439386610cb64adc861856f01de14344bd897d0b16123c6a381630f3244ac25989810d5a308a4bec0ef06f24d0c428497b93ce30b4894866920c232123e6d061244a1f32455c329064e289216cc2d90645220684b866281cb17c4072484187ee306a35bc7150d6d1c1e0dd8ce50c83467c17942d98a06362caa440e58d4a14342be856f095e1684358870710f21cdc3e8864105b2039442047d78d7a058a3e6cc5514f232143eb8bac823f047c455909b28f1032636a857d203a042c06444b38a1a12ca334c1070652450a18fc40f092246048e94061863e0f2403081150dca4fb433485271bd2383c3ef8cb71376) (q (ReplayFast.packedGroup 6 0xe1c9e541d382a2074cae94387800a010405f83c907164e4c36592f5024a0e1c2b5874918ae12cc1948c2f023a067c33f44b385620e0c0a8837912e50e1e0028041017e0e2c36592f5024a4e4c64d8c53070e1c241ac440b8dca44dc387933f195a483c87443bf800a01041c6d393017d0e2e0028041218e02fa199d5510d26241a161c15106ea147213ac9450249066e1f883f31d0d060e69e812481533fd47d6829b1de50106002804101523d0c2c285250b02060c3b394c91a1e206446e8d170c4e066c13a86bd02c22c8213ac14b25c258443cd877b273612a45cf827518ed066e0c188dd0a4a1d9c2b88b09168e0b04316877720fa1dccaa58b328307060c16186c103350b0e0c195f708162d3a0cdc19b02962e6cb08840b1839060e36085850a4a11b4912819b0306246448b8b5b164e2c2437c8ec903ba0ae40e5868b1ef9066e97a86bc83071efcb088c2928ea3072072c38f112502a602080a90a3e46bc0c180e50ad63ea41f78b6901d60f24792924d066604cc1bc8deb0e9212ca0c1c0e51b8224b43a4892681cb47240c183c9033642349c9833301ca508c1e08f3283073ea41f7891b162102a6002804107921b04792924d026602a436e91af1a324184334895f0a0a0b0c2b894910f2a41f46f0885103060e2c2c5874928090e2e5ab8a71220231320c1c6c12a3202044e240a987923c94926813303060ccc75a814b29221e546f0902301510cce36c895b28c1060e1bc8b57184a2e941c5872c82530e2cb1b40fb8d8a03ea072c0e5134d03ee6f780fa808300140208f4322fe15d45b1939b0d823c9492694d101422e5c03e8d6d0d2a060a020c005008204a43a48333239231348e487910c6618c47928ba518fa2fb4a6885f0866724541e4819f06660e34a76897716210e363608915079231344e880a9023a1f7c0c1861b1e4a1e3466043338792067c48a873105fe0e3419984c506ea0efc79d44c58aee147c360898f22150cce1c68c4d14e205441ba83291e4a49345f694d10ae225ca18acef305423fd2094c041000a1f3423b81290792067c8668749184904a623b8749098a0ae4538810706520e341ee87fb229a21ec9268ba4808300140948315239201046e08fa907de0cca020cdc10082315218ac315192e31442b8877320fa2144439883519010c565b285970ad60c543b9907d10a221cca998a61119a232c3f44315931a0c522cbc3c921e60eec054837f189a0ae4538815106ea0ca428e40fb8d8a03ea094c00508ee04a207dc0fb0b2e32941e545a1817245da094d593192e564c09487cd14e904a62b89593025111de18284768a8b1b6cae944c586f224ea1f6c4e328d90cce5b480eb0d7e147c2b591af066605441ba91070f3244ac259838107da144c93d44b38d7e15dc28f897f22150cce35f85770a3e2664885412993b224f413286c1249a30a495b872717521984199912920c23202020c57116d203ac883907d0ffa1e648958795229a0dd47d480410d7e147c53c91af185a49ec1c0832922ea0f7409481f10c6e2eb223bc71502b24f842c3857702b212d45b48fa900821afc28f86b7206a496c324948b225218842de4333893a369218ad519247619ac4c587e90629040e243808081cb0ca41998b7a80c331541198bf4800b040c072800507920e4c24784b30a725164002810301ca0f241c984a908ee0182259c0e50792040c1c983db8aea2db435e80a107b511deafb8b5280c303941e4810300c200141c9848f2c0e2d821adc0c71df10d663539552820703941ad835922fe00141c880e50ade3c7c0818a5114ca05441ba870925c219b43cc812525ea42e43f74103800a03bc23b810300ca12cc1eb92108207001462089bf137a040a259c0ef09650d66072917f000a01841ad80e514f6143478f835886b703948bf835b01ca00145b68f1f0d7a02842628a652bee127c53684a91d3913160728b6d0d7a03bc0b18799217257144ab435b81ca0184002917f14f615141328c2e86b30014030856f18ae29ec4e38c86820756ec1c3870902a20dd430587950fda0d6c322889106b21a943cc90b9112e15bc28684c50b9a15f435885a110f21b4c3e887372a8217b4081957087b71c5439586931ce60f6c7454805871a0e1c60148038cce2c84162940888c715ec92840e588c61d2407247658a9e44c2356c49b1bed039600280e506f22fcc33382b906ea314c38a89df13c6118c2b784bd07ae4bd439586af0a9657dc6478237190650bc1fb89db1f8e20ec3be82c50c5a2eaa11bc4a7129e2932113c1bb058a089c44782f325be08dc356422785c604440ac81bb058a1d94447823906be16f48108d4f031a187ca1d82270276362a320c64105e91fc611c82370b7a008c373938e838b1b240e240e588c61d2407245398296054459b40e588c600140728b5d0296204cada40e5800a0394231857d0ade12bc1328c5302a21c241c382b90cda14e45f98a7725ea1abc40187f10f2a1e643fc90b908a257d44ed8c8f190647ec2958415094e05fca9d8e26900700142b7846301ca099462983870e1219b45f98667155a0ae40a8811d0afa12bc7fe818d014e1fc43ca879b0ff21dec22e47f1800a03941328c530f3b054497046a78fe21e7469e453988c60e1c3848151000a182c44887950d5e1fb497a955317e50396231874908c6) (ReplayFast.packedGroup 6 0x58c07e816d07920e4c2ba85810e1e057ca2586e50e1e15d41e494330cee19cc1e7416382ce03f40b68163000a0f240c083750d7a31443338f1f0a161c9c1c98c430d5e123c25483f724d2312a0c0c12902ce03f40a5816d02c600141e48f1f0726123c25492e12c221e543cc8c8d189631eca608de1102e142caed83f7054e49b453780eb09c6149c8ed88268253059c07e814b02da058c1e4825f0726123c1ad81250d7a0afc21981291e3e0604a3084a90a4e14045fe8c1d182623cc43b82a682530014195812886b7555c12fc0fd02da0f241c9816707824eb412f8c0506ea12a405a835a84bf03f40b683c90726059c9d680050656408c3d3882d04be0dd478f84a9016a310c1c58c4a84bf0f241e08fea82cf059c29383db2af1059e5b68167057210720b3c3c901fa05b40cb915109de1c542ba872b0b32058c02080bf16da50cc0b340fd816603f208fd1f3080a372a07ec0fd023e1c3c2ba858104be45fc0af85272af210d437281150fbe4fb433e443584be45fc1e494610dc6149c38785750b02057cabc83bd0e7e19cc34283cf8d121a343929443276a227449942d7857e25ca12fc163008202fc1e4825f06ea054416b947501021c3c2ba8c9d28960e4c33b86730d0a1c943578891116a4ed216bc15106ea3c7c0b18041017e15bc2ba80052886049415f8aaf0f3242e41c1897306560cdc3778d311479097e1e482d70aea097ca2186bc85af51d404086e5193a0e4c48587df0cf9097ea3a8f1f0e1e15d40029443024a0afc12f82d707ba0dfc878873f09de55e4346906885af0caca6a425f824a058c02080bf0ade1fec3fe918120fa1f5c29b80ef0a82292452580b92b8103f621a811f099a3c7c15c86bd024a058c02080bf000a097c07783370fae1e6483e912b0ffa03f41c183dc84bf15bc002850b14a60e0c0a8866d0ee608cc4b9870b0f2a1e643cd83350656097637787ed21721f1c84c83550986097412f80f101da0b5c2e483ce899b047c0b18041017e3c7c97a86af000a133407783372096255c0a8883b0ed603f2266c56f14a61de4533411f823e2db42eb411f823e149c8bf84352af21c542ba8b6d28ea12ec35e80c70e5e1cac0d481ab0d2658d221ac5272af2123c8bf8f1f0952133208fcb6d023e107635e87150aea0f24132872b032e0e4c3498f2c823f2db409285750792047c21a81970726525c8338bdb09d21604a3a868d083a579a08fc11f16da059e35e81631e3e50bc050816728363a6a2ebc2bf024915861dc8762823f058c02080bf0a4e058c78f917f2af22d1c24784a92c0a2d3a07ec11f14a5022604480bb01fa1e9a266cb552c0a2d320b1d1c902c5132e91784ca876f22841b641638a3615cc1e48b632c16517c2c9848f0c921b2c9c983b729321334899909325ea455433285d71b9a028409286bd163e2a542b082cb01d6058c3cd877b023a146c25a85812326036c02f80a7162a0c640c646498a3615cc2c9848f28be0014324832b066e28fc36592f50d7a4882334c6cb0efd192628d857316c6001436584cd21264bd42eb80a11d2e1bb4749464580ca019c50b4637892a254a316c14b118d189e2b495aa8c431c544eb46158792185230dc49529790dc638d83708b3f00a42cf460b804e2b5a21dc03d08751546253894e8903154424045f18e960012020c6eb0081165e33b86730cf602042de4585a47619cc33b9519010241fa28fc5e32ac1139625e8e2c898b1254a82447b8b0611ea1b0c24706c112ce1c88aa887ab07d4a52408f8abe023a1c3c4990fa905de7c28eed05423f9208fd2fb188503f6416838a81671d1c002c005008205dc07e80bf0a4e454405983750d7a2db462740b381fa001402081770166309c05f85890f7e0f5207ec177016601048c2848f27263c7ca2f84b323921b2ca4c928125ea03ac07e925b024a1f5ca8182bf20fa1ff41c3811f07ba0ca49108a6c870f48846104183816a02e45a9411f8702201462b40e5a2be5762059c1770b1201040028575016602fc78f85270b26454463f848f09520f5464580b505725802059c183070e05dc28d91c9016612d42ba858100820f2407283750d7a1b2ca4c87df01fa131494089e918ae0b6c08f903481cb060c1c391c902ee01041e4949901d613145b0857101ca29ea262c6cb2502526407e85752a06139492d4183870e060c64e804106ea099462b418380820e1c0bb8c9d239229ec28d949901d605dc2ba80411e3e164c643848f0572060a08fd25b0e2a047c4404387a39205dcae583870967251435e438782ee146c2ba8593091e517c78f8041057257dc5368c79030701948c9417780820e1c0c18041000a0f242b58177189e0dd40a884a125c238e43cd907d0ef621444398c7f0572168406d8c8b014e0c5a0bbd1c902ed0efe2c186e729610c160ac871b0772560418292908717114cae0418382ee47240c18731008200143f1418382ee4724020818302ee00145ac8c9902961f6c61390230f4641f4a48854317dd060e0c1874900820e1e0bb8005239232520c1c177008200144258182870b1c6c1dc95810ec5060e8e48c9882ef01041c593cb02ee1d240208387077e001405f8b5d18a644043d1907d0d964bd40c14177877e0e1c1c58005008202fc64d8b6118ae04141c28375179e05dc07586ab093a321a1c3c38b0082)))) (q (q (ReplayFast.packedGroup 6 0xe0c0c041c382c602cc0268005066e048c07e80410e960494594837902ce0e249c980bf030303bc2a2416381660134002833701fa1d2c3a3812502c6099464e835a82c7058c0b3c0b3024a00143a580fd02ce06041c48383180106060268005066e03f4ae987fb0ffa1ffc8a6907d2256060469e8c0083031c3c02680050a320cdc09180410da2041c91a927b061a02fc07582cd0aee4cfc36586ab09aa44cc1f78407001a1ba20b3c0b3024a00143a3874b009a0cdc07e835a82c702cc026812300824e4c05f80ef2c8602cc0928379000a1d1c3a5804d066e03f461683890a8902ce2f8804d02460104059862f02cd02ce05987df030203f4002891b0e8e2d7c95b870f02c5068e7a082951e4d06062f880b304ca3274026812301fa0014020874725ea315435786cb06ea054444880be82c7165ca2540b3800a1d2c0268163016605441ba812301fa01040c08c2d0cce540c97a84e1017d0606026816302460104b0d8167928a02fa0b1c04d000a0cdc09180fd00821d2c3a381630e1e429405f862f25ea1abc8e18c0102ce2ca20b1c0050e8e1d2c0268337024603f40208c55185a4bd4aca86af0aee470c05f404d8be200143a3804c82bf150c09241339f663fec1488f94809b03f4099815f02c60dd462a80fd0296013415c95a7016a1e9c3bd81810dca03f489f825e8303264c4c783c9077a4da20b1c15f071e052c05a88130a65057e099804d01fa2d7c07e804d166a0dd448e891b0792067400282b902be1c3ca258f2d0cee19cc34593b51e69057e59a838307922ca41de8dec82af56540924133809a057c07e800507921c540ab837902b604cc08a82db0fbe1f6c5af89e513ce51a45fa814b0a1615bc0e295a70f46186432081c30fe24f7c2a79594826701340ab8379026603f41e4819d05720f5c155812482670f2409980fd000a058c0a595a70f4a44bc2a18bad29fe30b20b1c54316bd055e02680fd079206740af815702b651fc8e48f3102c604548b08b5f13ca279c1c780b51e763b2c0a691f11c4d058e002832b009a03f41e4819d02be30946168b290a16052c05a82b91d963cb437786f3018e426479e913f01d6088c923415781fa0ae402683c9033a00140ab91a116be2eb41c7814b016a0cd492f4157a8ce3cc2026c0050e8e01320a6c1bb0cce0b1413d888f011606ec0b1831303aa4504179404d8be20132030c15703190136030804d02be078412e8c9d0299053e9a98e9e829b04440a7814d0611053e1bc80fd000a0cac6008151239230942b8850b0ee61e6437790b9213251c40758180829b0afc12391c901420794123814d1c9e06a41088333156a08f40799154829b0de40a681510706074a0a6c1a31c4a0de407e8991131e30046268333071207442b78e952ba63a3416b865d0a8a1ff40bf814d029e03c43e28dfd0eae0a4c3d694ca84bb057c088825d07762d9c4ae937116f90c2615f824720d1078603083b9177a1c6c0ac8743079203f40f0804d057e091c0af8309070a0f0473a8e4d07a60a4427c8e58878314c4043907304490e161dc871b177a091c39e84ef079203f40f0811107a247c400283850656059a1c2c3b90e361cf436f81592b02091c57095210d0e165c0e08ab486132ef412ec0fd000a519c12383c905960afc83441d383a614d416b4061809a03f41588379048e057c002830918aa12cc0308151070a0cd419594690a1615bc3368aaf0e161e543cc825d0f350e1607e830906b712cc1ad8c548613099407e8379048e0014616832b2ad101362f8804c82c706ec0b18faa809b057c0268c9d04ca03f45fa8c55096603f4a34856f000a142c333815106ea03f415c81690f261e543cc83350fda42e439c82c503760b543208231059a0d52154cfeb089a3cc212fd173188d0136026815f01fa0014154812504be30041ba815107060ae445294670a39097e09288a52392510c97a854b0d5e001419580fd070a0dd45c28c4d0612072c12f8815137218640da8d31187d0e1615c8389000a0cac1ee87fd0ffe41f440b879d0613001419580fd1326263c5c28c4d0396220c12f8c3f046e311a161c1cb06110aa607e8005185a3154259832b05720b0a026c15f009a0492113d3b50e4d013600280fd02ce0cac0ac83850b0e03f44f289e725ea56541c482b90a9615dc64b82270d5e03f44f389e5000a1ce4026825f192208dc5138c8484bf0ae41c480050da202e48b984c50eea138c9b24181a47a305a0b3cc2d12ee15820b1cecd2645057e00287470be203f453c80fd02c6283c387814b02be28cc0b386e52342512c158838f227e293c3358a6b04660aa20b1c0050e8e03f40c085f102c6097c07e8a41000a528c07e8a4f07020d6eae987fd20fa34f20b1c0fd0be2058a12fc15f024906062f88c9d14f1059e0af80fd146629044b58a0e82bf00143a3800502be059c0c0874b0e1e03f446788d1149e097ca2586770ce64ed497a425f81fa290481184dd0f45060607e80050e9629e20b3c5f102be03f40b6854314f1057e07e80050e9629e4507816701fa00143a58a4f06ea327452086d12946199c38788cf008245b497a92b708461abc35d859702be1a6430386f509ba221a0afc3c9058a067c0af4167800a1d2c07e8a0f02c729e41e4852282bf185479840fd800a1d1c07e412989520e4a07ec1670252) (q (ReplayFast.packedGroup 6 0x33447e983ef08090aee94482ba876b3f540fb8fc28577151c15d82d509d6022c15c8f5b076a151c01686ab075a163404e8007006236f410281eb1faa4e8c7be43b5876a151c15dc2b91ce60ae4362802d007618bc15d809d1f3e00440438ee92c6a0a5c05a80b90bfe078c7e783af15110aee01d88370e4e19e415d43b5805a151c1da82d48a8f1b1401686db0ce619ec33b86510e4d140e0678ee88573151c15c86a11e3e140c01685750e561c3c254867d269a01f438a864f0d561a042ff83e107ce557c35382768a07151c15c86a10aea1cac38784a90e2a00b432786ab0d0217fc28186a70499151e39386c10a8d1be69c68a988dc323fc3a488ea8a8f1c9c362802d0a8e19cc33d86770ca302049da45478ca2151c12685fb87820b522a3c6db057200b41da862f0dc217fc2fd85fd0df2151c2a4928b07ce08b4a22813524820eac0cc46f98e5621ac281c1bb2a1904d609d81350a051b86016862f0ca60ae4350868108fe09dc00186df8be237fa36dd3af0da71b4c3a5874915f51b4e57b874715f11b160d381ab05a91afe5518a990e962a8235bc8f115d90f060dd80a0857300b42f987270d120ae41e08673075a241c35581a727690f062ea802d0be61c9c1e086c10d6d1af60d586531b691ade31c8f1f0ca30adc2c6caa3099b4e7c55243c1857200b4266802d0d120f02266c689076a088431785d6876b13ac355808b013a001c018928b0752200215cc02d0d1219f431982b90ce619ec48383b507830b54126822100764cdc26643b58baa06ac5b58615099a08841da42b98cfa00b42f98aad05721604abc857509d213b439586510aba1c5434088f50b1a121c10a824d03760f0215cc2b9275d1aae16a865311e919f615c867c8d4f00ec317867f813a021c14045d78bae35ca33ec2b7153119b67c9845f1f2119768d0937c8c93091c8aa46438ca633c4a8a92cf048919060ea8eca8c5f099c6c64117822e063230ac0c7243a4df2140c2811dc209f476b45f1850e3942140c28119d117766c382811b65175e0698e9c8b9317cc2ec86388b1b4df4329909d2be513361ee8dd301a2361a1edc4cd1d950f4e5c78b8b172651045c641fd806a4f72016c3d31ce60f4c7e1858d0d321a747eb8fd903fa0c1c9e4843b1f3e091c7e885c90e4e40a417882ed10de3c4c7df8783005a0a6c1ed8ee91fc236f22c6c3d303fa1a6410a8f7d0aaf3f647398307052a3e7a2a7cd3f13ce26b43a389e287a70f4c34c444d8122113229bc09128ed01462218385033601ec03e83e700aa014409d8195095a54a424685571b1244a45f543d383fa0f4c29b82210d3a00d49de85d908860e149d0807b00aa0144944844300fa153c2938cd317d5153e256848d0a8b152c2ae872a8a6f14dc1e98277286a14d22a1cf9b1f221304787453783fa08541e985359d460a2472842778a6a35ca126c277049914d60668dfe8a4701ec03e852d1b11082e10581f11f2914760f78dc689c3081c7c444dd894e020431444cd819a36521e9c1fd0076519404e808704ff365c14182811e0507f627583d303fa3d6c13f8dbd04023f0a262c1ef1ec907f621a81fc876b4c2c27541fd84fe07f46d082071ec907f613f81fd03f6371a13fc4eb076a09fc1e98dbc889b05fca3b443589d60f4e01883d287f73ff44ac8f3e84ff0ed416a84eb011609fc9848dd884ff0ed416a84eb011610d4123809d004a00c401e8da11bae0fec31e85cb04fd10d609290810062095e6d082571bad10ce0d8828f1b0d107691990a728ee0564844440b90c61ebca9f4407883e10aca958fd0876b1a6427583b50d39101622f8fd087bb034c0668efc876b0ed416a82851fb20a84774829f1f9e0b4c7964285850a0a240668f02850b0b5414482851ffe0b4c7a043d187a23d2a1edc1272a590ed61da80a087a33df412b8f96876b0ed41e883db1efa033476b43db8bf2077c00383d3a66a0b521e8c2d5286a3df47cc828d1f1e3c8c169c08b05a50ed602f82250c3e10ec1da81a183423d6c0668ed083430f4412381a10f6e1ee42e882d507a60f6c31d865f019a3f5a1edc727011606ac04e800f27690f4e7818b171e010f467e880cd1df50ed631586330c3e091c16a808b00ae21fc99080c1125612a41da82390a76027401c82f3038602947fe8fff162e3d9a1dac1ab1c760ed402683e10b7a34fc47c43cf90be1c544a443b78ca60e36131929e8713086ca1a4385809e01ea1c1c5ff0ca611fc9be816b23421a021bcd0a50f0d09b62ef826d1e890dd613084f886b71774903433793de019454d433596760e9c6304313981a072c5c8430998d60fdc62e42d781722b520e1c1c305570e0c1c88ad084bf15d4a05425d94aa019c50c41e183c2282c0338a0283c3018c5e441d5816a02e459e41d387ee2b1a0e8c3f715cd0716326909d0c8609120e1cac5073a2b720c0ca0d07ee282a0b1c45302c5059e7058e2b098238ca0b1c57f10221e8c41494ba81fb01940318b8a81671c7c1db404d8dc20b9c381404181720e2a002c5f1009a058c082814b0166059c002870f0dca049439e837f0b1a49b2002c163029602cc026800501fa1d1c092804118aa1634880416782ce010602681230082058c317838c82c717c40e18163016601340028337024603f40208b1d123a246c1bc874716be46842058b35017e) (ReplayFast.packedGroup 6 0x79e1788f130bd601241f38fc30de6049c5d58611175e288c2b58867031e1dc458681e72bdd01fe39384eb1eb60284123859f0f6e211c203807e83e3001449c87c50ce6349a0f7c00b01261a62005c093001636ac7be81ef0d12034c7c941ef80163e640498f7d1b5601540f78e512792099c1418f7483df3e5c1e88b171e95002e944800a83cf052c7674025a26e1f12005c02503ce1a2400585d683cf009429a800b804a002c9e48267007619fa0e4c7c503731c9c0dbc6bb0b2d0096049800b0aae39cc3448fd31b7a00ec99b85028017024c02a800b004a375c06990090d120722012c09300aa002c0db802507c100f614387bb1b0d00960498055036e0b542759335004a00f40dc81c90d12194c71d83ab27ea0f720e4c28509d506e66d082571ba2172c80c87b70f72197c22f863d1ba61a246ec41b78d8a00b400289390f8a175489a870f26aa2e3c6598639263e2e343e280051722159cb08815116060ee4988400b85aa13ac6de8fc303720f843938fd71eb6172c0168005266a00a400580391e26049c0db87ad0f660f543f38fbf06761aa41af8f1a83733f5c362802d000a2e4449c87c50e4e175489a870f27a232cc7e8863908be4c7c7e98b8d0d123f64150917681f707240f981f11ba901560f381ef069236ac01a8d231a42024c7be8f970d8a3e241048f950bb24ef412380550dd618c403e807b0a4603ec00b86f722523d8c7cd863b0b8e197c437887d20ea1acc352854305d63e1202ac09303ce07bc1a48dab1f123df41048f9501263e5c02a81b91a3610fc33640558bb200d46918d2101261014221807d00f62544791805502690d2604981ef09c23df20f7d28903ce024c1a48385080a0ed40f981ef1fe200d42ec93bd08864e8403e807b12a201546a981351e610ed61a48405076a352c6a680350bb2110c03e807b12a2015409a8f2c880b346c350843f04710e1604981e706920e1420281f303de3fc40dcd3c904ce06e2202c38506923f0c01a81f71faa204c04e43858692346c350843f27d607bc5144349869207c428e43499b7a07d47e141e78126079c7be8f4b03f63e220f3c09303ce13147ad41e783d2079c7e141b9806a1a2422183850575068e365878682670a7c14e8ea309f237fa049c093058e04cc0d187270bc6071c00786bb034e0eb4a05870f0b2e4f142a5865923fd068e0998093058e1c9c2f18f4505da04940dc81a3145a0c749e2935f0ff6287c72881f51d15068e0dc877f012504ce04981b91ca2068c3468132834706e413c8093058e08e47a381a317a24904004894110d5068e0dc80931ca204ce751829f0f05024e049813304c20b2a099c727012606ac0dc813303461c3c2c2872b0d7e15940028b911726144415684a11ca23a7455982a10d1a3a8a0d1c3d3026704cc3458702826706e409986950e0504ce34b8239125e39446b981eb1c7d024e0dc82790596024c074c1a70e4e2ab41e994430b0a15dc35f82ed000a36445c78b910eba2e02049c7f1037209e40d38727155a178c1788133006a507402782ed01d201ec35d8d910126165c89b91b7138610da049c52b0d821b2c13c81a70db6153c002802305be024c11b80c7022205044e1865106921a343c38404826706e43f881a30d16394441289c30ffa07e409948259e7a07e46ca41a383461fc60dc82bb0d16565c3f881f71ca10f4e94487c483733ce40dc94190e4d06e69b582cb0e4a2094335868b0d1a19cc33d86770372241c6da801b001a02720dcc90728861c9c2bb86af27a206e4018809d00364ed20dcc1b908921afc00283d2904b4a2441244178a52567c8628416904b1c9434587030f89205689b85d512a1204e22195448f4317fc678881303bd1c063d087010a5201f2409c011234240c2403c03127f91fee6d987fb1b55015e02b86fe8ffb36cc3fdc2911b9d1f1e3fd87fc8e071c0c3e38ff103d23daa402c057264109461288da08fff1fec80187fd885a37423fdc427085237523f8cdb11f111fbe258868b0fb51fa62df85c51ed909461288db28f8f1f1c38147e39f660a647fd47db8fb63dac6d0820d1ec91f6e3ed8201040637523edcff1040a371a3ebd00d1f660a6c77f47d58aa6156481c93a92756014c03d81150882425a3e3c1f703da3d923e2cd611ab91efe2a38e5083bb07740ed85a3000e071a3d7cea31ca20a5472f47258576068e32889c3034508e62028ea0802b21b40ed81dd047242442d1801483731c940dc479da01a0a8477f4793891a12b23c1ce990eff0f7c713477983b6077400893da8eef1cec848950c8ee740dca86873e8ecf270c71347258e4a07b40fc8da08ec73ed43a1c2951f2d1cf676882511dc11ce62e282052636167a396cdb31bb20a6c6c347259ed637540f58f948347068c79146518e4a19447cc82911f6d1c967d78fff052a3e3a38fd3e7094e54c2381cf951e96080c7c4467da7622574a3b4651853e0a647ba464f891a22fc25645479d460a846ff427984f22ed2202ce9d08be3a6a1a8d0710bf24eac78080cf1bad0aee15d8f991eea0a6c76b42bb85760d4414a8f0285773edc1508ee085733ec41288f68805b0aec2ba872b0e2a1c9c15c86c5005a101435084a901021aac2f181610bfe3df4739803b060e02747cf808705263ba2202c02d05720aec2ba872b0e223f5c36286890baa))) (q (ReplayFast.packedGroup 6 0x8e4920404b802a002c10b821903ca00943af804b1eda402c7f98dd7201e00a43f487c08097002c0128015058a012c4b182ff0432049416481e50ebe01747518de51d1616fc2f486f30c2221943f3809310320142049c6db000a0d040f88e2680bb0a0400a404b802a0b14164800b004a012c3bb860103c6004404f823d15c2089a025c015058a009400588690cae049410b821903ca1d7c04981e3000e004402e809f048241642468ea31bca3a2c2d285bf0bd21bcc3088865108a012c34b82770c9d024e012800b002a0b1432b8125059208640f2875f0b56179c3018601071a12346f28e8b0b7e1bcc3088865108a012c9228051833e389a025c015058a04940058219004a1d7c6f28e8b0de60b2415686db000a319c2d08754802b002c012875f00960b1c00a87ef0bfe1e843e281df002e1af200ac04b0126017c00a802500a224ac008833a80a3017c0128263058e0144005875f076900560128263058e0144005875f002a0ed2049c0250096098c16380510016024c0748537196a16ac132952681d3012c0128263001603a49d58d7281d3012c163802504c601440498697001616ac301860103b203a40fe8009048a08e68a98227833a389a0fec07b00ee110408a8b190e564e842a4909681d3012c01282631ae5024e00580250ebe4ec49d481db002a32c46ec8caf1b0e016ca1482a31b9e47740cf852d0fb61f12028c00b035217e48388695274a066c00385d51462250411c404b801600941658779155a012c0ef8011230e08f2025caad0b56461c11f4025804a3a84028800b004a09e4108804b26e20d22028c00b004a012c2588d7280073d142d180028097002c113802504f208440258051058e07f4053805f01d2024c1068ff51f5a0a645e982a90339024e80680930fc507f613c80e90fae083405440518096002c012827904221a5c028805303fa00d403d8003275214ac08a84390c022c64134838480a301443964227804a002c13c804b044e35cc74f8211057207741a881df000e4adc0e3435185fe0f2413c90771d3610ac2df85a30bce071c01f8e131d164d4c093833f1012183a15cc025001657c413c42278352445c7a285a30b4a089a025c00b20e2066c01282790bb217e40d487271462058455e93b4804b0284162804b0142002c01284b10d1a4dc46eb9009019e3c02012c2c704d63db41238d591ab6002c80782b920161a5c2f480251bae40e440393ab275204542208d8a804b081439c86eb0f8a009418ac6e52c510ae634a83512011012e9b5804a84a323240f1404b8016012c2ff8251050232d2128c04b0d1a002c258831504220b1409282510e7a033c15c43158096002c180c5ff1192077a028cdb300a23762025c28106021a5c0058315010e1c7c33e804b076b1f6c1e940518532014218ac3010d2e0ab400582cb04d60c5481c880727564ea401887d5022a11049d083858e5615246c5431580160c54464833b8016076c0ef86e7226d0c5646482470e5a077c2f38315201a3dbc39c82050dd61f1218ac247062a3bfc7688205162d0c56123829b1ea63ecc39c86f328a90c060058219050b23249d2400b80160a14728427792821caa116c2771ce500f62878cf6801700f4142800b045a1a6412686a10e6639cc1438dfe845b00f4116800b801600f414283010d120c0e29a8e72860313ac11082bb8bae39ca116c22d00150a4601680050d562ac43204285850a0f040054285807a10d4005803d044905de1ed8f2c807b00f41428e5082670a444e18ffc809709ac839403d850a3a8400582c505760a1401e804a8127270c79e40518126373a01ec1330079012e15d828500160144025821d02ee1a340f7c1ef1ae505de0058051050a0aec025821d03ca0c0c3ce85eb0b7e0c54379861110c2120c9c1830102ee0bb439343039b0e0a846ec404b858a04940f28de51d1637fc02587e90bd61bcc30881330a8e218474c924109060d7c8c783011d090aee1428ea105760a1400582c5024a014474f85eb04f208740f285bf26a6184443084831ae64e0c745830326be270c78b42bb80160a1413c821d06760aec1a4c68d03dd0cee6d982931b0d01460058051058a0284728428580160a06af1870684af3ff44e18f3e80a3014400541f18246067a0f7ce9d019e37fa049c9c31b290156123880c80a30b1434580a11d460a846ff829f007b1d9c74c400ba512024c01e8699001619ec339867701020142005c093007a1a640058055005a1f1439383e1086a0bc41f386cb03e6009c03f862f1ce617c477f8ec71dae3c0477985eb0b7e03bc37986111012167203fc2812c6901463628226807b002c01e85f3087e1a24049843500a21a9c11c40518be610fc34493ea807b002c049869d0886205400580930d3a015436287c50baa204c01e8035277a4e84028403da61213aa005d2890e4e07bc005805501261b1401681f1007a36ac7be80cd1e463b5c999955f07c100f601e809300aa002c0f7807f005a1b1439381f107ce0f8412b81f304ed095e39385e3278e099c14081f3a666557a01ec093005a1b1402a81ef0e4e07c427580a1048e002c03f803d019a1a841f086ab0756459c77f8ed11de617ac0f3c6f30e7100f616a84eb01160f9c1f0803d013901fe01686c50e4e07c47eb8dbd1faa16fc03f81e70ce6341433b84bb2769) (q (ReplayFast.packedGroup 6 0xd261d583e08683144c784433b86ee000a039c52b00e50c9e1489236863f31a43a28c6686371c3c4d291b6862b226cad043038e120e741ac430191f200144d642d5981a001455f42d3952200145a242a994920aa49a888728573301c91e8b768553285c7368a4880c348cc030823c85472d040028a8c8523141c9cc4285835a06ac1b88982839b1b4419781cd06210a062b48ab2845f0fdc2b6822e84ff1fd4193832b154501ce08a80f900e6050a06ec0b9092a0cc44a587890f1e45348c0877b026a4c1414480dc84ef0c7c40e4271907215044a1426f846a0cdc03389f882630acc73b4069865a01a44b0929b026109462848902848b02dc8e887751fb508fe2848067120508e63578d30846b048c0318336845f103c454422780ca513a10dc1531589086620785150afe042c368853d1131085e87c8386841728ac39a91d083fb0ca408383812bc107c6303869683df317c6988c6c83932cfc0028a8a83632cec0028a868347052c5974189873e0e9455c413b89f2062209ac6d11b0103ee0688d628153362c65a409f817e182a03bc49f18bd016e57d867115d90146031806714c9002ea718a228007002c33380510d0e000c85180a11d46389c72f89c305323a62028c0030016016c0288667156d016e001800b013e002c33393030249014e3ef8596808f1ffc07d400380b60724029800b0362085c25893ab0b6a4ea49d2819b0346180c30086670d260b2c05480a1000608d43ad8bb127fa01dc09d8445008e335409a40039d3e3a8c1658e8b0de6389c1ef8e990e6a000c5d741b18016199c09281b1002a4f8c98141b180161a1401681b08393002c33380a1001608b434981ee815306a436190df22521c02001c7d701520834101872d00063a8c768829b1ea5068e18a91368127024c24e849318b102ce00286d280bb0c240f88c610e8a317a02dc0b300b619ec02e81c900164c840438007251d0176059805b0cf6002c34381fd00ba09cc5b881a280bb02cc0d3800b00b61a1448385df26aa068c33d955f0c8e2dac30a868700ba1f72103c495094231920d1c1a3001507f6005805b0d0a1a1c15d41df83be23da0f9ca5b066230320c3cc71000a2bda07dd0071ba610ac80040b38016199c059800b00b61a1c0c385df01f60f841f381a70d0a07cc27c804f02fe557c9b18823112a1f7c1e382e31b2107ce00580a10347016c34381a2830f002c02d8687024a0284964800b0d0a13e434381b081f7016c00586870d0a061a059c00b0cce002c02d8687039213e405980fb024a027c98140fb84e6021cab340b38016016c09281c909f203ec34380b31ce6394413e8e5e81f71a1c34180fb0d0a191c1398f57015e08a43e2841706b61f1c5c58b9d0e922e620f8c3f71c720c220efc0051355040e1f883f3020506c60d88dfe8393016c005868703924f8c0d141c98016016c343807e837319341e741b19ce6034474e41af801217920d0c5df0341068e36f8e7280b7002c02d802d0605016e005805b214619341c687be83431934699418781420aea07dc0fb1efa03ec1058daa82ef384c74d84c11d49016e3d7800b00b605a613880a0816700ec8f8409f80761c5a049cc5d09223192037d253226d0176333800a80b7002c3928051805a09ca026c4a121cd012e9948728805b199c050402599e2005613f8ae880170054016804d0016084c025802507c20f9c0f9822d009a00ec01680a1004a00541f4402d801600b42ff8025002a0144321824c80a3002c180802c80970134005802d0bfe009400a82150c860054126804b009b002c0168025002a13ac35585ff07c20ea4128402d8016005434c869d005a017401285d9042a17e41f393a52786016c29d8199009a18e40d782f10795013678e806e805b005416a8025001600b41f383e1089a1a640f284eb0d3a10ec2fc8051014100b600a869900160a142754025802a0094350800b005a024c1c1804d013e084c183822c813f01340128015086a08ba049c015049a17ec026c00b005a4dc400a85ff009a4eac116404d80160c040164025805a1a2404986330c56013400a800b042a0b543558025156219ec0ce8290809b0054005821505aa1aac329821b0bfe06a49bf854f146216f42a591e103c6013400a800b033a14dc0bb4093801600b400a81a901261e8416a85d90371024e0168689001617fc0d4809326fe4e948f080170a9628c2049d289001600b42ff93ab002a0b542ea93710d1206a40e4872703464fac2ee8207145100b600a86990d3a00b4005801509d60854a1a822d00bb0854221803527f901460d081b11b7a10cc6ec402d80a2022c00580150d321a740d88307005a0174049892b2875024e00580150d32017402883070d3a06c401681a903363eeca258cfe80bb00b400580150d321754a1a819b0bf206a488a944b278500b60288307011608c400580150d321a740d8848f0bf200b400281a90baa017431986350142153c3938aad274228c404e85490a9615942bb84ad0072024c29b943b08fa027c0cf82d3104e305428282cd0d5202cc16f815102d21e5483e87ed10a20d542c580e9873a31ca04fc11d030e04f418d8d2e812712348fa819f02ed017600a8699050a002a028c0150d320b54025c03b00160854ae493a4804b19740b54015802a002c01282c50592012c1db826f09f2) (ReplayFast.packedGroup 6 0x48dc4288619058a31b402e81ef23722302162c2c50f9a0052162c731010a051400a8589000a260c4c2954f05bd069633381a480d3126c05c867126f2213c8c0889708ea14fc03441a583760b140d24085828a16240ed8085003600340d381ab06a3199c4b442d18102241c23d819a810b00548e48084857314b42c291a683b752b40014085868a051400a856b0b12001400194ad06b6144433392b725ea1abc35d8385083e037c64e870f2886165c39f873b114a152cb10837f0d9a1b8c04093b50c761c64118808518c60dac5c740858a2205440a28015022215ac00284af09424c3c91b80eb01e203b4427885123021864a1383eb07fa076c49a8b8d0572114ca8480b90d5a1c2c04293050bda0d420edc511246e214430c942707fa0fac429883f109e45343e4836b1342302419781cb021a0adc0ed86f5054a0b4430480ab0ec1037e00a852b25ea1abc28886eb028a04442b585891c7212842c5912d10a2216c07586190efa48f4a1387c507ea15ac002836b056e0c7c06f8415094e4bc21c2c1450b12000ca56835b25ea1aec95b86670a221bac1a280150ad60e1464e94430b2e22942a5913712a213f49b78697055a123c256848d014e2aca1c2c1450b12000ca56835b25ea1abc3a286eb000a38e4630844f0707214430c8d30862f0c5c98f80a7055a2aca1b5c49b01720adc559435b828a162400194ad02a20054088856b000a3c9495b92f518da1aec257850706d64c3c91b80eb109e48f41c18b932886165c2a5962106b50e0e4d8857918ea1c243fc846308a20e0611b831e86d7001479292f50d5e317c22788510c3207ba1adc2b70b42319a13dc39b04f505166828144865b0b24af34145802a063ca10812506d60cb49ba83e706c20b240a2874506b630120a2c015031e50840929375250a0f9c164836b065a04446018b8703960dc46208145194e4ea470e43718ad6128c711887286d7162400a818f055f5084157435b865e2e221acc24f1c3d0d5665d85df11750cb6172801480ff0cec76c40698daa0e8cadf4015802a01a403f8f250e1e429405f934b002a01a42c4819f00fe3c9438790a5017e108c97a86bb0d5e199c55692b7000a230c2cb9237094244dc428885b0a0218643be81851a62029c52a80db055a0adc34c8635143101fe0028f2502764bd4365934b017d01a6034964300d2001400a80830b12000c1bb8285148e261489a934b186901a600a800500fe01a49c980bf269604ea0accc110e8a303a09dca5d0e8a297a034c07f002a04ec28990d102b20014926871508ee4f849a58c6f1352302c5c791b3020e01a42948c5a827701fc002801511862314360847723661c9c52c85290cb629541fb849d08ca207c428959080ff001400a80830b1201fc001837705bd01fe03f8005002a020c2c4800306ee26144c186c10e4e4adc4968661186a44a40779061239630c203fc005002a020c2c4813a804b009403f42ef90be45b209dc33b148d005600a82c9027606ec96f888f0a763bc2147c28f01ad04ee00a82c925da1624926853b07c20eac09d82ef065a0494159833b18ae0cc4834432d977e0cec60242efa49a0d6c3a282c917960acc1b88c41014212842d08e79094e3122157c33b024904ee2c4813b055e28da09dcbf10b121d1419d8a34802b0054163813b1a0a3c9497a853b0d5e1b2c01382ef01de255c1aa883b0ed648d475d8b7e85df0b1c33380e71e4a289453d8a45035f0adc0e5832f1ef504ee00a813b07564d5a09dc01525ea1b2c01386af058e14ec79281af12ae1d1441d876b0f3e04ec0a895c6835f0054163853b25ea1b2c01384af1e4a161c5f88f250b124bd436584230e6215ac2bc81510e121d1444288d311aa288c0e582b7035e48dc2d0884f14da0aa63fc8451046d06be03e852f00a232a4a148da681cf33c49e18698802b00540ac83ab223a590c08d82a925661c549c983e101420dac1b68027065a03bc1aa80e71c220ce41988b7e81cf0bbc07381af0e4d0cb61c28a4526da2892154c745002a0eac88e811b05524e4c9a5802685534acc5118a4301420e8c2674015824a162415480150e8a0cb41568d0506760e045c4432d824a3414157c33b14a50aa600a85110b120aa4157812525da14ec1f0837f067630145c4810706621b440e5934529b90abe0928d050a76294c5128a4506ee3a02154c745002b04941ac83af002a0aa41ef858906c236b40018377170e0cb460142a9824a16246d6833b14a100560928359055200541d98589070e0ecc3c880a10c620acc739837106ee310a00ac3b3146e29ec529928525121b0441e837702fe217c00a42a9824a0aa42898359075e1624159837107ce000c0bf837707061e4494480a10c624f0c341885f1cfe37ec5fd8b8305360aba154c1250ad61624001837714a220d4154438780060ddc62b43859b5a29ea1c1cb871e12300a1acc3e106b20494156858900060ddc6d68b870703018ca99935101bd0dc6227935128f50d6e092858906750d662c48003024a0ddc9598a5086ab2ebc4b38c2e8277300cb178b8681bf128406f40c3818604ecacd4245892a09120f9d4a303e507365b68802821b04340e6422f892208ba09ac33102690aae00282aa8393009c0e443518af6104213fc00504fd0b0e96494252161076e19782c282374ec40ed811b2409))))) (q (q (q (ReplayFast.packedGroup 6 0x4e04191898912a2137441141cf8afe142c25792f50d5e0e7c57c8acd02a61c2405a9275056e15b43d187a70c3220443bd84c308b6036a0a3d2f50d764adc33382c7070a06bc33c86e705da100434c4143ab42051c26b40f9a5ea1aec95b94210cce0b1c0648d0522b6066410c88a50b2e44dc34c869d09de14044a88443028603e4178827a835f032468f410d816a04343798cf91db63bac0e2827d145d04366798da9038a28ba064c24707920d141d6871502b24e4c06482c716420d24001802706f61fdc424875500ba141c1cd8db7158103269c981590e2a0eb41a2824707920b1c3338b2126ae565497a83490c42000c1bf854b06f61fcc3fb8849021a039c064839b00ba2c2c0d78b288193009c1e483990ea2032455f8b7b12f2052c05a82b72bea513460f849f046e305a086c667058e056477a40c98216478c28584af0d5e039c1d4901d01921e8c3d28619107e44bc1d9832f1d06043418881cf09be104a1d9c6af127e137c6988ba1046e2e621d4c1af0b190e66013850b00ba0e621d2c1150cce08649d08acf15ee23f48ce8027096a15dc35c86c70a420e141df8d1b212e12b21cfc5110e8a189c568439b95222f7c54643998e8a36dc561439591fe01744f3438d8ab2154c2fa8160870f06ec0e6438582c24cb21c1cc2d028a2b0a1c0ca77142205144ff437194f20514500436b9192099c984880086d34d5caca83c686b701f40c08a0286ab34c45cc43418d5e021208bc11709fe106c4454117a07e12342af8116862f289496c8b0e83c3063c0a28a20830306040f082b71b7d0c564fa89ed13f249d415b80b5093e019ca3e42e9868227fa16ec0b516690b16a7c8a9c855f33ec18a42a994ce0b74537429195a22f8456742198036003404e8468834b0e7c1cc8a80821303c41ce8ac281e30e541d18ad081db02dc10c40b19756005455140ab9756017455140699a5a2cda02ec58900ba000c1d6834500d2052c0138507000a0564055824725ea199caca837b0d5e18842a587f7109202c43a294c31b6e02144c08c23046e306a058c50701621d3a055c069029615ac03f812480bb01a401380ab024a4bd435792d900ba162400185070ad6001405a919d06f61fcc250930f010a1dbc9a38ab3120a03c408482b700d50176034805d004e141c076915b233a36dc60140ed80d20174013850701da189c62b40ed8296141c058d237109e3784ada40ab80d2052c2b5807f89421ad2034c07f075a009c28380150ad605640348745165a48dc42886190156199c1639357034a2c3c07381ae815700543a284a1004e049405082b30b422d5405582c9161e0cbc1b88e91094e2d32055c7451cf239c425386ef010a2d32034c07f02b20eb402e8027002a24844928b61165601a41d1930f16a603ac07880ed01de02ac97a95950d5e152c17440ab80ba005450880270a0e48dc42d877d0942248c48f812501420acc14095d5016202ac02f8757027a1f8414882c907be2c347548371094e2d2a148c015000a39e473884a706860dc45a5407f804e141c00a8291055201fc25d82c5055e2c8c98780eb062e049433382c7114a039c0d78b00862f48dc42d877d0942005448582b3050257542d080a700be2cc48fa94010cf62552157c2c500fe028c15492b700ba009c2c4833b055e04941ef92f50cce229435d930f01d64fec2cb91370d321a742778501062e2542162c027002a1624162812506764d2c50342c58b120664a10407f85520a443a280150b120f1c03f8b3885530a443a280270a0e00542c4915b124e24a459c833b024a4bd4333942126ae1abc5568199022a04640a68b0f056e48dc987808510b603ac5a6877d05890a4695b805d004e00542c48921166e14e419d812525ea199c16386af0d760a442cb91370d321a74987904b010a14040758a1106d22d2a148c2a90b12005402e8b3706760a42154c589002a017459b833b024a199c55692f50d5e0b1c29c89251242009c28384af0ad615e48ad8b6128420f8438481990232053458682b7246e02142d0884f16960aa45a943178886050a174c085046e2d2a162c40d20a1017600a858900ba1f347144291824a0f1c9ab41ef90a241f40a595c682b31c5416d83a921da4b9c87a80e3145a4d5c3308948822303e409e803500660bf206fc0831c5102161c1959080bb0174041c7810d8234649448a131e4a493407b86d705d20d5202ec0150b1238a200ac015239201740f78ae10cf602040a283b9010a0014142936880bb020c0a28159000a31d428880150b12128491b8851103e18640888c6900ba129c26480df059602844778e7880bb31bc630805d1a6208e68dc84648223020c002814518de056463a882118c2037c08841ef810a05140028c35010a051400281590b120b7c61c8511130a260c2b584a1246e214430c81ef186619ec18b806f186208e439341ef828a021400281590b120b7c61c8c9d0a2200542b5811106d622945c04159802a1f3404281450106001461d8b650029020e00a91c90105044647785a081071d143988085028a00140f78291187231b469f89af04ca0564041959525ea152c0348380810705142c482910e6200543a2800518da04440f7930f01d648f43e28085187209940ac84a10106028415e82cb00d239e4253831e852320d40f7c7450e6205142c480050522) (q (ReplayFast.packedGroup 6 0x58a0d7c0730b66007412083ab178d069603981af02490536034808128ea12a42ba89311e3e55e429381d9029a027c0c9812f034a23ac4cf8889130907660348005092d073e034854e82c702041f983f102c5032606487a280f3042c01e406980f201a44b7830080d301a403c80812a3226d400288fe80d31d24034807912220054475406980d2144c03c83ef0e923ea44d4923703de23aa034c07900d2069646280051165026e2138dde80f301cc007801d013602041f985b307e2090403c8163904627ac0d2848c80f316cc039801d0482003c04d85a900f2073c12682c9038e058a0e7c3e102fb1a4c3438d5080f316cc039801d0482003c04d812500d216bc2d48017075e078c0be81a5020634a40bf8079204e071c0e7868712e9073e0398162834b1a14346824c82fb0eac039800f003a026c092806901020fcc2d480171aa2588403c9027038e0074161869302c501a60be90a9034a01cc092817d0b660074001824100d106960be90a907de3ea429680810b06343c18081a5039e0014488896d03b226d480e8de1109e189419341d9aa3202020e7c17d21520c0404088eb0e92546447f41a582fa42a41808421034905f60be84210322063c18081a5802a1b820bec7cd02fa06540398125034a23e40d7c33b132506961f78fa9004e02042c18d0f001e008400e801700ba4f5c46c88e726f6042c0a984a11a0506061ec800282fb05340ce41638b6600741208278829b02042548822828f30d41fb8c30828b472402e4143987200145674119926e001446d40839606001453e40138026472402e858905ca456c0ac808307360e7c013805d233a2b3a088d19b104d028603980a081bf37d412d8e068153386c12d8e3080d30f9c164807300d219940168e1f049e386c0e3851f022101a6393851f0b9d018605090b0802705642c48013257e037a026c24b1c1a1304731401380d21f7c0ac915b00e6049495b8013075e047429d959d00c24a2c05080a90d261a1c6a8878d0dce0c9419081d9009a0bb406287650319038e71b8e5d0406399a062c2ed038e192c0048f87018902a608e8587155a1c9c555818d05da038ca0f80a90639004e2c492b7000601cc092839b03320f9c16481191a16049405080131c1638940938d671e8a3e0c70d823d06b1004e05089470026030405a8df2823301cc3658119117602848de82eb269101a60ac915b00e604942c4805d002a15ac19d94ed00d2052c03f4119aa1a0bba08ad0b1279a3512084c0910cae41642b140f9a16242046a240f1a692389a073c10901e22ae206ac1a515860e5c54840c9a0fa571a03dc331158501ce792807300f64d34163942103264bd435786cb004e12bc9ab837f0ada2c843828559043215d4a218f1f256e199c06493a106d206bc08a838705da02040b08d1b0dce123c2c882d90202035407385392095039e5678ae5151e016ca5a8aec81ab27fc5088a6d0a72058a03dc0730192508497a86af0d9601ec0b6818f0702009c06a8c5315ee054482540d5a84201ec163818f0a7601cc07c8667028a2bec56082e91dea02c203dd2f50d9650843338aad01f24d5c163807301920f2410c8199004e048c03d82ff0232035429c805d1936314c4f18b5d0eaa15f4ada8709029a229c05a87a30f4e02ac3f292cb0ef60adc19f845d1f95035603d807325ea50840cc80f9058e03241d2839a80f703e406a407381924e84163866728424d5c95b92f50d5e1b2c35d8073269a15d45908f1f03263404a0580270ab250bc0738387035e0bb408a808100f60e1468d86e70b220b640808143153a29f44f7820f1535050e97c83170d9e050c5808b0511120d6a0a1d2d914361c3450e41158952208c5d9407b9e3e0e1c03e942f25f22c842ac857506fe199c04083851a361b9c247859106320b640b981010c0e045403d8cef030101ee5ec80b524da0aa4367807a822b01f418a823506720adc6dd40e780e6199c2ba940b2842064c06ad35701920f1a03dc7a50f4e20fc3bd90c90de901ce33382c7019201cc29d807b037640ec4478f5f04760daa03dc2c700e614ec97a86cb004e03e4357942100f6133400a81e1229e2dea03dc2c700e614ec33380e728424d5c0be817f031e4bd43658027043203e403d86af256e4e8406a811523f614bc03e943d02e60e345d18bea822b005415b81150672470c77380b9183d045600a83712bea29aa06ac07328424bd436580f9058e14ec0c780270a1603543a2837112ce0e0a06acaf9157e3c244fe4073858e086407c8667155a4d5ca1080c903320f1c08c8073029a003c1f44073858e086406480f925ea1b2c013807b0d5e01cc06a805d16162eb45c2893f029656d436781430f462e8430c823706a903561cd839f154101ee2a5855d25fd01cea10819925ea1b2c01382c7043203e4357935701920f1c08a8073073601745af891d056e57d45a881470a9608dc5138b4880e70b1c10c80c901f24d5c1e394210332199c97a86cb004e1aec1bf92b7039e0354350869900e612b433c8675272216f40b98017001e01ea039c6a1091e01cc13d906b016a0bc498a853300be2dd206ac2c704324bd436580272842066406480f9039e4d5c1e381150d760dfc95b831105e20bb413e810f20a2017c05a85330f4e1dec15b80d486230b1c33380c91ebe09ec039810e84fb) (ReplayFast.packedGroup 6 0x1b1c94040018002018c12582491a29018e6a5824f1a21012e737824b1cb5007600e803f9ada092c6b5401d9b26092c0bb400b80e6002c2f193c727760bc400e80c1007e0f7c7128d67024e382a01fc0c100960434012807300161b2c01385e3278e4eec36082ed05e20494051836701aa00fc03180c481ab35bc6b58d65069a03bc14840c18096043401280730016178c9e393bb0d820bb417880c101460f8c1b38113031e305402880d503ba3a346ba81f51ca5044e03981251cd205b41b883810e8a0c92060c04b004a0074039800b0bc64f1c9dd82f1034e04941ef8f17027a38946b38e0b06661a44089820d1c5d012e012801d00e6002c2f193c7024a012c086802507c6064c039800b0d960bb41b38575269a009c2f181c70012001c9e393bb05e241dc0928b63018205140b3817302ef39740938e0c82e708d40778df1052e38520b3cd6b1aea0a5c6b14145828a35bc6b58d77069a34aa0a2c11106ee0c5419b4111942e019c524410d804a0074039800b0bc64f1c9dd82ed05e2000c7138e5f1d0a3a2c7098d73269a0f7c0c9812701460d9c74c835314a60e9c503404b87be3c5c34991d6807f018c2c6402580e6002c2f181c7001200fc2ba80250bca21aa01fc073001600fc1d6801d0ebe09a4176804b07be4bf48b28a2d0ab606e2025c0730016178c9e393bb05e204f47128d671c1638740fa8112807f01cc9e2401d807e0444025803f00e6002c2f181c7001215d400e8025a84a195200ec57516c600fc012807300161b2c2f181c70012001c9e393bb0d820bc483b824d0e4209341f381950b02030400e86832712043200ec073024a007415e8e7f1cb20a6c6fd411180e6002c2f193c70d76069c2cb93c500de0932025c073001600941f38199000600fc3608051278a01cc00585e3278e4eec36586c105da1aec17881a7049a012c174405180e604940a28d570b19012e0398125009617e40288d6d1cf608347384051849639741048e66809701cc0928111057a012c1488f791ada07d4738404b80e6049402e837718a630041978e70804b00fc1f383e100e6002c2f193c727760bc40928d05075e064c0c7817f03ba4f14012824d00a229cc08981730d1e012a089c00b0d96009c36082f10b1a03bc0dd410d82e601cc09280c1045a044c1bb8a7d021a2a8a089cb87021a2c02062c05d1aad00fe039800b0bc64eec01f886b278e09340e380090d820bb455681770ca6152c0928d4305e246641f081dd0756001c0d386990182043c11b81711ada39346fd81f5160d00fe039800b05e246641f081dd07560f9c2f181c70012001c9e393bb0d960bb483b81250e4617946c8855f018200fc001932b23ea0144025868f0d0a4c543c94051849635ac0668df8807f0f9c0398125032a2d8c01f81730d1e0af4025ce791ada033c6fd403f80e6049400ec2b31b26044c73b400b80e641dc09287270bbe24340e388bb001200fc26a800b07c2009c026835f2849002e03987270bbe071c004804b284a41dc01f84d51176001c9dd890d034e009c0b383df1b5a0cd42a68161003a06545b186930d221a1c0628d830342014400541a19a6e068470884c11d2d068637789f0803b01cc39385df0096000c19a8711003a004c0d043358e4e177c039804b20ee24340e3803f09aa009c0b383df01464eec87e800303420174009869101ce3aac70a8ea71aea3abc215880a834301cc2ef93bb20ee04940d08377170a1a4c34884491e9230fa0d0c0730bbe4eec83b8aa10d261a442248f4915c5012e03990770e4e177c0e3803f09aa243438a80270342059c1ef804a834301cc0d08726864f3fcc378900a828b06640a2858c82ef1c54039955c809b2edc0bb804d130d03566a0814501aa0a42192c9fd0676293a0ddca2100ba2da48638cda822f06ec179400f801e045a191c00f0f7901be007806e846f003c11b4321801e1ed218ec00f17650c6600786e8862f003c6664311801e188a180c00f26a90bbe007936885d3003c3c642e5801e44d2170c00f27690b660078f1885a3003caa742c7801e1cba161c00f0c510aa6007904e84fb003c471423b801e426a10cc00f22110806007925282c3003c0b041f7801e41fa0f7c00f16d507b6007911483c7003c44a41e1801e415a0ecc00f0cc5073e00785bc8047003c01141af835e096c6be82011d2906be6b48e3503ea38f20d2c1f71c69066e10181ed1c9d05f60be82031b7105f67a581f71ec905ae74e8eb904b6390a0b1c24b1b39045603981150249053612d8e3c825f176c19a41038152389a040c351024901e6349827880d306ac0d3846905c1008600781ab25a5007665d88bb2aca071a00bc00f0e4e1b0c2ba85252279003e0078b1b00d1003e03485b7096e16ec2d48577001e073c38785970e9a0b4425d400f80d215dc007801d0b52005c039812526c200840be80790d0a1a0c0818823025e0b0c0e391c90a7622b40b594e480f3066c0be806923920f9c1f0817f03310086039936100d215dc0078021003a16a400b886b27b2093416481c704f101a604083f30b6e16ec2d4814d02c606d42cb870f236e512c1bf81a5060201a4002801512da267c03c891080d301a447e874b11d5069668284ba82c7053403481cf072a058c47e874511f1058e0a681cf00e64d842d9801d00ba069438a81af0482))) (q (ReplayFast.packedGroup 6 0x941ed809701221e1c164802d026e017405282b3026237ec1fb83dd23f62d2209bc39b014b0acc7ce405180e6014432680c10592428c348868707be0d64349826109120d240cc81ab062e0254124802d014a0fbc391807306b6098409b81391c7a1bcc722413980e60d6c13084db02b2158c1aa819b19c504de26d81590ac62bfc66b40a5830638147048df51bfa380439a8203175d01463268055005a01cc662800307b6025c04a80510e421c8c2b1809999920954661405187c20f6c04b809100e600b400180c103320bf409b813905ea0d7c0528099044a1bf41d48050865b01cc1d5824881830cb432680c1012a025c0168fdd07ce0f8c01293b306be0d9426d82f50e4632fc2b1432d80e60cb401683f100e509be7518e6b049e39220b1c26f04aa058c6cf43ff849639821f9c3e90fb608361068203049e3972106c1a5041a35a21eec0b501722d420d2c3dd1d1505f60be83dd033606921f8c00b01e10fae73382531d7d05360a68e8a87d30fa474f433fa2420922145c28b0de63a7a145c3eb00e5043e2ba83d4811f023c1f380732bc60a2c0878f350d22040a087c28b011e0f9c08786911e69043e04783e7051601ccaf184d105921bac79a810f0bb20cfc78b43ef87de3b043778e9287df1bb4502428b811e0f9c164800b011e0a2a1b4c3f307e10d8e3068dc2869b01cc192d5e304f10a2e03991d72bc60a2c03cc07904e50a2e8a889310aea00bc22c828b07b61c8404a8bba84cf3974738824b1d15023e133832507c2064c0398363011e0da422c8349049202541b282db8aea2eecabc408f86c6099c03995e3011e09cc039814f03c3090415d408f80e6578c1338273029e0904192868306c646142ef83e10326065401f808f0496034c732408f84e6090401f878700d2396473b8e711cf210a43778bb705da0b6c025834d019e37ecaaf808f27ea514c0868a490c3e07821b1c267064a0f8403995e30b1e12a43478363029f053caf183ef1ce2092c72e43ef87de1bcc1c8c24b1cf50d8eaf1858108b209241b18ccf0de6338a192c0732bc6093419286990d42194c2c7886b0c910c9603995e309d617640c9824d06d211640348581064a163c1c885d900e60304324833f012a187c154432580e61a7468d8653046a4ffc340426784ce0c921fec2c900150fce6f286f3029b053474a43f1a6a637921f7c6f31ccd0c9616480732bc6002c017832507ba0fae37983e99c8a093c73343dd9cba093c71e4325abc6053a017c57500e61604192886b005e06e2133c2c900e6578c348857500161cac435826704f10f6e32680c087b3037c6ff43d78e4606e21eac35b0e550f4e1ff8631094e14a48628037125a524a1e8c67b00dd03260a580c925ed0a2e039886b051613aa1c8c5ab07210f2e39483cb0e4d0e462d883c082eb114c249838f01760e1c0ba933d09c65382117c65b045d0d4e1eb800281db126407643299c76275202ac05500e50306060807285b306b435481ce858302441a941d383a62b2a13bc49507ee094406682772081091678f824500c619a2122c747000a091457288ed05b109163a3800507920f3c5798575285e0b044ff839122fe2a3c0948aed061e09140ab8142858314241fb84af0e8e001424f857d00ca0b0456086d5020e0ca42738aed09523fda160c0050e8e4adc032812307ee15d447d849f0fbe0f0416081d704a22bb2160c7470e620014551807d0582378c6df84a90d1a016c6f343cf8a4a55e4360893b002e1c9caf1869300d1075e33c81d687971c4417443c185d2058439543bf969612445a943b598b2019452b43b398b2001456f43af817230ca121c2430d0109be6cd8d9e84bb0974002826e87530af446f438398be0014572425d81fa0972084c10906d103ee25480fa86d312a409480fb80e6098418a84ed2af101161b4804501f60e0c6c24109895255e449884e909da482408484870aba098470b41098aea16040bc8109097e549a1c0c00513e50da61b48380874f127c5c541d78832187c0eb43a5891612242769226873f005454c423b84760dba07dc0fb17ba01121cccadb002a31c21cbcc9f1942158a07dcbdd01f50b6e17882411b25030e1dc80c2822f0b6c08b4395800a2a843a58aa2871b303400a8aba870f378442787a7105a25c426c946c870b07bc848438381a235b21b4c0cf06d10e0670180d31bf50dee250855486d715ec23c43238cc20c8a1b4cbdd1cf10d9e61b80051599044e08994b315b1091e30281ce8487187ca1f4125848e090a08bc11702490d6e1238d3a8213091c0844061848e018207cc24701f1076e12381da84f709ec092407380e60492061c24701850d6612387728373091c0dc4355848e1de21a9c24708390d464078124839b07340924349848e179219fc2471a650cde4528124866b091c69a428b848e0a2a192c2471a390c561238d388597091c2984297848e5632135c247156d09a6123964284cf091ca864263848e48ca130c2470cad0926123885e8483091c9de423d848e4f2211ac2472481082612384f883eb091c8f841dda5be04920ecc24710d1071e12387b0837b091c83641bb848e41620d0c1d9024905de0de812482e7099c092416784d604920a2c261024904f613181248227091c812410d848e071a06ac24705950316123823c8183091c12040639e8e) (q (ReplayFast.packedGroup 6 0x1247b681eb00524ce480285d108523fcc09393cf00d504de07890710ec504b67b680292012402c2e285e9040a10b42058612820b034c80440f19e0203c47eb8105019a375a093c127038e3c52082cea101e24c2c4ea40f19d423c04af1813d05363ed203dcaf914022bec009807a818701cc056d5e31d410236061808d04d2578c0ce82cf256e03c42cb80ad020903c60d381ab01e1041695b819d2bc6165c0379137026e1c9c28082f10281030e04685270aea55e4a0595e30d0a1a4c034806e811b0234061816d032e15d41c98bdb0d0a502a061c08d10ea001438d91a121fa09a4357819714122d0c59290e30662041c8e281c8811b067c061808d054612840028a09020a03bc9c981c8820b15ac8b888532256144c0028cab02922f5c592812d19da2d0a046c005011a296c2508005011a296c2b5814b0d690236002808d03be08fc08280ef02c908fe286851918d637046384105820a08fc3cd877b280508fe04681df0296001412a816585ca31aa082c14b16de04143ca87991bc244ac8f580cf02550236082814b0ad6144c046816523ca32ac3cc80cf255502360778513000a1c6c8d090a511450006178800104e6009466283d680031c8c39082f10002071c045808c80034f8c00042178e960d9a011c031010e008a106c5750419074e3499184832b0a2c578874b0c15064e0a1837706e62b6a049c093000a22ba0c4ce9d1d72094c732417186661c9a04dc09b1bba404c21590168137026c6ed842d2029026e214809a819705c406540f3818a03cc32440e983123ee40748fde83133ee412c824b1f7903a61298fa6814b13cc25c8246811f12cc0748c3680db0154567806d014a2b342888013157234146db8a8280db0a44047806d15922b4446e8ac70312438c7ee8027047e2a5a0c4c40f0a4a064c0ca8a8313ea041410b945d0dba0622036c08f11ba023c138852500e6578c4728ac703a6127c2548a7f06422a9c0ca806c84e32394496408f811e2b3a10dc0e30626005413841a3843605440d1421b84362a1209dc13b14b50a2e579800518d909c60e58aba844b1254112426f948e0e7452f4267972200145504255800a571c52d424f8ae20a9c42183f704e104860d381ab13a9016608e86e512ba016409042258ae218dc30d80eb103a132a0fac03b03e908360dd872a8417125462c41f7879a000a0f8cf971f6a0a4c78041ed8a96153465981e183da1c640f7873a834b12542508207191e1d1c648419b8942127c1bd8c830e8e32120bec87502f9063e002817d848a2a9209ccead1d32096c7204137833a040a088c32f0719038e1cf8b908183196c0f840b79d2a39741298e8a814b15d400b940a80db01b408840998652194c32389d480db1914a774023809e008a02ac0172511013603680228097009c52c800513f5009604c8cd2803b0d1c0254017802e00b40398665004a069c00e86870c8e1a1434180fb04ce015402682f105d62edc18c864b0b820294352907510f2120c3e89083016e47348f09062814b012c742404d80e6007432380250d0e00b4060801707c2069c8de80270f0e013417085ff0cf2557c03980b7056639641498dfa80ab00743438073002e00b4012800b04ce0794341814f07920bfc0098755114e1f9419e401d80e600b400b80a500aa030401280e304ce07941e48137027205f40c7868f029e03ec2f4801d007e10f41098183016e170c30888650fce0a841a18123033205fc1448dfa803b01cc13383c900be066c02581a5176e0bc400e83430fd6211c30b841f0856010c0c141a58b821f4c352884d10c5066e03983c905da2edc3e988650fce0bac00e8342816f02dc725418f80e600b400b80a5026e04e401280c101c64c6402181830d3e187c120817d04ce079403981a70cc20ba4351818f176e173437783c9008a05fc0cc81230d621bec1a1418f834e0b820bec0a5004a038c0d3817d0d3e187c3308575031b0b841e5417d811e162409c80a5005a005c039805501c6079401283c90d1e12ac07d80430bd205f40c1ce770496398a0bec5c302f9015602a8e6a82fb05f43084139814a00b400b807301c6079401283c91d46000c2c4808f02721a3c25580fb00863a6c2e1908b02fb21944228754827301cc0f0869e826f02941f040fb9cce0e4474f40e38016009205bce4d0496394202ac0551cfd02961fe802480ab092c75140519d320ffc73a4025804a0b2401280c107be1a1c8db8073005a005c06080250d0e09bc1ef80550e6a06941e4869107d20a2c05280b705fe014205bc07307d202dc0be93a907e502de57f81931759029603985890026000c0528aa5002a2bfa052c17d2752083202ace991cc2093c72040518e6a1d4c45387e50532038c19e4025805a09cc00bc017065a0f8406080510eca005c196818f0b0e01cc851818d09ee00942bb81b8804b01cc16480250692251c17e4051802e0cb42c380730e46014485182491c8e06e2028c017065a0f82017cafb002a326a00bc0510c9a00bc29281ab002e345c0fb402f80a2023c02880730aea0cfc3268055018201440ca865b1e3e03ec01780a5026e27fc5478aed15ca02dc24a820b00ca22da09bc6af02722d2c1df8f51026d04e635782b514da1d0409bc6cb004d02966498afb056a2d82028c0c1033201cc028864d2392009c02a81ab062e) (ReplayFast.packedGroup 6 0x2b9c1c18ac706e6007a02bc00100161d2c3a4800511da2b9c1c185850db24adc13e400b8002002c62e405380020eca01ec05d000200f400286f90002014c041803d000a01741338175072a546454e4053800200f402e82670232000c3a580b1003e564c1b98056807b000402e8a9901c6099c08c806d0e1e4adc01e8053289500f600082ef06fe4adc1728b8f0a0e2c0c5bb83bd02163f34167803d26e6165c5c58551070901b6000805d00da286408c82d10f8901b6000805d01c62c0c54c8267023201b4000814b0f8a0b945c780ef22764bdc1bf82ee80db000402e8a9904ce0464036892d07a62e3c6e28b8a80db000402e93730002017413380e316062a645c690f7109e378417b40618ce24c1202ec00100ba00140368b8d00c23c7c5c5851701fa15c4128885702aa2e3a036c00100ba001478f806d17160184a2f8b8f00e703bc127406d80020e9a030c00100ba00140308a190a4e3c7c5c585750b2644942548b03171a062c18784bf17010186000805d000a2e5408c82c680bb000454c805d02fa2a8a02ec0011532063c0008f1f1536046487f825f05ca01bc1e886af058a2a7a02ac10709f5013600080ac807302bc7ab842d02c6011a017c4eb024a2752013c001040d007e1fc85850e4d00662c4801780060dcc49d401380021c3c0d6800d003e069c0248b650d82429417c400f8002296c0f991c2801700145714001801601cc00b8325003200040078017001601cc1d695e309d605340018013075604e401383d904120b2401787351c92096c761402f801e4dd403d802f06e2005419c8bac804f00640058073002e578c00780a722a601cc1d58139000613ac164811b053a0332009c00b00e6005c00c800f2bc60534275886b0aee000400983d9016a0b240134013802e0064007800b00e6578c00184eb075a0244a1b81590592004a013c00f075a0e6c02e8b0b16ba05641978b288033005c03985750e560d6c00b800b06990006007800b00e636b41f0800106be005c4ea400185e60bd400084eb007203e2009c27900e60d540d78aff01520f7c09c400b801602841648017002601cc087824c8027005c005800f27260ff41f381bf038207940098715262e0eb41a28073079221ac3938d43004e2504178800300320df43f981990fca048ca6b8343009a1d140e88130809b01345714019801e4e4c013807307c20dfc1f3805d0332535c00c8b49009b0fdc098401982964fe43d3877b0566500c73e845f1ced004e17680170e4d003e00b800f0186002a007c003002601b403980170e4e1b2c02e898f00c20d34af181bd046a0314131800901be0b7405c8c47091a003c27f83df24dd004e02a80a30196002c001807306ee005c3938aad00c202ac1a695e3037a08d413180df0032004c1b4869501721224575401981ce005c039834d2bc603141318139001200641ef83c7121255fc02640ab80e6000c065800b002e0ddc39386cb01562bdc0098ac103960d34af180f3019b38d412d8e548147032c00580a300e6005c08a95e307be040a065c017018701cc16495e300c2093411a82630d32085406540ad98ba0054569408b800a0054632406b8a4e04fa02bcb81000a2a5a026c6cb01fd01264d7800511f500de13f83990222038a019c4eb13aa0264045892a806354c402786ff04f100ae0ad804c805323248e64021800600a40158fd70042403c0188dd7019a3c04750847f0c7d00c67508031005200ac7eb84ab2bc63f84534827b1e02084c1438f96805300ac7eb90091d42034478080d3005100ae7508f3f00563e5c010900f076e3ed409981f080570084807868d015a008480784b11bae17fc80480cf1e021c1c65a40218066375c0158fd71d42033478080870eb20082019c02b00663ed41418fd6806700cc01081731d4100ce0158021048242da015c02100560c1c750402b80423ed401582110e8500ae01080c301aa059c7504021804200cc7cb40299fc2375a010c02901e22754010802b00ad00ce02480299e7e03c4010803704f200a4019806b1f2e270c14f8ffc80d7098413180911ab2356ca3b81d9058243342c78002805317bc2f48028806703c4019806b201500ce0198dd701c23db201bc0331bae00840788f6d006e04f47da82951f2e41c480585e901c3079c7f940378186035434a8003045612a44024033806609e4078804f004200ac990403381e2013c01086ff005712a4001402181e23db47f9802103f6080c0f48fd70053402c8388f96804303dc01080291bae03c41c48f97053e0fea010c0f71eda00cc78a802b01e200a46eb804f2012402c2e285e92a7e1ecc3db82fd0f0a211c309841f084e401401b85e10812488c01084bd0246038407a40f79eda00cc78a802b27f603c40148dd7201209e4018802301c2041480585c50bd254fc3d987b705fa1e144238613083e109c90f90050246178420484bd01e901261448fd68067012480580291bae00cc078804f020a0e240108f97006603c407b8289283a088c7eb410581e23ed44ea90710e85012607880291bae40247b686070b8a17a408287b7108e1844309832700924042082cf6d03660b2c7504049883e109c1ab9004805303c47b681051fae00a4024806ba0e23e5c078829f04ad0126804900b0b8a2c4a014cea1201204147eb812d026e03c404890711f2e)))) (q (q (ReplayFast.packedGroup 6 0x16041fc8575037101ae0a7804880cb01e4873405b8c6214a43609289256e11b41914059800202cc36d939305be076c13a4057836e265a01cc0390892002a02ac00115920014619404d87f22ab2024c04d000a016c02b804928ea0162024c00100b6015c02680050092015454780b300c7004c89f8551256e07ba02ac00100aa016c02b804d000a0124059870f05ca19eca25828b208e2b0202dc04d00c601540ba805a80c70004026800500b60e3c031806b0956002c207808928ba054c085806480d70134002805880c70134002805900021254031866b009a001402d80bb260a20c43d59275178601960a191a11581018e000805b01764614229828b0ada3c7c005840f09220e2c1fb8509105220ac40f881708c20304217405b88d601340028a8f00c6016c0098f1f000201340028063151e11ac02d866b00920154032849303ee000c0c0895d15c201bc17281931582502c34e869705161c1c95b81ed26f200f4118884f039602e43e482a480cb000402a804d000a018c547846b00b615a422980b9091e19ac2bd804903ee0d4c001895d15c244dc1728ac102861b3414584af26f2213c8a69181069e0fb4186406380020134024806300aa019424780b301720b949838901051501960268005151e018c02a80650926212c0008049009a050c1a9800306e6265c95b86bb0b2e3fe2032c04d0166018e0268005151e3c7c009805880bb4de4428881f010a0fdc11c404d809a01542508001009a0e645a18adb029601542b580630016143c2698ecf1f9a0172031c00115b601341cc8b43029601542b580b502de018c42a8a5d01b60adc264803c80c700040268399168602d402a8adb00ae0d2c8bb8387051a14ca02ecc7502864684607404d8002017456d8063168601344dd4063800201740c88a5d1e3e000456d800b00ee01cc14591850952015c030c0b900bf0394020405d8002438c145805d00ae165400584a909c901760008adb21c60a2c2b784d10016007c13b95f518e901661228afa80af0004576800518cd01560008186809b00042b884a90956319c005822500a9012e78f800a803f431c0009475003e004c005804b032e016402b80010a4e15c443a804d051603b42188637298a302a02cc00100b1012e00080130096016648782c680970004a3a804b00af268c163404b8002007c2b888750016012c02ac04d18d9012e005840f003e15c410784310c5a18dc026805f020203ac035804a809b186c1fb881d28b5007e00088e9058d005e05e89d5049a05dc04e40138e1e01340058c9d002e385c8bf8013003e00141b982bf0702015447081fd1161015612f83331f85007e12f865b21fe1abc43a90c71ee2027a009c01700260b1a00bc001193a1c3c026834500aa005c1cc8013071a48e400f8585046a08cc9268171199600f202ad0c70002015400a86eb001606543a58001002a23a402b866b0cee19cc33d82e100a608bc393405780020054474806f06821c9a02ac0010016145464e804d068a077c16a82e50da2015456c8c6b00060ddc95b83f9132e1abc35d8d310b2e18644438e8317221c1c34c86070dea0cdc0f9405580021b440ef82e50a2a00141958af1256e000c1b983f9132e1abc35d8d310b2e186444386f51d06181c01e87070d310136005804d000a005c02a83b900ae0c148db8269132e19ac33d84bf0d5e2baca208af080af01343a5801680ab000402680170016085c00280551592126464e85751572449419587d913e90156000874b28ea0d9a026c001050a002c2b0804c80a700040458ad4809b0004562801506ce15d48928001148e019443a814328ea30cc128809f00b22fe41d784708033019c01e4017800a002c00c801715ee32748bf8ac113fe43fc357800500aa1e2c30c86cb1a622bca00bc00110ea564c00b836680330004002800b003201340a183b9236e19ac33d86b6809b0014005959311ca0ae4026924d13ea2ae42b4849d1b4a00f200cc01900160004387800500920d141728af3093a02143578727132e05c4100943304660ac41248fa0809b0eec10c400b8016015c026800b000a23b41638ae6809b002c1228057001700040058ad300ba2cec0308c610aea45fc52a806d009a0c0c618404d80022b4c0298c5b0016018c1c1805d167645fc52a8265009a448a036c00102ae01b40a88c3080c70f3c00540538002002c28d8573096a0184630805d167616044ce807b023a018c35c945f0782014c37385f52bea416c15682b30bfa0fe434c407b8002002c02e8b3b22fe00040308c61180e0e8c36a800b0ae6267452a892d28be0e0c029820b00c61ae405c95f501ba19c441783c1055a017c07e81350c3e4aa2030c00100c10176000805d18c20186005899d058d017600080b515a6052c0b6800b2b6a1e9c41683930252123c0308052809b1abc8a78c06801700040058ad3009a06c402e838300f6301c288837b1f9901ee000800b15a601741c1804d03621d1463086e502961c3c89f805301260c2a02ec00100ba301c02681b1074201ec52a800115a62674496924d18b64e1401e407b80022674168405d800201740058ad3009a06c40a5899d025e24b462d8d1914aa4bdc077913a80db00044cb86af0d96412c62d405d80022b4c4ce91a11862000c1bb801e80af002c3a587490006015c000800511da) (q (ReplayFast.packedGroup 6 0x1c6118870f00da0ab4383803d00e246dc89b944b01e60dfc36680fd0226014c197845301720a943e787cb0ed244bca8e847280e30034046401b801a0fe42a28719003619dc038401b801a44dc3718070801b006c00681a703560202036c3f90a8a44fc33d81b50dca46dc009806c810703940a88059020202cc02480830e8a005407880ef01760e1c93b408380a202ac3678709055d005e05980e10092022c08c808f023a01c402886cf00b204041fc87270d5e151406680ab0cf208dc20c800b091a34c4a9388331072378482f92751106020c06f8707002d047608c80e50166014438480490d9e054402c810101160fe439386af0a8a1c4c82580cd022202ac33a823708aa002c1188d31106620e43f6905f06ba220c16680df0e0e07fc1a8827a8233039402480590202142c2b78745002a162c4e780ee819b114c33895a10172227a045c08b0e8a0332087c4a10501024604c869880f72a04002807a80e30b844cb404781ca02cc19d80e0805701c4015404399c610ac66e4021abc600840218279021e000a021c091008e010a010c09100860084023c693008d0086001810f0086024474d811900421a5422f8188823304647288d7300863a7c0fc811c8233010c10880ca808f1a4402340918006578c02180cb03ca024408c80030122043a08cc27904220462048c04302520244201412983a6000a093c0ab000a2baa021d5e300850496069829681233c7c0014043845a010c1268091041a000a021c22d008609ac1394043824a35cc15d868f01f6000c2558042824b09ac1164123a4b64764393411d8232000a08dc1d30805046608c803d0e0e08acaf1811b1d3e4d4c02488dd0087002c021842b1d35046eaf18d7282331a2c001801d023236ac6ec82a11b0e18fc6b941198d221a548c2803d0e0e087c31a872700164974af1816b08523a6a023c449008e002a084c61f039d03a6215800a804b09cc6628025037100ee01d890d021a16943649035024a03a2000c00102bd02be05780051511027678f801e811b4adc02b4087a302124c05d948528da42ec237402d95de001405e402980e21c1c13d401d8212007200cc01900150076014801d04f212a401685450aea55e43958f8709da1c4c2438087013a0034170402d803a1c9a014c5750052069c00e84a90e4e385c2f1831c805300b4014801d095207d404680cb043a40b4254801d005200b40fa800b0d2e02341ba849f0311023634d820904990006000808c806f000401b408f8002023a08ac0010345044e000821a8223000409d410b80020692082c00104b9040e000819a8203000444640ff80020b5a07ec001071903e600083b481ef000408940f580024e2a079c001063503c6000831e81df000416940e780020752072c0010db5038e000830881c3000416f40df80021f1206ec0011335036e000960a81ab00049d340d380021092068c0010339033e00088e8819b00044d540cb80020352062c001033d030e0008c108183000456a40bf8002318a05ec00118d102c60008a56815f000459e40ad80023022055c00118c902a60008a3a814f000452f40a380022b12050c00115b1027e0008aba813700044fb409380022b72045c0011365022600083c2810b0004542408380022d0203dc001164901e60008b2e80ef00041e2406d80020ef2028c00118e5013e0008c3a80730004606402d895200742c984ed0a8a121a014c4a923de2d8c014802d08ae00e4110821f0eb2011201cc5d90c7217242fb848a805b12a48f68486805312a401485930a4e166434586790cea176400e8581000212040d38197017a05e4154937d0eb20932014c10900522d8c2ec84a923de0074126821f0c7215147c3402989520074489869c803b000425480290d0600e41d2801d02fe51d41e183f90e2a55e413584ed090a157c9ef401d8aea12a40148683094a0e942e9859309da149c904801d009e01f4901861f04420bf416c82f2803b00a434184a90b2613b4242855f0aba13a400e806d06d900762c084a90052164c274868309da12142ae81c5094a4614348801d07f2578c15d401d8002100c1fc864b2bc6060c1398051079a051c176801c80530004a3a84a9005a40b40059185080600a434383a5214600e44e1809b0aea164c8f782fb09da149c0bc84850aba0db404140398b36166427689c8805315d4000802d00ee01ec254869f205a461420194750b2613a42768085007201b403c83c3078a00a4173919a80f300e4254859900f600b40bf8169008900a600084a90d3e166417d871d28ea12a40bf817b0052011201cc4a9005a40b48c284030d3e164c276803907f100a603c9153005100e619a803880ef06a40d38076810b19e4323808880f712a434f86790c8e00b481691850806002c04d807b0aea164c8f784ed0a4e0214a4a80898342073c19a85df0071021600084a9005a40b4005918528ea020e0e182ab017e01cc137407b8aea12a434f85990b2613b4278807b01064c9c2434083897216e42d386790b0212040bc81610ac501ce24f807280f7000425482fa80f300041b7836d05ce0f1203bc85d045200f2037c03f0856060a016c02d07f212a4332806f00ee1a1c139802500d901de25491850cca2f0400583a50d3e428c24f806480df069c136869f0c8e19e40e781a70e2215d4170872880db) (ReplayFast.packedGroup 6 0x1400780170002004c05880071e3e0fe40058d13111202fa009d17f0001003e0008013007a3c7c05c82b7001d004e00381ff039900462ba80070f51003e24a8019001603648af838a80130014000809d001e000429390dd002611ac00080c7002a01ec0778009002212ac45e800a802b004c2358001018e01dc00a83a117861e9c41680b9092a0104783801b8956002a00ac0130002052c05c8005018615c4229867100220dacad9400980ee02e403d800907c9004e000804b0026000400a801d00590056000841f000a007a009c001000a1cc400e849f001e107c009819101aa18fc87180bf023e499a009c0050e62007405683a30022031c07380af00ee052c8be83b11c0251343d382832bc6232415682b70ef63b8c01e80d702e61e5a007c0050002003c00e8013002a02f40568011020e1b541d180270016145c03980bf230a123c07c801b025603acab992f30091006e3c4878f112e1dec39b828f044d0056009800100c2012a009c001001e007400280a9014e02c400888bd0095004638280071c2d003e000800d800a0272004c3a3074203ba003d5e300420004006800f000e160401195e3079e012400480110e420fba008cce3052d002637995e3000e003c011800d07de333c3908124800f0024af1800700460034394814f0d820122004d5e3000e09cc2ef8009006a043401180690e261c44390831100d5003e01180072bc601a4004800d0e2a006c01a800f0026004400a823b05da448200ac15d01a6177c01a810d042601a432680970ac613d434280a48027002400395e300d2006c2ef8035021a00ac1a48023000e578c00a954b00d5003e00980072bc6003c01240138e2a0d2404a80970025009674e8e7904963992011c0072bc600240068022802b0314af24009800e00340048121004a1caca0587270e261c5438886af005e0054000803b0d320074121402580120086003800d07aa0932004c0090037001c00695e300490026af1801b0042001c00481bf00023c7c0058123005201bc07d4029801206fc00d800d00023c7c091800b003a034c22c8349012a06e41ad8043072d002600480279e3e0002004c665021a002400d8007001600a4360803d00920af403383628037069c3308007001a1a3c00d890d008a009c161826b0042006401f40298042001c0068729037600f4033803e804f16b435d83ca80470904012401b8cc2187c0c64017803a000200ac5d9021208f2003d5e30196005410e821f001e005c00d818900023c7c08d80068037005c0658015043a008410f8693016e0fac3798001079e012200bc00d06b6005c349872a802f003c0658015043a0d6c10f8379000d0056007800d002e0d6caf1872b0d26005200bd5e300c900560068cdf19c206e2007c00f093e002a009c2db0001003e000848f235100362ba8000800f3ac46bc8eb7089203a2001c2450003000449d95e3000224ec92680cb00d20b4402d807d019600f4062810519790006006800b0002016408080b301ca01240018073093e044412780eb001e037c00383f90e0e07fc014811719fe0772003c00100b20034005849f0166012400380e3285e578c7588e8f0de63acc34a8130801f127c033860d110642f440d86af0efa56e44cb400d80020034007863501be004c1fc86910d1e578c15e8e7880270004007863501be02cc00380510092022c3938545046e02ac15b95f4801f0004072800d0166001c028804900b2040428585710116003c39385450d5e08dc0559269282257d41fa8829056e186406f8957098e044407594d6801f0004072800d0166001c02885710092196c1fc95e3001e129c055845308ce20748c09410801f3adc3798e90801b00342a28727000202cc024808b046e042a006c48f000e000402c81010166012404580e507f2198400686af05c2187408586790d3e032c0eb8075001e00e2006c00107f2199424780b30092022c00187150eca192c085841524aa0c540f182e306dd001e250800101ca016408080490e8a02cc00a80ef000e002c0a5850b0ae2022c2c5884f10a200343938545046e021c05e400d8002039402480590202142c00185710e8a02cc00a80ef0b16214440f907d000e002c0a5808b0cb6351c65595c708ca119c078811107ea13042288237082a129c8fd815b0a563af40118446800f127402e40018006212c068800106a60d840af40019096468486380010c16028404f90470109000e00680070006012407b874b0ad2004c1bb801500f2045403f401380064adc07b874b019e0c04009913f00c60372009c00301ee1d2c28880ff0566043a006c047000f0034059800d000e03841fc85450e4e01240458083046e040a006c00700da0124013874b092a049a003c3f90a8a01340248017218e1c3c036800d003600140c083530e964adc1778057024e44dca2580f309de140427e86e3157e004c0f080b90066001c0c280c5066e00f4b14866e800f1bfc018863f000e4fa4a49876d089500ce0a28ee72abe3caa00dc017001a0fe42a287270036178c019871903de015c89b4033802e00341fc87270036178c0a2830700ae1c3ca2580f30d32004c31a80372786044c727401b802e01b4863804907f21c9c00d8071012200cc0ee809927a244dc079869d09de004c02984430c6a18fc46480b90f8600f408982b71da5))) (q (ReplayFast.packedGroup 3 0x12c12f802d001a0e2c0038d130031003600080030016097c00e80b90059001e4148619001a34c2002c0070009002600480fe8047002442c40218012030200fc009013d00660048af4802f002430540158012026a009c009012500460048084801f4684002400d8d5e0032002c0010022001400180090145001e0038156801b1c9c005c00707f10016027800515a1002600080150012003c006801d015e00140098345011203d40038f1f07f2002c39380b5018e472492e80bf07ee3c1200ac013001e003400e8009015e001407a80b10192036c05f4013801e001c00e84bf00a900260078009002e004c13280548027) (q (ReplayFast.packedGroup 2 0x74001802100120e2c0058831002a1eac00c801101da49d4007801e800b000c000801d001200040258003001a005400c80110026000400e80210716001c00b8573061e001200cc001003a000c010816d0046414c871801b002e001c1c5400d8002012c005c001003a000c02f80208007000400e80030016) (ReplayFast.packedGroup 0 0x10096000400288750092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39270 : (runProg 6 (evenMask 217) (s39270,get4 s39270 0) p39270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h6 h8 h16 h23 h38 h64 h72 h78 h87 h90 h92 h94 h102 h120 h126
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z7776 u94 94),(R u1 Z3 1)⟩,⟨Z1003,(R Z4920 u78 78),Z1003,Z1003⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z6893 u6 6),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3849,Z194,Z194⟩,⟨(R u23 Z1151 23),(R Z5061 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2038,Z5806,Z2038,Z2038⟩,⟨(R Z2839 u87 87),(R Z6980 u6 6),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z512,Z4192,Z512,Z512⟩,⟨Z1362,Z5197,Z1362,Z1362⟩,⟨(R u107 Z2240 107),(R Z6242 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7141 u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z764,Z4512,Z764,Z764⟩,⟨Z1573,Z5363,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3413,Z7507,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z4947,Z1031,Z1031⟩,⟨Z1840,Z5690,Z1840,Z1840⟩,⟨Z2662,(R (R Z6920 u6 6) u16 16),Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3885,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1167 23),(R Z5083 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u38 (R u8 Z2064 8) 38),(R Z5956 u6 6),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7005 u6 6) u94 94),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z559,Z4242,Z559,Z559⟩,⟨(R Z1409 u92 92),Z5221,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6366 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3189 126),(R (R Z7310 u16 16) u92 92),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4561,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1589 23),Z5398,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2505 49),(R Z6784 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),Z4997,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1881,Z5722,Z1881,Z1881⟩,⟨(R u49 Z2693 49),(R Z6938 u6 6),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4080,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u8 Z1218 8),(R Z5135 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2175,(R (R Z6040 u6 6) u16 16),Z2175,Z2175⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7029 u6 6),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z614 u92 92),Z4302,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1438,Z5272,Z1438,Z1438⟩,⟨(R u45 Z2310 45),Z6434,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3262 u128 128),(R (R Z7367 u16 16) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),Z4612,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1621,Z5454,Z1621,Z1621⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,Z7635,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3793,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1122,Z5023,Z1122,Z1122⟩,⟨(R u38 Z1964 38),Z5760,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6963 u6 6),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z406,(R Z4142 u78 78),Z406,Z406⟩,⟨(R u90 Z1286 90),(R Z5159 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2219 43),(R Z6080 u6 6),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3041 107),(R Z7098 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z677,Z4358,Z677,Z677⟩,⟨Z1504,Z5311,Z1504,Z1504⟩,⟨(R u109 Z2327 109),Z6692,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,Z7430,Z3325,Z3325⟩⟩,⟨⟨Z986,Z4699,Z986,Z986⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5478,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2556 113),Z6860,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,(R Z7689 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7783 u94 94),(R u65 Z20 65)⟩,⟨Z1007,Z4927,Z1007,Z1007⟩,⟨Z1781,Z5665,Z1781,Z1781⟩,⟨Z2637,(R Z6898 u6 6),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1155 23),(R Z5066 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2046,Z5838,Z2046,Z2046⟩,⟨(R u120 Z2872 120),(R Z6988 u6 6),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4208,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1381,Z5202,Z1381,Z1381⟩,⟨(R u43 Z2244 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),Z7149,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z774,Z4528,Z774,Z774⟩,⟨(R u23 Z1577 23),Z5372,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2435,Z6740,Z2435,Z2435⟩,⟨Z3432,(R (R Z7522 u92 92) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z4955,Z1038,Z1038⟩,⟨Z1850,Z5697,Z1850,Z1850⟩,⟨(R u120 Z2666 120),(R (R Z6924 u6 6) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u8 Z302 8),Z3890,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u23 Z1172 23),(R Z5091 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u120 Z2083 120),Z5982,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2928 113),(R Z7010 u6 6),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,Z5253,Z1419,Z1419⟩,⟨(R u107 Z2276 107),Z6404,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z7328 u16 16),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,Z5407,Z1599,Z1599⟩,⟨(R u113 Z2509 113),(R Z6796 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7583,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5003,Z1096,Z1096⟩,⟨Z1886,Z5735,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R Z6943 u6 6),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4096,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u120 Z1245 120),(R Z5141 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2179,(R Z6054 u6 6),Z2179,Z2179⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7058 u16 16) u92 92),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z618,Z4328,Z618,Z618⟩,⟨Z1468,Z5280,Z1468,Z1468⟩,⟨(R u109 Z2314 109),Z6442,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3274 64),Z7400,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨Z1625,Z5459,Z1625,Z1625⟩,⟨(R u49 Z2528 49),(R Z6842 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3536,(R Z7647 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z161,Z3800,Z161,Z161⟩,⟨Z1131,Z5036,Z1131,Z1131⟩,⟨(R u38 (R Z1969 u6 6) 38),Z5773,(R u38 (R Z1969 u6 6) 38),(R u38 (R Z1969 u6 6) 38)⟩,⟨(R u126 Z2778 126),(R Z6967 u6 6),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z455,(R Z4150 u78 78),Z455,Z455⟩,⟨Z1306,(R Z5172 u78 78),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6108 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,(R Z7109 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4470,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R Z1514 u94 94),Z5318,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6716 u6 6),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3337,(R Z7455 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z991,Z4726,Z991,Z991⟩,⟨Z1678,Z5491,Z1678,Z1678⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3586,Z7708,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7792 u94 94),(R u65 Z24 65)⟩,⟨Z1016,Z4934,Z1016,Z1016⟩,⟨(R u43 Z1802 43),Z5671,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2650 u56 56),(R (R Z6907 u6 6) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1159 23),(R Z5072 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 Z2050 38),Z5846,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u120 Z2879 120),(R (R Z6995 u6 6) u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨(R u43 Z2248 43),Z6302,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7215,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z810,Z4535,Z810,Z810⟩,⟨(R u23 Z1581 23),Z5377,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2479,(R Z6767 u16 16),Z2479,Z2479⟩,⟨Z3437,(R Z7532 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z4960,Z1042,Z1042⟩,⟨Z1859,Z5708,Z1859,Z1859⟩,⟨(R u120 Z2671 120),(R (R Z6928 u6 6) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4050 u78 78),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u23 Z1203 23),(R Z5096 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5996 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7016 u6 6),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4268,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1423,Z5261,Z1423,Z1423⟩,⟨(R u45 Z2297 45),(R Z6414 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,(R (R (R Z7353 u16 16) u92 92) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z904 u26 26),Z4580,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1605,Z5443,Z1605,Z1605⟩,⟨(R u113 Z2515 113),Z6806,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z7599 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,Z5009,Z1102,Z1102⟩,⟨Z1890,Z5742,Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R (R Z6950 u6 6) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4104,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1267,(R Z5147 u78 78),Z1267,Z1267⟩,⟨Z2204,(R (R Z6064 u6 6) u92 92),Z2204,Z2204⟩,⟨(R u43 Z3009 43),(R Z7073 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z628 45),Z4332,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1473,Z5293,Z1473,Z1473⟩,⟨(R u109 Z2319 109),Z6480,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),Z7412,(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u23 Z953 23),Z4674,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u64 Z1632 64),Z5466,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2532 49),(R Z6849 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3553,(R Z7653 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z181,Z3814,Z181,Z181⟩,⟨Z1140,Z5042,Z1140,Z1140⟩,⟨Z2017,Z5780,Z2017,Z2017⟩,⟨(R u23 Z2807 23),(R (R Z6972 u6 6) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z477,(R Z4164 u78 78),Z477,Z477⟩,⟨(R u90 Z1353 90),(R Z5178 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),Z6120,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,Z7125,Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4488,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,Z5324,Z1518,Z1518⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z6721 u6 6) u92 92),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩,⟨⟨Z995,(R Z4906 u78 78),Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5498,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6884 u6 6),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3595,(R (R Z7736 u92 92) u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,Z4942,Z1022,Z1022⟩,⟨(R u107 Z1827 107),Z5677,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u56 56),(R Z6911 u6 6),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u23 Z1163 23),(R Z5078 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u8 Z2056 8),Z5861,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7001 u6 6) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4232,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1403,Z5215,Z1403,Z1403⟩,⟨(R u43 Z2252 43),Z6336,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3145 109),(R (R Z7297 u16 16) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4550,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1585,Z5385,Z1585,Z1585⟩,⟨(R Z2485 u128 128),(R Z6773 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3454,(R Z7536 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z4991,Z1077,Z1077⟩,⟨Z1870,Z5714,Z1870,Z1870⟩,⟨Z2678,(R Z6934 u6 6),Z2678,Z2678⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4058,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5127 u78 78),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6029 u6 6),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),(R Z7023 u6 6),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z604,Z4276,Z604,Z604⟩,⟨Z1433,Z5267,Z1433,Z1433⟩,⟨(R u45 Z2306 45),Z6422,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3255,(R (R Z7360 u16 16) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R Z908 u26 26),Z4600,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1614,Z5448,Z1614,Z1614⟩,⟨(R u113 Z2519 113),Z6815,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R Z7603 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,Z5015,Z1110,Z1110⟩,⟨(R Z1939 u102 102),Z5754,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,(R Z6959 u6 6),Z2731,Z2731⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4124 u78 78),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1279 u26 26),(R Z5152 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2212 43),(R Z6072 u6 6),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3031 107),Z7087,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4346,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1489,Z5300,Z1489,Z1489⟩,⟨(R u109 Z2323 109),(R Z6586 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7419,Z3318,Z3318⟩⟩,⟨⟨Z982,Z4690,Z982,Z982⟩,⟨(R u64 Z1640 64),Z5472,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2552 113),(R Z6853 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,(R Z7657 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3842,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1146 u94 94),Z5050,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2022,Z5799,Z2022,Z2022⟩,⟨(R u120 Z2819 120),(R Z6976 u6 6),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4172 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5186 u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2236 107),Z6150,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3099 u128 128),(R Z7137 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z752,Z4496,Z752,Z752⟩,⟨Z1533,Z5354,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6725 u6 6),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3394,Z7501,Z3394,Z3394⟩⟩,⟨⟨Z999,(R Z4912 u78 78),Z999,Z999⟩,⟨(R u38 Z1743 38),Z5653,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u113 Z2605 113),(R Z6888 u6 6),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,(R Z7756 u92 92),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7777 u94 94),(R u1 Z9 1)⟩,⟨Z1004,Z4921,Z1004,Z1004⟩,⟨(R Z1778 u102 102),Z5660,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2617 113),(R Z6895 u6 6),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1152 23),(R Z5062 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2041,Z5808,Z2041,Z2041⟩,⟨(R u120 Z2867 120),(R (R Z6982 u6 6) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4194,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1365,Z5198,Z1365,Z1365⟩,⟨(R u107 Z2241 107),(R Z6244 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7142 u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z767,Z4514,Z767,Z767⟩,⟨(R u23 Z1574 23),Z5364,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6735,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3415,(R Z7512 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,Z4949,Z1034,Z1034⟩,⟨Z1841,Z5692,Z1841,Z1841⟩,⟨Z2663,(R (R Z6921 u6 6) u16 16),Z2663,Z2663⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3886,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1168 23),(R Z5085 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u8 Z2067 8),Z5960,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2893,(R (R Z7006 u6 6) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z565,Z4243,Z565,Z565⟩,⟨(R Z1410 u92 92),Z5247,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2273 107),(R Z6368 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3201 126),(R (R Z7311 u16 16) u94 94),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4562,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1590 23),Z5402,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2506 113),Z6787,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,Z4999,Z1093,Z1093⟩,⟨Z1882,Z5724,Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R Z6940 u6 6),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z348 u72 72),Z4082,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1238,(R Z5137 u78 78),Z1238,Z1238⟩,⟨Z2176,(R Z6042 u6 6),Z2176,Z2176⟩,⟨(R u90 Z2987 90),(R Z7031 u6 6),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z615 u92 92),Z4322,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u26 26),Z5274,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2311 45),Z6436,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3263,(R Z7377 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u90 Z926 90),Z4620,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1622 u87 87),Z5455,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3521,(R (R Z7643 u92 92) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3794,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1124,Z5024,Z1124,Z1124⟩,⟨(R u38 (R Z1965 u6 6) 38),Z5768,(R u38 (R Z1965 u6 6) 38),(R u38 (R Z1965 u6 6) 38)⟩,⟨(R u126 Z2769 126),(R Z6964 u6 6),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4144 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1287 90),(R Z5160 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2223 43),(R Z6082 u6 6),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z7099,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z4360,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1506,Z5315,Z1506,Z1506⟩,⟨(R u109 Z2328 109),(R Z6713 u6 6),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,Z7436,Z3326,Z3326⟩⟩,⟨⟨(R Z988 u87 87),Z4700,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5480,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,(R Z7701 u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7787 u94 94),(R u65 Z21 65)⟩,⟨Z1008,Z4928,Z1008,Z1008⟩,⟨(R Z1782 u102 102),Z5666,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2644,(R (R Z6901 u6 6) u16 16),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1156 23),(R Z5067 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨(R u120 Z2873 120),(R (R (R Z6992 u6 6) u92 92) u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4210,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1382,Z5203,Z1382,Z1382⟩,⟨(R u43 Z2245 43),(R Z6280 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3124 45),Z7152,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z775,Z4530,Z775,Z775⟩,⟨Z1578,Z5373,Z1578,Z1578⟩,⟨(R Z2457 u16 16),Z6742,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,(R Z7523 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),Z4956,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1853,Z5699,Z1853,Z1853⟩,⟨(R u120 Z2667 120),(R (R Z6925 u6 6) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3892,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u23 Z1173 23),(R Z5092 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u120 Z2092 120),(R Z5989 u92 92),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2934 113),(R Z7011 u6 6),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4254,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1420,Z5255,Z1420,Z1420⟩,⟨(R u107 Z2277 107),Z6406,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z7333 u16 16) u92 92),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1601,Z5409,Z1601,Z1601⟩,⟨(R u113 Z2511 113),(R Z6797 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z7584,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1097,Z5005,Z1097,Z1097⟩,⟨Z1887,Z5737,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z6946 u6 6),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4098,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5142 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2201,(R Z6056 u6 6),Z2201,Z2201⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7059 u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4329,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨(R u109 Z2315 109),(R Z6458 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3283 64),(R Z7402 u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u23 Z941 23),Z4662,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1626,Z5461,Z1626,Z1626⟩,⟨(R u49 Z2529 49),(R Z6843 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3539,(R Z7648 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z165,Z3810,Z165,Z165⟩,⟨Z1133,Z5037,Z1133,Z1133⟩,⟨Z1996,Z5774,Z1996,Z1996⟩,⟨Z2787,(R Z6968 u6 6),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4152 u78 78),Z459,Z459⟩,⟨(R u90 Z1341 90),(R Z5173 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2227 107),Z6112,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,Z7113,Z3052,Z3052⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z4472,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨(R Z1515 u94 94),Z5320,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2333 45),(R Z6718 u6 6),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R Z7456 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z992,Z4728,Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5493,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z6870,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3587,(R (R Z7733 u92 92) u94 94),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,Z7797,(R u65 Z25 65)⟩,⟨Z1018,Z4937,Z1018,Z1018⟩,⟨Z1807,Z5673,Z1807,Z1807⟩,⟨(R Z2651 u56 56),(R (R Z6908 u6 6) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1160 23),(R Z5073 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2051 38),Z5851,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u120 Z2882 120),(R (R Z6996 u6 6) u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4220,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,Z5211,Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z6304,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7229 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z813,Z4536,Z813,Z813⟩,⟨Z1582,Z5379,Z1582,Z1582⟩,⟨(R Z2482 u128 128),(R (R Z6769 u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3439,(R Z7533 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1044 23),Z4961,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1861,Z5710,Z1861,Z1861⟩,⟨(R u120 Z2672 120),(R (R Z6930 u6 6) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4052 u78 78),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R Z5097 u78 78),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6006,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7017 u6 6),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4270,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z6416 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3213 64),(R (R Z7354 u16 16) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4586,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1608,Z5444,Z1608,Z1608⟩,⟨(R u113 Z2516 113),(R Z6809 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,(R Z7600 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1104,Z5011,Z1104,Z1104⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5744,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2720 113),(R Z6951 u6 6),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4110,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1275 u26 26),(R Z5148 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2205,(R (R Z6066 u6 6) u94 94),Z2205,Z2205⟩,⟨(R u43 Z3016 43),Z7083,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4334,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,Z5295,Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R (R Z6534 u92 92) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R Z3289 u56 56) 64),(R Z7414 u94 94),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨Z960,Z4676,Z960,Z960⟩,⟨(R u64 Z1634 64),Z5467,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2549 113),(R Z6850 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3555,(R Z7654 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z182,Z3817,Z182,Z182⟩,⟨(R Z1142 u94 94),Z5044,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2018,Z5782,Z2018,Z2018⟩,⟨(R u120 Z2815 120),(R (R Z6973 u6 6) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4166 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5180 u78 78),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6130 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3070 64),(R (R Z7128 u92 92) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4490,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1521,Z5326,Z1521,Z1521⟩,⟨(R u109 Z2356 109),(R (R Z6722 u6 6) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3361,Z7489,Z3361,Z3361⟩⟩,⟨⟨Z996,(R Z4909 u78 78),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5500,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6885 u6 6) u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3601,(R (R Z7737 u92 92) u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z4943,Z1025,Z1025⟩,⟨(R u107 Z1828 107),Z5679,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2659 120),(R (R Z6917 u6 6) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3882,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1164 23),(R Z5079 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2058 8),Z5867,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2889 120),(R (R Z7002 u6 6) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4234,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1404,Z5216,Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z6340,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3147 109),(R (R Z7298 u16 16) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4552,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u23 Z1586 23),Z5387,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2486 u128 128),Z6779,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3455,(R Z7537 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z4992,Z1078,Z1078⟩,⟨Z1875,Z5716,Z1875,Z1875⟩,⟨Z2681,(R Z6935 u6 6),Z2681,Z2681⟩⟩,⟨⟨(R u23 Z320 23),Z4062,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1212,(R Z5128 u78 78),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6032 u6 6),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7024 u6 6),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z609,Z4280,Z609,Z609⟩,⟨(R Z1434 u26 26),Z5268,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2307 45),Z6426,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3258 u128 128),(R (R Z7362 u16 16) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u90 Z920 90),Z4604,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1617,Z5449,Z1617,Z1617⟩,⟨(R u113 Z2520 113),(R Z6819 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1113,Z5016,Z1113,Z1113⟩,⟨(R u38 Z1944 38),Z5755,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2734,(R Z6960 u6 6),Z2734,Z2734⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z4126 u78 78),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u90 Z1281 90),(R Z5154 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2213 43),(R Z6073 u6 6),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),Z7090,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4348,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1490,Z5302,Z1490,Z1490⟩,⟨(R u109 Z2324 109),(R Z6588 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7425 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z983 u87 87),Z4692,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 Z1643 64),Z5474,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2553 113),Z6856,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,(R Z7658 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3843,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1147 u94 94),Z5055,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2026,Z5801,Z2026,Z2026⟩,⟨(R u120 Z2821 120),(R Z6977 u6 6),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4178 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5191 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2237 107),Z6152,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7138 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z753,Z4502,Z753,Z753⟩,⟨(R (R Z1541 u26 26) u62 62),Z5358,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6726 u6 6),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3395,(R Z7502 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z1000,(R Z4915 u78 78),Z1000,Z1000⟩,⟨(R u38 Z1744 38),Z5654,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u113 Z2612 113),(R Z6889 u6 6),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R Z7771 u94 94),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7778 u94 94),(R u1 Z18 1)⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨(R Z1779 u102 102),Z5662,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2626,(R Z6896 u6 6),Z2626,Z2626⟩⟩,⟨⟨(R Z218 u6 6),Z3858,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u23 Z1153 23),(R Z5063 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2043,Z5810,Z2043,Z2043⟩,⟨(R u120 Z2869 120),(R (R Z6983 u6 6) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4196,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1369,Z5199,Z1369,Z1369⟩,⟨Z2242,(R Z6248 u16 16),Z2242,Z2242⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩,⟨⟨Z772,Z4516,Z772,Z772⟩,⟨Z1575,Z5368,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6736,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3417,(R Z7513 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R Z1036 u92 92),Z4951,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨Z2664,(R (R (R Z6922 u6 6) u16 16) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3888,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1169 23),(R Z5087 u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2080,Z5978,Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R (R Z7007 u6 6) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,Z4244,Z568,Z568⟩,⟨(R Z1411 u92 92),Z5248,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2274 107),Z6392,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7322 u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,Z5403,Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7574,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R Z1094 u87 87),Z5001,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1884,Z5732,Z1884,Z1884⟩,⟨(R u49 Z2700 49),(R Z6941 u6 6),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4084,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u120 Z1240 120),(R Z5138 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2177,(R Z6044 u6 6),Z2177,Z2177⟩,⟨(R u90 Z2988 90),Z7041,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z616 u92 92),Z4324,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1466,Z5276,Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z6438,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3270 64),(R Z7390 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4650,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1623 u87 87),Z5457,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2526 49),Z6833,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7644 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3797,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1125,Z5026,Z1125,Z1125⟩,⟨(R u38 (R Z1966 u6 6) 38),Z5769,(R u38 (R Z1966 u6 6) 38),(R u38 (R Z1966 u6 6) 38)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6965 u6 6),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4146 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1292,(R Z5162 u78 78),Z1292,Z1292⟩,⟨(R u43 Z2224 43),(R Z6084 u6 6),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z7102,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),Z4366,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1507,Z5316,Z1507,Z1507⟩,⟨Z2329,(R Z6714 u6 6),Z2329,Z2329⟩,⟨Z3327,(R (R Z7444 u92 92) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z989,Z4706,Z989,Z989⟩,⟨(R (R Z1676 u92 92) u128 128),Z5488,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2558 113),Z6864,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3583,(R Z7702 u94 94),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7788 u94 94),(R u65 Z22 65)⟩,⟨Z1009,Z4931,Z1009,Z1009⟩,⟨Z1784,Z5667,Z1784,Z1784⟩,⟨Z2648,(R Z6904 u6 6),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1157 23),(R Z5068 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨(R u120 Z2876 120),(R (R Z6993 u6 6) u92 92),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u43 Z532 43),Z4212,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1383,Z5205,Z1383,Z1383⟩,⟨(R u43 Z2246 43),Z6298,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3125 45),Z7203,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z776,Z4532,Z776,Z776⟩,⟨Z1579,Z5375,Z1579,Z1579⟩,⟨Z2474,Z6745,Z2474,Z2474⟩,⟨Z3434,(R Z7526 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u92 92),Z4957,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1856,Z5701,Z1856,Z1856⟩,⟨Z2669,(R (R Z6926 u6 6) u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u8 Z304 8),Z3934,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1201,(R Z5093 u78 78),Z1201,Z1201⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5991 u92 92),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2942,(R Z7012 u6 6),Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),Z4256,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,Z5257,Z1421,Z1421⟩,⟨(R u107 Z2278 107),(R Z6410 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7334 u16 16) u94 94),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1602,Z5411,Z1602,Z1602⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R (R Z7588 u92 92) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1099,Z5006,Z1099,Z1099⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R Z6947 u6 6),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4100,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1254,(R Z5143 u78 78),Z1254,Z1254⟩,⟨Z2202,(R (R Z6061 u6 6) u92 92),Z2202,Z2202⟩,⟨Z2999,(R Z7062 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z625 45),Z4330,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1471,Z5284,Z1471,Z1471⟩,⟨(R u109 Z2316 109),(R Z6460 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u62 62) 64),Z7406,(R u64 (R (R Z3285 u56 56) u62 62) 64),(R u64 (R (R Z3285 u56 56) u62 62) 64)⟩⟩,⟨⟨Z944,Z4664,Z944,Z944⟩,⟨(R u64 Z1629 64),Z5463,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),(R Z6846 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,(R Z7650 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3811,Z175,Z175⟩,⟨Z1134,Z5039,Z1134,Z1134⟩,⟨Z2006,Z5776,Z2006,Z2006⟩,⟨Z2801,(R Z6969 u6 6),Z2801,Z2801⟩⟩,⟨⟨Z466,(R Z4154 u78 78),Z466,Z466⟩,⟨(R u90 Z1342 90),(R Z5175 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2228 107),Z6116,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3063 64),(R Z7119 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨(R Z1516 u94 94),Z5321,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6719 u6 6),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3351,(R Z7457 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z993,(R Z4904 u78 78),Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5494,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2587 49),Z6871,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,(R (R Z7734 u92 92) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,Z7798,(R u65 Z26 65)⟩,⟨Z1019,Z4940,Z1019,Z1019⟩,⟨(R u107 Z1815 107),Z5674,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z6909 u6 6),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1161 23),(R Z5076 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 (R u8 Z2053 8) 38),Z5854,(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨(R u120 Z2885 120),(R (R Z6997 u6 6) u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4228,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,Z5212,Z1398,Z1398⟩,⟨(R u43 Z2250 43),(R Z6314 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7261 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z822,Z4542,Z822,Z822⟩,⟨(R u23 Z1583 23),Z5381,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2483,(R (R Z6770 u16 16) u94 94),Z2483,Z2483⟩,⟨Z3451,(R Z7534 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,Z4963,Z1067,Z1067⟩,⟨Z1862,Z5711,Z1862,Z1862⟩,⟨(R u120 Z2673 120),(R Z6932 u6 6),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4054,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1206 23),(R Z5099 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2973 126),(R Z7020 u6 6),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z596,Z4273,Z596,Z596⟩,⟨Z1431,Z5263,Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z6418,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3220 64),(R (R Z7357 u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨Z1610,Z5445,Z1610,Z1610⟩,⟨(R u113 Z2517 113),Z6810,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,(R Z7601 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1106,Z5012,Z1106,Z1106⟩,⟨(R u109 Z1930 109),Z5746,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z6955 u6 6),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4112,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R Z1276 u26 26),(R Z5150 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2206,(R (R Z6068 u6 6) u94 94),Z2206,Z2206⟩,⟨(R u43 Z3018 43),(R Z7085 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4336,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1487,Z5297,Z1487,Z1487⟩,⟨(R u109 Z2321 109),(R Z6538 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7417,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z970,Z4682,Z970,Z970⟩,⟨Z1636,Z5468,Z1636,Z1636⟩,⟨(R u113 Z2550 113),(R Z6851 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3557,(R Z7655 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R Z1143 u94 94),Z5046,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,Z5787,Z2020,Z2020⟩,⟨(R u120 Z2816 120),(R Z6974 u6 6),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4168 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5182 u78 78),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6132 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3076,(R Z7129 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R Z749 u16 16),Z4492,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1522,Z5352,Z1522,Z1522⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6723 u6 6),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3392,(R Z7492 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z997,(R Z4910 u78 78),Z997,Z997⟩,⟨Z1731,Z5502,Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z6886 u6 6),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3602,(R (R Z7738 u92 92) u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z4945,Z1027,Z1027⟩,⟨Z1833,Z5687,Z1833,Z1833⟩,⟨(R u120 Z2660 120),(R (R Z6918 u6 6) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3883,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1165 23),(R Z5081 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u38 Z2060 38),(R Z5953 u6 6),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7003 u6 6) u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4236,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1407 u92 92),Z5217,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z6350,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),(R Z7303 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4554,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u23 Z1587 23),Z5389,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u49 Z2490 49),Z6780,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,Z7546,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1089 u87 87),Z4993,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1876,Z5719,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z6936 u6 6) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,Z4064,Z341,Z341⟩,⟨(R u8 Z1213 8),(R Z5132 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2155,(R (R Z6037 u6 6) u16 16),Z2155,Z2155⟩,⟨(R u126 Z2983 126),(R Z7025 u6 6),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z612 u92 92),Z4288,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1435 u26 26),Z5270,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2308 45),Z6430,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3260 u128 128),(R (R Z7365 u16 16) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z921,Z4609,Z921,Z921⟩,⟨(R Z1619 u87 87),Z5451,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),(R Z6820 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3510,Z7628,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u6 6),Z5018,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u38 Z1946 38),Z5756,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2753 38),(R (R Z6961 u6 6) u92 92),(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4130 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1283 90),(R Z5156 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2214 43),(R Z6074 u6 6),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z7092,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4350,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1492,Z5304,Z1492,Z1492⟩,⟨(R u109 Z2325 109),(R Z6592 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩,⟨⟨(R Z984 u87 87),Z4697,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1646 u16 16),Z5475,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3577,Z7667,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3845,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1149 23),(R Z5057 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2029,Z5802,Z2029,Z2029⟩,⟨Z2827,(R Z6978 u6 6),Z2827,Z2827⟩⟩,⟨⟨(R u90 Z505 90),(R Z4180 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5193,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2238 107),Z6160,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7139 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z756,Z4504,Z756,Z756⟩,⟨(R (R Z1542 u26 26) u62 62),Z5360,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6727 u6 6),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3399,(R Z7503 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1001,(R Z4916 u78 78),Z1001,Z1001⟩,⟨(R u38 Z1748 38),Z5656,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u113 Z2613 113),(R (R Z6891 u6 6) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,(R Z7772 u94 94),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7782 u94 94),(R u65 Z19 65)⟩,⟨Z1006,Z4926,Z1006,Z1006⟩,⟨(R Z1780 u102 102),Z5663,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R Z6897 u6 6),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1154 23),(R Z5064 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2044,Z5815,Z2044,Z2044⟩,⟨(R u120 Z2870 120),(R Z6987 u6 6),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4206,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1371,Z5201,Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),Z7146,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z773,Z4520,Z773,Z773⟩,⟨Z1576,Z5370,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6739 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3418,Z7517,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u92 92),Z4954,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1849,Z5695,Z1849,Z1849⟩,⟨(R u120 Z2665 120),(R (R (R Z6923 u6 6) u16 16) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z300,Z3889,Z300,Z300⟩,⟨(R u23 Z1170 23),(R Z5090 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u120 Z2081 120),Z5980,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2921 113),(R Z7009 u6 6),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4250,Z579,Z579⟩,⟨Z1418,Z5252,Z1418,Z1418⟩,⟨(R u107 Z2275 107),Z6402,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z7323 u16 16) u94 94),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1592 23),Z5405,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2508 113),Z6794,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7576,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨Z1885,Z5733,Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z6942 u6 6),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4088,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u120 Z1242 120),(R Z5139 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2178,(R Z6050 u6 6),Z2178,Z2178⟩,⟨(R u126 Z2989 126),(R Z7044 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z617 u92 92),Z4326,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1467,Z5279,Z1467,Z1467⟩,⟨(R u109 Z2313 109),Z6440,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3271 64),Z7399,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z932,Z4652,Z932,Z932⟩,⟨(R Z1624 u87 87),Z5458,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2527 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3531,(R Z7645 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3799,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1127,Z5028,Z1127,Z1127⟩,⟨(R u38 (R Z1967 u6 6) 38),Z5771,(R u38 (R Z1967 u6 6) 38),(R u38 (R Z1967 u6 6) 38)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6966 u6 6),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4148 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R Z5164 u78 78),Z1293,Z1293⟩,⟨(R u43 Z2225 43),(R Z6092 u6 6),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),(R Z7108 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4368,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1513 u94 94),Z5317,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6715 u6 6) u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,(R Z7453 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z990,Z4708,Z990,Z990⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5489,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2575,Z6866,Z2575,Z2575⟩,⟨Z3585,Z7707,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7791 u94 94),(R u65 Z23 65)⟩,⟨Z1014,Z4932,Z1014,Z1014⟩,⟨(R u43 Z1789 43),Z5669,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u56 56),(R Z6905 u6 6),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1158 23),(R Z5070 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2049,Z5844,Z2049,Z2049⟩,⟨(R u120 Z2878 120),(R (R Z6994 u6 6) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4214,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1384,Z5207,Z1384,Z1384⟩,⟨(R u43 Z2247 43),Z6300,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7206 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z809,Z4534,Z809,Z809⟩,⟨(R u23 Z1580 23),Z5376,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2476,Z6758,Z2476,Z2476⟩,⟨Z3436,(R Z7531 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u92 92),Z4959,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1858,Z5706,Z1858,Z1858⟩,⟨Z2670,(R (R Z6927 u6 6) u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z305 8),Z3946,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u23 Z1202 23),(R Z5095 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5994 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R Z7014 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z589,Z4266,Z589,Z589⟩,⟨Z1422,Z5258,Z1422,Z1422⟩,⟨Z2294,(R Z6412 u92 92),Z2294,Z2294⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7335 u16 16),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z883,Z4578,Z883,Z883⟩,⟨Z1604,Z5416,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R Z7597 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨Z1889,Z5740,Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R (R Z6949 u6 6) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4102,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1266,(R Z5145 u78 78),Z1266,Z1266⟩,⟨Z2203,(R (R Z6062 u6 6) u92 92),Z2203,Z2203⟩,⟨(R u43 Z3005 43),(R Z7065 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4331,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1472,Z5292,Z1472,Z1472⟩,⟨(R u109 Z2317 109),Z6462,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7411,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z945,Z4672,Z945,Z945⟩,⟨Z1630,Z5464,Z1630,Z1630⟩,⟨(R u49 Z2531 49),(R Z6848 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3542,(R Z7652 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z176,Z3813,Z176,Z176⟩,⟨Z1137,Z5041,Z1137,Z1137⟩,⟨Z2008,Z5778,Z2008,Z2008⟩,⟨Z2804,(R Z6971 u6 6),Z2804,Z2804⟩⟩,⟨⟨Z472,(R Z4156 u78 78),Z472,Z472⟩,⟨(R u90 Z1343 90),(R Z5177 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2229 107),Z6118,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3065 64),Z7120,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4480,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1517 u94 94),Z5322,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),(R Z6720 u6 6),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,(R Z7458 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z994,(R Z4905 u78 78),Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5496,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R (R Z7735 u92 92) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,Z7803,(R u65 Z27 65)⟩,⟨Z1021,Z4941,Z1021,Z1021⟩,⟨(R u107 Z1818 107),Z5675,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u56 56),(R Z6910 u6 6),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1162 23),(R Z5077 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2054,Z5856,Z2054,Z2054⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z6999 u6 6) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4230,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,Z5213,Z1399,Z1399⟩,⟨(R u43 Z2251 43),(R Z6316 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),(R Z7294 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4544,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1584,Z5384,Z1584,Z1584⟩,⟨(R Z2484 u128 128),(R Z6772 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3452,(R Z7535 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z4965,Z1076,Z1076⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨Z2674,(R Z6933 u6 6),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z309 8),Z4056,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5101 u78 78),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6020,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2976 90),(R Z7022 u6 6),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z602,Z4274,Z602,Z602⟩,⟨Z1432,Z5265,Z1432,Z1432⟩,⟨(R u45 Z2301 45),Z6420,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,(R (R Z7358 u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z907 u26 26),Z4596,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1611,Z5447,Z1611,Z1611⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R Z7602 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R u109 Z1931 109),Z5751,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z6956 u6 6),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4120,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1278 u26 26),(R Z5151 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2211 43),(R Z6070 u6 6),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3028 107),(R Z7086 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4344,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1488,Z5298,Z1488,Z1488⟩,⟨(R u109 Z2322 109),(R Z6560 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7418,Z3317,Z3317⟩⟩,⟨⟨Z971,Z4684,Z971,Z971⟩,⟨(R u64 Z1638 64),Z5470,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2551 113),(R Z6852 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z7656 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3830,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1145 u94 94),Z5048,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2021,Z5796,Z2021,Z2021⟩,⟨(R u120 Z2818 120),(R Z6975 u6 6),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4170 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5184 u78 78),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2234 107),Z6140,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3080,(R Z7134 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z750,Z4494,Z750,Z750⟩,⟨Z1527,Z5353,Z1527,Z1527⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6724 u6 6),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3393,Z7493,Z3393,Z3393⟩⟩,⟨⟨Z998,(R Z4911 u78 78),Z998,Z998⟩,⟨(R u38 Z1742 38),Z5507,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2604 113),(R Z6887 u6 6),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3604,(R Z7748 u92 92),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z4946,Z1028,Z1028⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨(R u120 Z2661 120),(R (R Z6919 u6 6) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3884,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u23 Z1166 23),(R Z5082 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u38 (R u8 Z2062 8) 38),(R Z5954 u6 6),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7004 u6 6) u94 94),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4241,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1408 u92 92),Z5219,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2271 107),Z6352,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3151 109),(R Z7308 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4556,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1588,Z5397,Z1588,Z1588⟩,⟨(R u49 Z2496 49),Z6781,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3458,(R Z7569 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1090 u87 87),Z4995,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R (R Z6937 u6 6) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,⟨(R u8 Z1215 8),(R Z5133 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2170,(R (R Z6038 u6 6) u16 16),Z2170,Z2170⟩,⟨(R u126 Z2984 126),(R Z7027 u6 6),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z613,Z4296,Z613,Z613⟩,⟨(R Z1436 u26 26),Z5271,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2309 45),Z6432,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3261 u128 128),(R (R Z7366 u16 16) u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u90 Z923 90),Z4611,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1620 u87 87),Z5453,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2523 49),Z6822,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3512,(R Z7634 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R Z1119 u6 6),Z5020,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u38 Z1955 38),Z5758,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z6962 u6 6) u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z4132 u78 78),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u90 Z1284 90),(R Z5158 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2216 43),(R Z6078 u6 6),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),(R Z7097 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4352,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1503,Z5306,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3322,Z7429,Z3322,Z3322⟩⟩,⟨⟨(R Z985 u87 87),Z4698,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨(R u113 Z2555 113),Z6858,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,Z7683,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3847,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1150 23),(R Z5058 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2032,Z5804,Z2032,Z2032⟩,⟨Z2830,(R Z6979 u6 6),Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),(R Z4188 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5196,Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z6182,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3102 u92 92),(R Z7140 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨Z1572,Z5362,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6728 u6 6),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3412,Z7504,Z3412,Z3412⟩⟩,⟨⟨Z1002,(R Z4918 u78 78),Z1002,Z1002⟩,⟨(R u38 Z1749 38),Z5657,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u113 Z2614 113),(R (R Z6892 u6 6) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R Z7773 u94 94),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39270 ok39270)
