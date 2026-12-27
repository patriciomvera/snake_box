import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 8707655927592038826022) (lf 57349)) (node (lf 1035927981061849222) (lf 8264961083723387158552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926223028280) (lf 140751649488910) (lf 175926223028280) (lf 175926223028280)) (node (lf 132506789404873) (lf 855787292689154060) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110510650499207) (lf 10939990040) (lf 846774598292095024) (lf 110510650499207)) (node (lf 59926403915789) (lf 123155906297886) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053955576127045770) (lf 1044951123838697520) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 6789140490831622602772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898509) (lf 109964249694280) (lf 9003074058645175894072) (lf 44531361898509)) (node (lf 35737416572945) (lf 9372026947921477763116) (lf 35737416572945) (lf 35737416572945)) (node (lf 974871) (lf 114358336749576) (lf 974871) (lf 974871)) (node (lf 16443580601) (lf 12617859114) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094462613) (lf 864770297587679248) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655849) (lf 1144019866924777536) (lf 3825655849) (lf 3825655849)) (node (lf 1585320401457348688) (lf 96766418878476) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3342697) (lf 8781505954281794551846) (lf 1335443)) (node (lf 57728185999397) (lf 9371873814539030609944) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 14161412144) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315742763) (lf 1153049057351761932) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399556) (lf 1008913529518686238) (lf 1098981674983522352) (lf 7379454317793767399556)) (node (lf 130304007577741) (lf 927833887449923624) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 950367285863284792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1153018271562596372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015049) (lf 1080977167783411779) (lf 140753059151976) (lf 97316511015049)) (node (lf 864788446778294416) (lf 1080973869248479278) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798002143725928598) (lf 1153012773199069192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 134152230699056) (lf 2089211) (lf 2089211))) (node (node (lf 14832607381) (lf 8855301925681393827856) (lf 14832607381) (lf 14832607381)) (node (lf 12953526425) (lf 139651802185806) (lf 12953526425) (lf 12953526425)) (node (lf 1892515) (lf 6789140486433576091660) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 9002776810074652622884) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 9002803834970951778346) (lf 10000375941)) (node (lf 97318121808009) (lf 6715389548831227346974) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 16376389748) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 1153011674090078222) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206988890464952324) (lf 1080958476085461027) (lf 1153051258790969392) (lf 1206988890464952324)) (node (lf 61026184060967) (lf 109962437656616) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716465226540187664) (lf 140751649882174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395719213236274) (lf 8707908119275567382548) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 5829855753602429288464) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 7852154917) (lf 8265006136212335362102) (lf 7852154917) (lf 7852154917)) (node (lf 761883) (lf 8707691939896383438856) (lf 761883) (lf 761883)) (node (lf 141304358953151) (lf 17181376568) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 122058542669966) (lf 7379409281792660979736) (lf 122058542669966) (lf 122058542669966)) (node (lf 137451571396778) (lf 1004392885984198664) (lf 137451571396778) (lf 137451571396778)) (node (lf 6778560549) (lf 1153012773467504652) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 846777896021721124) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 107212047761424) (lf 1044938479052324906) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 8264961087021922041886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 1044951123033391140) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090831) (lf 1153052356020912142) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 87420906365067) (lf 107214598209590) (lf 8707908135768241799218) (lf 87420906365067)) (node (lf 26941189365801) (lf 1008900880973807660) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898621072) (lf 7231754255613330292744) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023655) (lf 129753378816036) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 86871082516496) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 7600959383852160712768) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 1153052355618258952) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 134153572876356) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284316102818) (lf 6715389545532692463640) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216607263) (lf 1004393985764278284) (lf 69823216607263) (lf 69823216607263)) (node (lf 16577798375) (lf 7010555458514021908492) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 8707800041680603316260) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 846777896155938854) (lf 1106053)) (node (lf 22542605918217) (lf 8265006119719660945432) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 950350790772703252) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175145189) (lf 1062952875548573708) (lf 16175145189) (lf 16175145189))) (node (node (lf 92918464454789) (lf 1144003925751349272) (lf 846777896827027504) (lf 92918464454789)) (node (lf 97318390292621) (lf 8855364983772758523934) (lf 97318390292621) (lf 97318390292621)) (node (lf 100948774286038799349235726) (lf 1098994319367241776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510992432) (lf 1153011674492731412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175837705) (lf 13826023502) (lf 1044939579771912254) (lf 26939175837705)) (node (lf 91882494582086001678942224) (lf 100061195714606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777863) (lf 17180983304) (lf 1777863) (lf 1777863)) (node (lf 17248755897) (lf 130853293113386) (lf 17248755897) (lf 17248755897))) (node (node (lf 119309428007061) (lf 1080943082922688528) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 113263120072776) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564942032) (lf 104463000387596) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3162479) (lf 9002947947960004640806) (lf 872488965)) (node (lf 57727649128457) (lf 8855446045267516456984) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 14966784056) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1153052355886694412) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 1144021518340046878) (lf 1153025970023153712) (lf 9597722763)) (node (lf 130304812884109) (lf 1144006672784932904) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 1098994319904112696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347153) (lf 9002812830075578630164) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697043081) (lf 123158389325908) (lf 140753461805166) (lf 114908697043081)) (node (lf 1080969475564830864) (lf 16107044910) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5973385241) (lf 7231889363602151653384) (lf 5973385241) (lf 5973385241)) (node (lf 208915397509228) (lf 104465550524466) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14765490324) (lf 9371846788543219826704) (lf 14765490324) (lf 14765490324)) (node (lf 12819341483) (lf 131956428636256) (lf 12819341483) (lf 12819341483)) (node (lf 1990851) (lf 8560027917512914272268) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 846773497975144484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 8707664936990316838954) (lf 13221666949)) (node (lf 128104447385737) (lf 9371720695450234617886) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 950356289404665892) (lf 13490512007) (lf 13490512007)) (node (lf 1080994218402152620) (lf 846770197963816974) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731940485) (lf 109964249595950) (lf 7674674294856513683506) (lf 9731940485)) (node (lf 61026049810471) (lf 11274977320) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353743) (lf 1062977069569114216) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 1153051256911921172) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074131) (lf 7084234350616960499728) (lf 1153052360450097232) (lf 46730922074131)) (node (lf 7852204053) (lf 8265042165009354391606) (lf 7852204053) (lf 7852204053)) (node (lf 1007643) (lf 936852085713534984) (lf 1007643) (lf 1007643)) (node (lf 9445881521099734106334) (lf 15570796648) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 8264852997332330070040) (lf 352291) (lf 352291)) (node (lf 1548461) (lf 950357387037261832) (lf 1548461) (lf 1548461)) (node (lf 15638241445) (lf 846770197829599244) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 8707691955289546227748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 8707718980185845383210) (lf 1122313)) (node (lf 15772000427) (lf 7600923336363444011038) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1099000915631702052) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144046262788374758) (lf 96766955749396) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113810124972175) (lf 1144021519950659638) (lf 1153055656971763762) (lf 113810124972175)) (node (lf 35737416622121) (lf 105564659515436) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 78074452492296) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 93469628776486) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 756683905322778640) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 9371846814931498893376) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 81373255860236) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 130855843250256) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 9371720692151699734552) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 1004403881369075724) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 9002803818478277361676) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 8781713118765142343716) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1153022670817132582) (lf 1597573)) (node (lf 57727649128487) (lf 8265042148516679974936) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744817) (lf 950367283447365652) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474212521) (lf 1153025967607234572) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187435657) (lf 107212987285534) (lf 8707691961886615994416) (lf 110511187435657)) (node (lf 130303739125925) (lf 1144001175227105310) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 950367285460631602) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 6789167512429386874900) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035244958226898321416) (lf 15033983072) (lf 1071964476071067716) (lf 10035244958226898321416)) (node (lf 132503030833321) (lf 12885426222) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023635) (lf 846766899026231304) (lf 2023635) (lf 2023635)) (node (lf 1153056760913395896) (lf 101166881374256) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 972878684850667668) (lf 100065222246416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 139651399532616) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 6567806592340562624548) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 1153052357631524902) (lf 2483134469)) (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 14966833214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 93468018163726) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 13087604776) (lf 8781587024572645507120) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 8264961092519480180776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523123217) (lf 129756533588076) (lf 44535523123217) (lf 44535523123217)) (node (lf 132506789224625) (lf 9002839851673342902292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936828446616682632) (lf 139648916504660) (lf 1153051259730493502) (lf 936828446616682632)) (node (lf 7717969971) (lf 131948912214062) (lf 7717969971) (lf 7717969971)) (node (lf 15101272265) (lf 6789194527430081380360) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 17181327410) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 131951059927056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16845873323) (lf 1144037459110920276) (lf 16845873323) (lf 16845873323)) (node (lf 7315726437) (lf 1153011673955860492) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 9002803831672416895012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 7231952432688632627242) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 10603577374) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 950360687451242532) (lf 1646665) (lf 1646665)) (node (lf 131957302001836) (lf 882808890587643918) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 774698310208405636) (lf 123158389325870) (lf 936852088532107314) (lf 774698310208405636)) (node (lf 34637770711055) (lf 8265069178910537269288) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085524113) (lf 1071986467847127148) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 96768029491236) (lf 958565) (lf 958565))) (node (node (lf 83572884127876) (lf 8855121781696298680336) (lf 1153052362060709992) (lf 83572884127876)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 140750105935880) (lf 2056413) (lf 2056413)) (node (lf 17249067233) (lf 2097340) (lf 17249067233) (lf 17249067233))) (node (node (lf 1400995) (lf 6715371531134182948888) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 1062965519663857672) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 8560054939110678544396) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 936852087592583204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 1008895936393117712) (lf 9002893906963499352106) (lf 40134926082057)) (node (lf 26941055131661) (lf 9371810767442782191646) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 1044957720237375526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144045712696983758) (lf 107762072190996) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7600770206283894702214) (lf 107215269298240) (lf 140750106329144) (lf 7600770206283894702214)) (node (lf 62126769446959) (lf 11543412780) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 1153002877594271752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 127554489745446) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759285257) (lf 8264898028930557345808) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 6567707499954620760076) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 134155988795496) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 83568521232408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 950367282910494732) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 9002812825677532119052) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440975) (lf 6494019617145101828134) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1044938478783889446) (lf 1597575)) (node (lf 31339370061861) (lf 123155503644696) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695665) (lf 14966620196) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638012073) (lf 8560226075896518934540) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379382255801213173892) (lf 13087522846) (lf 882808892869345328) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 819747494782418984) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1098994319501459506) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 6567833605142233874452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389090457605734408) (lf 17046986878) (lf 1071971073140834384) (lf 10035389090457605734408)) (node (lf 106114751733905) (lf 1080969471201902638) (lf 106114751733905) (lf 106114751733905)) (node (lf 1826967) (lf 6494001586253917896712) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 114361021104176) (lf 2056315) (lf 2056315))) (node (node (lf 2080595987) (lf 7379562399781945344016) (lf 2080595987) (lf 2080595987)) (node (lf 12416639145) (lf 9372026963314640552008) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 6125057699778824273932) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 7674611236765148987428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 7010555475006696325162) (lf 9463472261)) (node (lf 128104984289447) (lf 756691604454309918) (lf 128104984289447) (lf 128104984289447)) (node (lf 109964384813188) (lf 15570985064) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 1144021519011135528) (lf 8781695110963702595632) (lf 1206973497100812292)) (node (lf 34637904994347) (lf 864783493069537320) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192777) (lf 17181597884) (lf 62128917192777) (lf 62128917192777)) (node (lf 8892402629997261095088) (lf 1153025968144105492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 936845489248239752) (lf 1144037461594194016) (lf 8707908145663846449220) (lf 936845489248239752)) (node (lf 3825623077) (lf 1144046255204073518) (lf 3825623077) (lf 3825623077)) (node (lf 14564270233) (lf 1153018270757289992) (lf 14564270233) (lf 14564270233)) (node (lf 14093884494345342271550) (lf 114361557975096) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 86441664369572064459407374) (lf 9372026932528314974224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845791403) (lf 950340894362599432) (lf 16845791403) (lf 16845791403)) (node (lf 7852630117) (lf 846767998806310924) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 7674647265562168016932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 9002839863767970807850) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 1144001175226794014) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 950363985986175012) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856700463) (lf 8781505941087655018510) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 139651063988270) (lf 140750106279986) (lf 43433863553039)) (node (lf 91277957880799342247591950) (lf 8855446054063609479208) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1008921229322158224) (lf 6272523563778688778248) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 104464611000356) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691241495) (lf 711647909048991760) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091763) (lf 1008906378532257846) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056403) (lf 1153049057083326472) (lf 2056403) (lf 2056403)) (node (lf 17248952545) (lf 17181425726) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 756688305919426584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 14161117196) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 1153014972490792972) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 1098981674178215972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869320014209030) (lf 1080971122617221136) (lf 9003074050948594499626) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 8265042151815214858270) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 950360688256548912) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856946225) (lf 17181081620) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 1080971125838446656) (lf 8707746009480191049784) (lf 927828394254614662)) (node (lf 62125695672361) (lf 8855364991469339918380) (lf 62125695672361) (lf 62125695672361)) (node (lf 729111) (lf 96766150443016) (lf 729111) (lf 729111)) (node (lf 16577798329) (lf 17181229094) (lf 16577798329) (lf 16577798329))) (node (node (lf 84628054252196339615170568) (lf 94567664025616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651826838) (lf 8855365002464456196160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1153002877862707212) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 17181802604) (lf 3293453) (lf 3293453))) (node (node (lf 819747502366670982) (lf 7084369463003828371480) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1581121) (lf 1062965519932293132) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 8560117989505461846028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375445) (lf 6789194543922755797030) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 1153018272770555942) (lf 90117)) (node (lf 1384489) (lf 9371765728147973521432) (lf 1384489) (lf 1384489)) (node (lf 175926223028272) (lf 140752454795278) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257865) (lf 882808890453426188) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001325703) (lf 13087473688) (lf 7674647272159237783600) (lf 92919001325703)) (node (lf 11068532859376786292772) (lf 131951999451166) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1044957720908464176) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 846766899831537684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854089) (lf 1008916280780783688) (lf 1153051259327840312) (lf 26939175854089)) (node (lf 62126769446953) (lf 864791188308672558) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038938879508502) (lf 127552476479496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443449529) (lf 107763548586026) (lf 16443449529) (lf 16443449529))) (node (node (lf 101715094462601) (lf 900799095143514128) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655833) (lf 8855446067257749012544) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457315920) (lf 97865930522636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 6789149506826970382372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3195245) (lf 9002866883166711824422) (lf 1597587)) (node (lf 57727112224777) (lf 1008889885857841176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620096901296) (lf 14966718512) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449960491) (lf 8781713105571002810380) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 1080953531370700830) (lf 140750106263600) (lf 1006739467)) (node (lf 103915460010125) (lf 92364614254632) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 1004417078461595704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 6789203541226405904404) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114908697059465) (lf 123151745450019) (lf 1071986466303623276) (lf 114908697059465)) (node (lf 1080969475564863656) (lf 1144024264971190318) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 17181311024) (lf 2056435) (lf 2056435))) (node (node (lf 14832607373) (lf 9371810759746200797200) (lf 14832607373) (lf 14832607373)) (node (lf 12416524441) (lf 15033172052) (lf 12416524441) (lf 12416524441)) (node (lf 1990891) (lf 846766899294666764) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1153014974101405732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1153018273038991402) (lf 11074117765)) (node (lf 128104984289445) (lf 94568603549726) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 2097363) (lf 5302198343) (lf 5302198343)) (node (lf 132507057873069) (lf 846767998940528654) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731940491) (lf 1080958476085649452) (lf 1153052358302613552) (lf 9731940491)) (node (lf 61026184060943) (lf 900812290088566824) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085573321) (lf 140752455188542) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 1153049057888632852) (lf 16846332147) (lf 16846332147))) (node (node (lf 945853788350218387) (lf 6346364587667236257808) (lf 8781695128555888640080) (lf 945853788350218387)) (node (lf 7852154901) (lf 9371810780636921724982) (lf 7852154901) (lf 7852154901)) (node (lf 680011) (lf 1153022668803866632) (lf 680011) (lf 680011)) (node (lf 141304358887615) (lf 12752224318) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552427150) (lf 86871619387416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 137451705614506) (lf 1004393985495842824) (lf 137451705614506) (lf 137451705614506)) (node (lf 15906709733) (lf 6494019602851450667020) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 7010591500505180471332) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 819734300642795536) (lf 1062952877561839658) (lf 11208417415)) (node (lf 10994736873683535806474) (lf 9371765731446508404766) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147913) (lf 1044957720103157796) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735783) (lf 90169885884436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113809185431691) (lf 1008906383028650038) (lf 8781713126461723738162) (lf 113809185431691)) (node (lf 35737416622125) (lf 1080958476085477420) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 8559919828922833928200) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 130852890460196) (lf 2023607) (lf 2023607))) (node (node (lf 10671546515) (lf 8264852992934283558928) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 900825484228100160) (lf 105015777091735) (lf 105015777091735)) (node (lf 794717) (lf 78074720927756) (lf 794717) (lf 794717)) (node (lf 3252619) (lf 17181474884) (lf 3252619) (lf 3252619))) (node (node (lf 8412490009117514285188) (lf 94568200896536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 950356287794053132) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 7231916387398939181068) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 9002947946860493013028) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7010591501604692099110) (lf 1138821)) (node (lf 57727112241189) (lf 9371810764144247308312) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744829) (lf 950356288330924052) (lf 141300197744829) (lf 141300197744829)) (node (lf 132506789388489) (lf 1071960074803331084) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110511187370117) (lf 1144021517937393688) (lf 7010591507102250238000) (lf 110511187370117)) (node (lf 130304007577771) (lf 9371873817837565493278) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 950360688390766642) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 8707610881700160389140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44531361882121) (lf 1335380) (lf 140750240579646) (lf 44531361882121)) (node (lf 91882494649641645491159056) (lf 1008906378532012078) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641)) (node (lf 15638143161) (lf 134151828045866) (lf 15638143161) (lf 15638143161))) (node (node (lf 119309428007049) (lf 1143993478645399568) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543145) (lf 13422461000) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564909264) (lf 107761535320076) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375385) (lf 8707610890496253411364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1153049059096592422) (lf 1409359877)) (node (lf 57728185999369) (lf 9371954879332323426328) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 1728700) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 8707529813608332689422) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 864783498371137576) (lf 8707746005082144538672) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 7084369471799921393704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1099000916973879352) (lf 1712209) (lf 1712209)) (node (lf 141303419347121) (lf 1153019371074240532) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 114910844559501) (lf 131948912214051) (lf 140753864458356) (lf 114910844559501)) (node (lf 8855301943827363070096) (lf 17046683694) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510288969) (lf 7674611221371986198536) (lf 6510288969) (lf 6510288969)) (node (lf 208915397509212) (lf 114361155321906) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 14765490316) (lf 113259361976336) (lf 14765490316) (lf 14765490316)) (node (lf 16845889725) (lf 139653010145376) (lf 16845889725) (lf 16845889725)) (node (lf 1990819) (lf 8707601870102859120652) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 7010555471708161441828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 9002812842170206535722) (lf 13221798021)) (node (lf 101716705222793) (lf 819741997224280094) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 1004399484933111844) (lf 15503843527) (lf 15503843527)) (node (lf 1080994218402152620) (lf 7010528438015769264142) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743109) (lf 1597486) (lf 8707691962986127622194) (lf 95117487743109)) (node (lf 34637770743823) (lf 123156577386536) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573265) (lf 1071984268823871592) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 1153055654958497812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704458261) (lf 7379382255796850196496) (lf 8781713156148537688168) (lf 5704458261)) (node (lf 7852040213) (lf 9371846809433940754486) (lf 7852040213) (lf 7852040213)) (node (lf 1827037) (lf 1044938476770623496) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 15839232108) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 8855148807692109463576) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 950360685572194312) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 7010528436916257636364) (lf 16443613413) (lf 16443613413)) (node (lf 3473719) (lf 9002839860469435924516) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 1153025969620500522) (lf 13745036271623)) (node (lf 1053936882281627786) (lf 864777995511398430) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 140751649669156) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080995317913796814) (lf 97866467393556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113810124955787) (lf 900827140743299136) (lf 1062952878501363768) (lf 113810124955787)) (node (lf 26941189333009) (lf 109962706092076) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728659) (lf 846754804398145544) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 96768163708966) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 6715371526736136437776) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 113262583201856) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 6051198665889813790732) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 17181573200) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 819738698689396760) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117047) (lf 116011094343692) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911015) (lf 1153018271025725452) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 9003074047650059616292) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 855787294433984550) (lf 1138823)) (node (lf 31338833174537) (lf 8855337958876459368472) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115557171377) (lf 1044951121959649300) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175145161) (lf 7674728317161321299980) (lf 16175145161) (lf 16175145161))) (node (node (lf 110512261177481) (lf 819744752982736926) (lf 8781478938181588418608) (lf 110512261177481)) (node (lf 103915460059277) (lf 9371954882630858309662) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 1004417078058942514) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363565) (lf 8707628896098669903892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 82209907429028706310520840) (lf 16107044899) (lf 140750643232836) (lf 82209907429028706310520840)) (node (lf 106114751766673) (lf 927847081589604398) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728663) (lf 7231862342004387381256) (lf 1728663) (lf 1728663)) (node (lf 1108019664322756792) (lf 12617908272) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7969822186296669536392) (lf 7600878292670588829712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 1080973869248577608) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 6567833617236861780010) (lf 4630618117)) (node (lf 128104447402149) (lf 7084306415907579953182) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 14161576004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 96766553096206) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 1008898686447255592) (lf 9002947953457562779696) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 9371765736944066543656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 129757338894444) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419117745) (lf 1153022669609173012) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638247921714299016) (lf 139651063988308) (lf 1153052359242137662) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 139646433132590) (lf 12282388627) (lf 12282388627)) (node (lf 1843417) (lf 846773496096096264) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902529118) (lf 12617973816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399830) (lf 139647641436176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819259563) (lf 1144046255204073556) (lf 12819259563) (lf 12819259563)) (node (lf 7852597349) (lf 6272640659568023879692) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 1153018272636338212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 7674674290458467172394) (lf 2617368583)) (node (lf 8560118009301034123428) (lf 86867056115742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 1004403882979688484) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1044938477173276686) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 131952334995502) (lf 1062952878098710578) (lf 1171471)) (node (lf 61027123585063) (lf 1008898681950863400) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178546321) (lf 1099008065611399276) (lf 132505178546321) (lf 132505178546321)) (node (lf 958549) (lf 97867541135396) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 9371630615761105649680) (lf 9003083094431732973676) (lf 1237015)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827019) (lf 8707745983091911983112) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 129755123646526) (lf 17249067201) (lf 17249067201))) (node (node (lf 1466531) (lf 7084306412609045069848) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 140751649439752) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547813) (lf 8707628891700623392780) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 1044938478649671716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 1008913528579162128) (lf 8560226092389193351210) (lf 79790579942186610048679940)) (node (lf 59926672416811) (lf 109961766567966) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 1062965521677123622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1974385) (lf 127553281785876) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 1008911880586788928) (lf 8707718987882426777656) (lf 927820697673220230)) (node (lf 62125695688721) (lf 123156845821996) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726246480931749908) (lf 90169080578056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896633) (lf 129753513033766) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330428896601853558792) (lf 8855193839290336739344) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 6789068428839538032652) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 17181769832) (lf 3178765) (lf 3178765))) (node (node (lf 100616656707719) (lf 1008889885857529880) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325151) (lf 1004410478438940684) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960349040712) (lf 846777894411108364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457359) (lf 6789167522324991524902) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1071960076548161574) (lf 1204363)) (node (lf 26940786647049) (lf 131951596797976) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 14161330214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8855486620552901755048) (lf 8707800028486463782924) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454313395251101828) (lf 89620801552414) (lf 936852088397889584) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 864783491727212584) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 1099000916571226162) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 6789194534027151147028) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 79724190736521) (lf 17047249022) (lf 140751448539216) (lf 79724190736521)) (node (lf 132504104607913) (lf 1144019866924613678) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023623) (lf 6789149491433807593480) (lf 2023623) (lf 2023623)) (node (lf 1040507) (lf 127555160834096) (lf 1040507) (lf 1040507))) (node (node (lf 2080595979) (lf 105562780467216) (lf 2080595979) (lf 2080595979)) (node (lf 12416639129) (lf 13825114190) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 8560054952304818077732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 7231916403891613597738) (lf 10000343173)) (node (lf 101716168335497) (lf 8264898036627138740254) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026930679425286276) (lf 15839420524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194667) (lf 130851414065166) (lf 7584194667) (lf 7584194667))) (node (node (lf 9887652990688889487364) (lf 13087637548) (lf 1153049059767681072) (lf 9887652990688889487364)) (node (lf 61026184060971) (lf 8265006128515753967656) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750363153) (lf 17181696188) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107209818288) (lf 8707745989688981749780) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3422724115) (lf 1144037463741677664) (lf 8781713136357328388164) (lf 3422724115)) (node (lf 3825623061) (lf 7379562420672666271798) (lf 3825623061) (lf 3825623061)) (node (lf 1777817) (lf 8707664918298619166728) (lf 1777817) (lf 1777817)) (node (lf 115457101795695841518534718) (lf 127555697705016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 6346391613663047041048) (lf 105014031999119) (lf 105014031999119)) (node (lf 104466222563498) (lf 14161084424) (lf 104466222563498) (lf 104466222563498)) (node (lf 7315693637) (lf 7674593209172499939340) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 8707664933691781955620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 878288798419763216) (lf 1153022671085568042) (lf 13355786375)) (node (lf 1400875) (lf 7084369466302363254814) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 1004407181514620964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438094895) (lf 8781587005880947834894) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 878307492667850806) (lf 8707718984583891894322) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 9371954888128416448552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080978823360086160) (lf 6493884492663606050824) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800631) (lf 107763145932836) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 6715326490739862650896) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 1144014369366638646) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 8781713103371979554824) (lf 2056395) (lf 2056395)) (node (lf 17248952513) (lf 114362363281476) (lf 17248952513) (lf 17248952513))) (node (node (lf 95119098552453) (lf 8264898033328603856920) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638307647519) (lf 14966423564) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047274535) (lf 6567833600744187363340) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 140750106165284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209028) (lf 1144021517400522768) (lf 1153051258388316202) (lf 79791760605869320014209028)) (node (lf 26941055082509) (lf 8855337962174994251806) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 116011094638640) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856913489) (lf 6272631656766815633428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 1144021520621748288) (lf 9002947957855609290808) (lf 1187857)) (node (lf 35737416605713) (lf 1080958476085788716) (lf 35737416605713) (lf 35737416605713)) (node (lf 778263) (lf 97865662087176) (lf 778263) (lf 778263)) (node (lf 17248985321) (lf 96768432144426) (lf 17248985321) (lf 17248985321))) (node (node (lf 10330573028832560988168) (lf 8855211853688846254096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 9371873836529263165504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 90169349013516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 17181818990) (lf 3326221) (lf 3326221))) (node (node (lf 1035927981128999074) (lf 7379517368183718068248) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356228145) (lf 1098994316951322636) (lf 35738356228145) (lf 35738356228145)) (node (lf 13282160193960348811304) (lf 8707691942095406694412) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391829) (lf 846773498109362214) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 846774597621006374) (lf 90119)) (node (lf 26940786663461) (lf 105563317338136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 14161182740) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257833) (lf 936852085981970444) (lf 15638257833) (lf 15638257833))) (node (node (lf 110511187370119) (lf 1008895936929988632) (lf 8707664940288851722288) (lf 110511187370119)) (node (lf 11068532859376786243596) (lf 139648580960286) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 61028331806735) (lf 1062965522348212272) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722499121) (lf 8707601874500905631764) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361898505) (lf 1080973874818842696) (lf 1153055657374416952) (lf 44531361898505)) (node (lf 62125695639569) (lf 900819985864507438) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777875) (lf 129751499767816) (lf 1777875) (lf 1777875)) (node (lf 17248887001) (lf 127554758180906) (lf 17248887001) (lf 17248887001))) (node (node (lf 101715094446217) (lf 9664053264) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 9371954901322555981888) (lf 35737953558569) (lf 35737953558569)) (node (lf 1013431976714764496) (lf 101164465455116) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440913) (lf 846768000416923684) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 8707745999584586399782) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1080947480969510936) (lf 31339370061833) (lf 31339370061833)) (node (lf 565315) (lf 14161428530) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 1080971123556745246) (lf 8707718983484380266544) (lf 2885787659)) (node (lf 130304812884133) (lf 1008898681950552104) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 1044951124375568440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 846774596413046804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114910844559503) (lf 123156241842260) (lf 1099008064067895404) (lf 114910844559503)) (node (lf 1080961228892078224) (lf 688174) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510288981) (lf 6789167505832317108232) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 101167015591986) (lf 2056427) (lf 2056427))) (node (node (lf 12617678988) (lf 109960827043856) (lf 12617678988) (lf 12617678988)) (node (lf 864792845495894168) (lf 16107044948) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925315) (lf 7010501415318493364236) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 6567833613938326896676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 6789203553321033809962) (lf 13221601413)) (node (lf 101716168319113) (lf 7600833264370896437278) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 2097375) (lf 13893181639) (lf 13893181639)) (node (lf 132507057823917) (lf 7010510423617259749390) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 100066497314862) (lf 1153055656837546032) (lf 95117487743115)) (node (lf 34637770743847) (lf 8855337967672552390696) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178595529) (lf 1062965523690389572) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 8781713109969049321492) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 684626311284719632) (lf 1153049061915164752) (lf 1220629)) (node (lf 3825508373) (lf 109963377180726) (lf 3825508373) (lf 3825508373)) (node (lf 1007691) (lf 855787292420718600) (lf 1007691) (lf 1007691)) (node (lf 140204578889919) (lf 13154877508) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 303139) (lf 7600770210677578252312) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 950356287525617672) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 6567806579146423091212) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 7674674287159932289060) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 1071960076816597034) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 7379562407478526738462) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311039013061) (lf 1062965521542905892) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203907735759) (lf 91269397528596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87420906365063) (lf 1008913531129298998) (lf 9003074055346641010738) (lf 87420906365063)) (node (lf 26941189365777) (lf 1144008871808188460) (lf 26941189365777) (lf 26941189365777)) (node (lf 942163) (lf 8707493781512778776584) (lf 942163) (lf 942163)) (node (lf 17114783987) (lf 134151425392676) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 8855148803294062952464) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 8265042170506912530496) (lf 135802505339063) (lf 135802505339063)) (node (lf 761941) (lf 846754804666581004) (lf 761941) (lf 761941)) (node (lf 3293443) (lf 127557308317776) (lf 3293443) (lf 3293443))) (node (node (lf 1026913085091496068) (lf 7600833261072361553944) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575583) (lf 950357387305697292) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 8560081960708442816524) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 8707908128071660404772) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8560118003799113007142) (lf 1204357)) (node (lf 31339370061863) (lf 109961363914776) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691389105) (lf 950360686377500692) (lf 106115691389105) (lf 106115691389105)) (node (lf 132506789388457) (lf 140750105968652) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261111941) (lf 878294296917508126) (lf 7674674293757002055728) (lf 110512261111941)) (node (lf 103915460059301) (lf 1008893184392724510) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 1004403883919212594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488242360368) (lf 6494019607249497178132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44533509398541) (lf 1597524) (lf 936856487249707076) (lf 44533509398541)) (node (lf 106114751766697) (lf 1144014369366392878) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 6493992579054663139336) (lf 1777815) (lf 1777815)) (node (lf 1153056760913527000) (lf 17181261866) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 828746454143238280) (lf 7084369458605781860368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 123158724870216) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 114358605185036) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 1153012775078117412) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 9003074048749571244070) (lf 2483101701)) (node (lf 97318121824421) (lf 9372026936926361485336) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 1827004) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 90169483231246) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 878307491728326696) (lf 8560226095687728234544) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 116011228954686) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 846777894947979284) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114910844559497) (lf 131948912214083) (lf 8781713133058793504830) (lf 114910844559497)) (node (lf 1466419) (lf 1008919572671741998) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 8560054936911655288840) (lf 6510288921) (lf 6510288921)) (node (lf 208915397443676) (lf 129754318340146) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 120958896734348) (lf 9664364560) (lf 120958896734348) (lf 120958896734348)) (node (lf 12685041835) (lf 139654083887216) (lf 12685041835) (lf 12685041835)) (node (lf 8929278100447367282850) (lf 8781388846397831544844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 8560081973902582349860) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3359103) (lf 846777896424374314) (lf 1105927)) (node (lf 128105521225897) (lf 864777994169073694) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 950357388916310052) (lf 13893165191) (lf 13893165191)) (node (lf 131957302050988) (lf 7010555459613533536270) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11611021453) (lf 13086916654) (lf 9002839868166017318962) (lf 11611021453)) (node (lf 61027123585067) (lf 131952670539816) (lf 61027123585067) (lf 61027123585067)) (node (lf 132505178595473) (lf 140753059340392) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 83572547584016) (lf 9003074085033454960744) (lf 10268876947)) (node (lf 1387172460663029780) (lf 113261912113206) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1810643) (lf 1062952875280138248) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 15973449838) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351843) (lf 9371657641756916432920) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 1044951121154342920) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7231889365801174908940) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 1153022670682914852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 900827137522073616) (lf 7674728333653995716650) (lf 22541666230281)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 140752454975524) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144046262788374734) (lf 101165002326036) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124955783) (lf 12886237248) (lf 1071960077756121144) (lf 113810124955783)) (node (lf 62125695688745) (lf 8855337969871575646252) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 101166210285606) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 7084306408210998558736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 12885590080) (lf 135801968418983) (lf 135801968418983)) (node (lf 1040479) (lf 6272559594774731063308) (lf 1040479) (lf 1040479)) (node (lf 3227913) (lf 129757942218856) (lf 3227913) (lf 3227913))) (node (node (lf 56628540203047) (lf 900803493190025240) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200686117023) (lf 950363984375562252) (lf 140200686117023) (lf 140200686117023)) (node (lf 15503777959) (lf 6789203536828359393292) (lf 15503777959) (lf 15503777959)) (node (lf 3539273) (lf 1153051257985663012) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 882808892198256678) (lf 1204359)) (node (lf 57728185999399) (lf 9371846792941266337816) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197728441) (lf 1062965520469164052) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145129) (lf 8707745985290935238668) (lf 16175145129) (lf 16175145129))) (node (node (lf 110512261243017) (lf 878301993499017246) (lf 9002839867066505691184) (lf 110512261243017)) (node (lf 130303739125901) (lf 9372026940224896368670) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967751) (lf 1044951123972915250) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107217) (lf 9002776801278559600660) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389090457605750796) (lf 16107044931) (lf 1044949475376562256) (lf 10035389090457605750796)) (node (lf 132504104607917) (lf 105558753935406) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827015) (lf 8560027915313891016712) (lf 1827015) (lf 1827015)) (node (lf 1153056760108089528) (lf 104465416306736) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 972878684850667656) (lf 8264961079325340647440) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526455) (lf 1144024264971288648) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 134149814779916) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 846770199440212004) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 6789194546121779052586) (lf 4630683653)) (node (lf 101716705222823) (lf 7379454321087469649950) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907571875973) (lf 14161674320) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772246187) (lf 12617629710) (lf 15772246187) (lf 15772246187))) (node (node (lf 909820592747806859) (lf 1008913530189774888) (lf 1153035865627951152) (lf 909820592747806859)) (node (lf 8707709976289488437388) (lf 105564391079976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412305) (lf 134154580099188) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818464107210014928) (lf 1098981673104474132) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 936845489248256140) (lf 1080987066810892384) (lf 8707800059272789360708) (lf 936845489248256140)) (node (lf 16308953267) (lf 1080987063388209198) (lf 16308953267) (lf 16308953267)) (node (lf 15101272217) (lf 8560081958509419560968) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902398014) (lf 104465953177656) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399822) (lf 8265069165716397735952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16845889715) (lf 950336496316022792) (lf 16845889715) (lf 16845889715)) (node (lf 7047258181) (lf 6494001588452941152268) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 6789203550022498926628) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 8560118005998136262698) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 1008893184392413214) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 116011094540324) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574799) (lf 1062952875682791438) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603766799) (lf 131954482479150) (lf 1071960077353467954) (lf 25840603766799)) (node (lf 61026049777679) (lf 1080956277062533160) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353681) (lf 76974940848136) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443654372) (lf 101166076067876) (lf 16443654372) (lf 16443654372))) (node (node (lf 2080579607) (lf 6198817656675055681552) (lf 1153052362329145452) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 1153035862943596552) (lf 2056415) (lf 2056415)) (node (lf 141304358904033) (lf 130854635290686) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (node (lf 35738356146207) (lf 140752454746120) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 8781415867995595816972) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1062952877159186468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 1080943082922598416) (lf 8707800044979138199594) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 7600959365160463040542) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 1004403883382341674) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856946281) (lf 129752305074196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394321764490) (lf 1008913531800387648) (lf 8781505964177399201848) (lf 927828394321764490)) (node (lf 35737416605737) (lf 131952938975276) (lf 35737416605737) (lf 35737416605737)) (node (lf 729159) (lf 91268592222216) (lf 729159) (lf 729159)) (node (lf 17249001705) (lf 130853024677926) (lf 17249001705) (lf 17249001705))) (node (node (lf 10330573011789929414664) (lf 9371702673355143708688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 927847081992372288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 8707529812508821061644) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 130857722298476) (lf 3195149) (lf 3195149))) (node (node (lf 127005875314855) (lf 1080947480969199640) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833759) (lf 1044951121422778380) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282160193960349040680) (lf 7010591487311040937996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539279) (lf 846770199574429734) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1098981674312433702) (lf 1335435)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 14161362986) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 1153035863212032012) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793297612932) (lf 107212987596830) (lf 1044938479454978096) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 900812289283047464) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532717199) (lf 950363987328352312) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363537) (lf 8707655917696434176020) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 97316511015053) (lf 1008919577168183374) (lf 1062977068025610344) (lf 97316511015053)) (node (lf 132503030800529) (lf 13422362670) (lf 132503030800529) (lf 132503030800529)) (node (lf 1630359) (lf 846767998537875464) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 129754184122416) (lf 17114816755) (lf 17114816755))) (node (node (lf 12684796045) (lf 7600923328666862616592) (lf 12684796045) (lf 12684796045)) (node (lf 106115288604825) (lf 123159127523406) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990887) (lf 6493992581253686394892) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8707628904894762926116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8560081977201117233194) (lf 11074084997)) (node (lf 128105521160359) (lf 9371702681051725103134) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 15839518828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194661) (lf 17181032462) (lf 7584194661) (lf 7584194661))) (node (node (lf 1206988890464952330) (lf 927836086473162787) (lf 8781713125362212110384) (lf 1206988890464952330)) (node (lf 34637904994343) (lf 8855301938875533361192) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843385361) (lf 1062965523287736382) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464106941382832) (lf 1153029266679037972) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10134659219) (lf 1144046257687216240) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 7852204083) (lf 105565330604086) (lf 7852204083) (lf 7852204083)) (node (lf 761931) (lf 846777894142672904) (lf 761931) (lf 761931)) (node (lf 141304358985975) (lf 129754720993336) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 122056462221454) (lf 711652307095502872) (lf 122056462221454) (lf 122056462221454)) (node (lf 137451705696434) (lf 14966390792) (lf 137451705696434) (lf 137451705696434)) (node (lf 7315693605) (lf 8560036924712169029644) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 9002812838871671652388) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 774698303698001936) (lf 882808892466692138) (lf 10134610055)) (node (lf 25841543503883) (lf 7379517371482252951582) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912455614661) (lf 950373881590972452) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 1153049057485979662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81604190059559036492267526) (lf 12215148598) (lf 1153025970157371442) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 9372026945722454507560) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670224) (lf 6789032397843495747592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023667) (lf 114360215797796) (lf 2023667) (lf 2023667))) (node (node (lf 10671562903) (lf 7084261372214724771856) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957911) (lf 9371954895824997842998) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967398977738) (lf 9003074032256896827400) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 17248821441) (lf 127556503011396) (lf 17248821441) (lf 17248821441))) (node (node (lf 125905692598437) (lf 9371702677753190219800) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 950349690724188172) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449927719) (lf 6789194529629104635916) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 8707718976887310499876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432583) (lf 734173610880778264) (lf 1153055656434892842) (lf 84122371432583)) (node (lf 59926672416805) (lf 9371846796239801221150) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 122608164405296) (lf 15772278987) (lf 15772278987)) (node (lf 62129856913457) (lf 6493992585651732906004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9346855575561) (lf 13423108168) (lf 8707908139066776682552) (lf 9346855575561)) (node (lf 62126769446957) (lf 1144008871808499756) (lf 62126769446957) (lf 62126769446957)) (node (lf 974919) (lf 101164197019656) (lf 974919) (lf 974919)) (node (lf 17248985305) (lf 97867943788586) (lf 17248985305) (lf 17248985305))) (node (node (lf 10330573028832560971784) (lf 9371720687753653223440) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515577) (lf 1008911876090396736) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517712) (lf 91268860657676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 17181868148) (lf 3211535) (lf 3211535))) (node (node (lf 1035920284480454790) (lf 100065759117336) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 140751649472524) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 13282160193960214593576) (lf 9002839847275296391180) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424597) (lf 7010555472807673069606) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 8707664934791293583398) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 864774696976515096) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926222979120) (lf 14966489108) (lf 175926222979120) (lf 175926222979120)) (node (lf 128108608430249) (lf 1044938477039058956) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84122371432581) (lf 1008913529116033048) (lf 9002812845468741419056) (lf 84122371432581)) (node (lf 97318390292645) (lf 8265069173412979130398) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 1071972721602969648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 9002749779680795328532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398543) (lf 1144024269602144328) (lf 882809993186279486) (lf 44533509398543)) (node (lf 62126769446929) (lf 12214255662) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827033) (lf 134149546344456) (lf 1827033) (lf 1827033)) (node (lf 17248886969) (lf 129753781469226) (lf 17248886969) (lf 17248886969))) (node (node (lf 119307280490633) (lf 1008885487811018768) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 9372026958916594040896) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564942040) (lf 12617613324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457297) (lf 7010510435711887654948) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3309933) (lf 8707800042780114944038) (lf 1089541)) (node (lf 57728186064937) (lf 1143997876692221976) (lf 57728186064937) (lf 57728186064937)) (node (lf 1614019) (lf 14966734898) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1153051256375050252) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 1144003926154002462) (lf 8781505959779352690736) (lf 2885804043)) (node (lf 130303739076749) (lf 1080956277062221864) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1062965522885083192) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856689) (lf 8707664924895688933396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316510998665) (lf 123151745450051) (lf 140753327587436) (lf 97316510998665)) (node (lf 1080969475564863632) (lf 15033172014) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973385289) (lf 846770197561163784) (lf 5973385289) (lf 5973385289)) (node (lf 1711434936395595868) (lf 12617924658) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14765162636) (lf 8855337954478412857360) (lf 14765162636) (lf 14765162636)) (node (lf 12819341491) (lf 17046683732) (lf 12819341491) (lf 12819341491)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 6789194542823244169252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 846774597889441834) (lf 11074183301)) (node (lf 128105521160357) (lf 8855211861385427648542) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 1004393987374891044) (lf 15503794375) (lf 15503794375)) (node (lf 131957302051044) (lf 6789167509130851991566) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11610988683) (lf 107215269134382) (lf 846777896961245234) (lf 11610988683)) (node (lf 25841409253391) (lf 113260972589096) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858284177) (lf 140752455237700) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 9003074038853966594068) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893651) (lf 6715299469142098378768) (lf 8781713142954398154832) (lf 1677893651)) (node (lf 7852204069) (lf 900819986669961270) (lf 7852204069) (lf 7852204069)) (node (lf 614427) (lf 882808890184990728) (lf 614427) (lf 614427)) (node (lf 140204578824383) (lf 13960183888) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 319523) (lf 711652309645639704) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 1004399483054063624) (lf 1581245) (lf 1581245)) (node (lf 15638241477) (lf 6789167508031340363788) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 8560118002699601379364) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 819734301515366416) (lf 140750106214442) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1098994318561935396) (lf 128107132035269) (lf 128107132035269)) (node (lf 9372026984762366017742) (lf 93468420816916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113809185431687) (lf 1144014371850010678) (lf 1153051258925187122) (lf 113809185431687)) (node (lf 62125695688749) (lf 100067101294636) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 8781280757807751200776) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 17181212708) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 9371657637358869921808) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 8855337980866691924032) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 1152999579327774732) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 129756331606096) (lf 3326211) (lf 3326211))) (node (node (lf 1026915284114751620) (lf 8855211858086892765208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 950360685840629772) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 8707655913298387664908) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 1153049058962374692) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8707691956389057855526) (lf 1335429)) (node (lf 26940786663433) (lf 900803493995544600) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744825) (lf 116011094409236) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241449) (lf 8707718963693170966540) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001391241) (lf 89620801241118) (lf 8560118009296671146032) (lf 92919001391241)) (node (lf 95119232770189) (lf 1080950779504394270) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 122608164421682) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 6567806583544469602324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44533509398537) (lf 15033172035) (lf 1044942878306795588) (lf 44533509398537)) (node (lf 97318390276241) (lf 900825483422728238) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728711) (lf 6789140484234552836104) (lf 1728711) (lf 1728711)) (node (lf 1153056760913526968) (lf 97868346441776) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 972861642219094152) (lf 7379517363785671557136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825541145) (lf 131954818023496) (lf 3825541145) (lf 3825541145)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 6494019616045590200356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 1153051258119880742) (lf 4630585349)) (node (lf 101716168335525) (lf 756691601904173086) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940559313576148996) (lf 14161526846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 91268994875406) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 900827139132686376) (lf 8707800048277673082928) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 819747496795750440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434569) (lf 116011631607876) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314353) (lf 8707691946493453205524) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 792713258540826760) (lf 131954482479188) (lf 9003074061943710777406) (lf 792713258540826760)) (node (lf 3691405331) (lf 123151745450030) (lf 3691405331) (lf 3691405331)) (node (lf 5973286937) (lf 8781415865796572561416) (lf 5973286937) (lf 5973286937)) (node (lf 208914994790492) (lf 134152364916786) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 16845873331) (lf 1080987063388209236) (lf 16845873331) (lf 16845873331)) (node (lf 1876069) (lf 9002749775282748817420) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 8707655926492527198244) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 7010591503803715354666) (lf 1006706695)) (node (lf 128104984289417) (lf 900806791724908574) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 1004400584444756004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307833233580) (lf 1153018271159943182) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11610988677) (lf 123156241842222) (lf 1153022671622438962) (lf 11610988677)) (node (lf 61026049810447) (lf 139649252048936) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353737) (lf 140753059438696) (lf 132506252353737) (lf 132506252353737)) (node (lf 958579) (lf 93469494558756) (lf 958579) (lf 958579))) (node (node (lf 10268876933) (lf 8264825971336519286800) (lf 1153051262549065832) (lf 10268876933)) (node (lf 1499191) (lf 12214501430) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 1071960074534895624) (lf 1810635) (lf 1810635)) (node (lf 17249067249) (lf 16376103028) (lf 17249067249) (lf 17249067249))) (node (node (lf 1368227) (lf 756688303369289752) (lf 1368227) (lf 1368227)) (node (lf 35738356211759) (lf 1044957718224109576) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 7674611223571009454092) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 882808892064038948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 13087408144) (lf 8707746001783609655338) (lf 40133852274697)) (node (lf 26941055131685) (lf 8855301933377975222302) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 1004399485067329574) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144046262788341966) (lf 12617678868) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 711647915559436422) (lf 13087801408) (lf 1098981675520393272) (lf 711647915559436422)) (node (lf 35737416622097) (lf 113261241024556) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 8707529810309797806088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001717) (lf 12617826342) (lf 17249001717) (lf 17249001717))) (node (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 123158187999296) (lf 135802505322663) (lf 135802505322663)) (node (lf 778271) (lf 6493920523659648335884) (lf 778271) (lf 778271)) (node (lf 3293449) (lf 130857453863016) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 10200924184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 1004407179904008204) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 8707664920497642422284) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 1153055656032239652) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 936852087726800934) (lf 1335431)) (node (lf 57727112241161) (lf 10201235480) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728433) (lf 14161313828) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789159081) (lf 9002893890470824935436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6198790635083801870468) (lf 878307491057238046) (lf 1153022671488221232) (lf 6198790635083801870468)) (node (lf 103915728511141) (lf 94569274638376) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 1062965522482430002) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107185) (lf 1153014973027663892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090457605750792) (lf 16107724912) (lf 1062963873886077008) (lf 10035389090457605750792)) (node (lf 132503030833297) (lf 1008911876090232878) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023647) (lf 1153011673687425032) (lf 2023647) (lf 2023647)) (node (lf 1153055660596461752) (lf 107763951239216) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 972878684850651272) (lf 9371765723749927010320) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 9371954905720602493000) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876163) (lf 17181016076) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 7010528450110397169700) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 846773498377797674) (lf 4630814725)) (node (lf 97318121824393) (lf 7600815249972386922526) (lf 97318121824393) (lf 97318121824393)) (node (lf 125357748953282) (lf 14966980688) (lf 125357748953282) (lf 125357748953282)) (node (lf 9224444023324234301610) (lf 114358739402766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 1144006675268616232) (lf 8707908134668730171440) (lf 1155085)) (node (lf 26941189349415) (lf 7600923341861002149928) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 134155385405556) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014896) (lf 8707718968091217477652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 936845489248256136) (lf 1080987068958376032) (lf 1153035866970128452) (lf 936845489248256136)) (node (lf 1089971177395601554) (lf 1144037459110920238) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777865) (lf 8707655911099364409352) (lf 1777865) (lf 1777865)) (node (lf 14093884496544365527102) (lf 107764488110136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777367054) (lf 9371954874934276915216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16845889707) (lf 1004379691844468744) (lf 16845889707) (lf 16845889707)) (node (lf 7047258149) (lf 6789149493632830849036) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 846774597486788644) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 8707691958588081111082) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 1080950779504082974) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 122608164306980) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 140750105985038) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789811215) (lf 139648916504622) (lf 1098981675117740082) (lf 43432789811215)) (node (lf 91276186993368266130636814) (lf 1144006672785244200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080987069898670280) (lf 6124949611188743929864) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023543) (lf 12617809956) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 6346391609265000529936) (lf 1153055660864077932) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 927841584434233398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (node (lf 141304358772929) (lf 134153170223166) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3020234789) (lf 7600815246673852039192) (lf 3020234789) (lf 3020234789)) (node (lf 69823350956079) (lf 950340894631034892) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 9002776796880513089548) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1071960076413943844) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869319544422404) (lf 1080943082922860560) (lf 8781713122063677227050) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 900806792530427934) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 122608164356138) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946257) (lf 134150351650836) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394321764486) (lf 1080969474624847936) (lf 9002866893062316474424) (lf 927828394321764486)) (node (lf 26941055115281) (lf 139649520484396) (lf 26941055115281) (lf 26941055115281)) (node (lf 974937) (lf 93467615510536) (lf 974937) (lf 974937)) (node (lf 17249001657) (lf 134151559610406) (lf 17249001657) (lf 17249001657))) (node (node (lf 10330573028832560988180) (lf 6715389541134645952528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 8265069192104676802624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826975) (lf 9002677717688710758412) (lf 1826975) (lf 1826975)) (node (lf 3244301) (lf 134156257230956) (lf 3244301) (lf 3244301))) (node (node (lf 127005875298439) (lf 1143997876691910680) (lf 127005875298439) (lf 127005875298439)) (node (lf 1144019871287656606) (lf 1044957718492545036) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 108807456308923179341512744) (lf 7231952416195958210572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 7674611237864660615206) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 140750106181670) (lf 1597579)) (node (lf 31338833158153) (lf 8855364980474223640600) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 14966669354) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 8707908114877520871436) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399558) (lf 1008895937332641822) (lf 1062952877964492848) (lf 7379454317793767399558)) (node (lf 130304812916909) (lf 11274666024) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 1004407182856798264) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 9002803822876323872788) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 114908697059469) (lf 1080977167783411747) (lf 1071984267280367720) (lf 114908697059469)) (node (lf 132504104607889) (lf 927851479636181038) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023575) (lf 8560036922513145774088) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 130853695766576) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832279693) (lf 8265006115321614434320) (lf 14832279693) (lf 14832279693)) (node (lf 12953526441) (lf 131955220676686) (lf 12953526441) (lf 12953526441)) (node (lf 1892547) (lf 6567779557548658819084) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 8781415881189735350308) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 8707655929791062081578) (lf 13221568645)) (node (lf 101716705222821) (lf 774706000413687838) (lf 101716705222821) (lf 101716705222821)) (node (lf 125357547602052) (lf 16376291444) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194605) (lf 846766899428884494) (lf 7584194605) (lf 7584194605))) (node (node (lf 1206988890263601156) (lf 927836086473351212) (lf 9003074054247129382960) (lf 1206988890263601156)) (node (lf 26941189316623) (lf 9371810772940340330536) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 1062972120357503038) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 1153035863748902932) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 1144046259834699888) (lf 1153052359644790852) (lf 12013707411)) (node (lf 3422855189) (lf 864791189650931766) (lf 3422855189) (lf 3422855189)) (node (lf 1007709) (lf 8560117987306438590472) (lf 1007709) (lf 1007709)) (node (lf 141304358985967) (lf 134152767569976) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122058542669974) (lf 6715326495137909162008) (lf 122058542669974) (lf 122058542669974)) (node (lf 137451705696426) (lf 950349690455752712) (lf 137451705696426) (lf 137451705696426)) (node (lf 7852564549) (lf 8707610877302113878028) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 1153019372147982372) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 774698305241579536) (lf 936852087995236394) (lf 11208351879)) (node (lf 58827026571307) (lf 100066161770526) (lf 58827026571307) (lf 58827026571307)) (node (lf 128107132035271) (lf 1004417077119418404) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203907735787) (lf 1153051256509267982) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723237347941498886) (lf 13087719478) (lf 8707746006181656166450) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 11543101484) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 846753704886501384) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2089207) (lf 127554355527716) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 7379409277394614468624) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 109964048269376) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1153051256106614792) (lf 1810525) (lf 1810525)) (node (lf 1157564758318907584) (lf 129755526299716) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 774711505958748292) (lf 774702701878804504) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 950350790235832332) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040927463) (lf 846773496364531724) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1153025969217847332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 819744752580083736) (lf 6789203556619568693296) (lf 92918464454791)) (node (lf 59926672416781) (lf 10603888670) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 950363986791481392) (lf 13893197963) (lf 13893197963)) (node (lf 62129856716849) (lf 6567779561946705330196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854093) (lf 13423370312) (lf 1153049060304551992) (lf 26939175854093)) (node (lf 62125695672337) (lf 8855446056262632734764) (lf 62125695672337) (lf 62125695672337)) (node (lf 581655) (lf 12617580552) (lf 581655) (lf 581655)) (node (lf 17248985273) (lf 101166478721066) (lf 17248985273) (lf 17248985273))) (node (node (lf 84122774184073) (lf 819734300642885648) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543159) (lf 1080969471202066496) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457348696) (lf 93467883945996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293455) (lf 6272640672762163413028) (lf 3293455) (lf 3293455))) (node (node (lf 8486322021408760414342) (lf 819738700702728216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047669808) (lf 950356287928270862) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16175145191) (lf 1153022669072302092) (lf 16175145191) (lf 16175145191)) (node (lf 3490133) (lf 8560081975002093977638) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p30093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491e2bb9246a3b70fc48ed52b983664ade9048404a56b481c20152b38a9648ca958c08700fa0092957c577037a468c0708123246a063a956c03901a1200e42788030a054aae2a492488fbb1f7c3ee52a990aa1fce41987f2a54f01bc0bd52a58e6a49542bf52a389aa1622950c57707e606fa932c56d07c2499294fc34902e94a761f183c7083515ee29584b90af54a6e274855ca533179430d5297a2c2009294ac06f08b54a4e2b086d324414a460ae8810a45f15c4299922e894f1334253528f8dc61c42946c71b249120462bb8810a4df14ac25d857c90230f940df47938fa61f6c42788130f26204493781b2a487490c0aa881503661e6e3ef879aa5173ccc7a783471dad4a261aa87c990721f22943c177250b20343c7c8390f1d482e90581b29083210c420872ca5071f4c3ed884f10261e4c40881b30a8215fa91fc3d3247d481e903884ca47f48fc92852818aea0fb40df5263a4c61e4a93fc4990cd549f6274871d0d951fee2e1861a8f331e643fd8402a4f715d439083f30e99487e369921ea4f315d4390874ca4ef170c324527590262042939c5750e421d2a050c4490a41027e04f800901411c7e304871ea4e30e1c202526f89f215fa936c37d0e2949ae1788404a4d3197c33185aca4cf14ec0c852658cae1cda931c84f10110fa62bb83e92465484629d9210a47715b491d51a382ce468a930c0e10379497e2b381a88f1b0e343c652198a52138c90c47cf8fbe1f3a92ed1690802496e40887fb90261f6a3c6c4e30a5205540a581770f161e3442788430f261fec0d9854109e1496629b86130e29489e2b88533244d495e38d9169249249564049253909e2132928c56d0db60f4c39a524f828a06a2926c577037e0ef40b18169066d492e4049168a49315b436d83df0e69491e1f79232a48b0e9438a52438a5a15fa920c735247f213442787d3080148f61ec856f2477158c902921b108213dc421880b0afd48e636d83d3243548de36d921aa46b053c0a68024a46705a40df52318ae248be2b38586a45b111423c522ba3161caa914c8431081487e29484e30ac2052c90f52278ace1d742c352258ffe204c424872aa4471cac8c591688ffb20e43fe522189c6149490fc4f1243b17f48b4521b8ada1c6c90287351082210c428521989e205dc90bc7fb10861e3290ac7210dbe15d43a983e70e95484e0ae8190a317462c420471f8dbe15d42ff85ad0e3e197c3a4521182c20642907c37f080148364098798a4171004904c793240f213c3e952058e361caa901c15d037d076601b81d8a40302ac32847a580ea1e9441d876aa3ff18c433451db8e421bac3a545ed839e17b48ed51ef839e47fc1b485210bda47ba8ffc1cf03f6464e3709192a3af17948eb51fd8b96193a8fdc5a30c9147e629d86df0e2547de02e8520a3eb074c1b581faa3e71b8c8f8c5370c321c4a8f7c06503f947b6057826a8867109421951eb83a61b1419b51e983a61b2419b47e7900e1f9a8f3d1c50f3947960e98595066d478e2068328a3c3112401251df884a13b421851dd83a6005419b51db80ca07fa8c9c5ed0a411c5e02491928e1f1c3c2858716a3b3189432451d780be08023bac83d0ee947562e491baa3a7168c33447618ec2001a3dfc5d90cfa17d2185c7bf0615474621285bf09da10ca8aec1cd22b91e460bd87698ed21e420f2c1cd0b9207928e7c5cf239b07340f2443f884e10fa8e5c5df0c35077e0e680430546077a8e4c05f03f91f063ba883d0f81471e2e981e1839a07828e2c83b0f491ea60e6804b0baa07923b1c7630f51127e2148061093e17a422751c38c4e18a42ae51c1834215723dfc7a510761efa0fbc5ad004a07dc2d680250dda05ac1bc51bf8f7e0c220f3c1cd0ba61b140f3800d066d1ebe3d3883d0f5d46de11681cd237e078c2c88593236d46fe004800b03fa166c13551bd8c5609aa8ddc1cd03cd10f6213804b0baa10f28dcc1cd0b9207823d6c83b0f5946de0fe801304d546d62868378a367209c3bcc8070ef11dde3bb87e5906e1f928d8c0a504f202fa8d7c1cd03bd20960e6804b0baa078a3d0c825106e1e8240bc763102e163a328c63104d50aa6154864d8c9a164c32851ad8392014c16381ee81ef213c3c940f581ea004c07b51ab80a2176c0f751a9816615728d3c0b10ab946962b8853109a216128d1c0e5037946863598328a33f08441028d14a33b15c429987590b0d466e00a800902a2069a8c0c57323014666318866a97db2fb45f785208c6718cc13551978c5a199a8cac3c108f71c9439185ac88eb11ec2848474a327109c2e8843ea32307342ea81e68c5b18bc316855ca31f14e40c9518d8a7206522fec80b0bf7210c3fd458d8bfa16342fd518b9086202a8c4c47f0951461e76d823f1e2d46166bd823f1b011cf62ba85210e7a15723a2c5750a421d142ae44fb8a0213ec39a51838ae2130c8c0c445094d45fe1f38a588cdf346469882151a6919b6337859b0cd945f60bd8793109e1e2a8bdc39b22f314ec0ca51778e6a45d63cc881310ad45ce1358633032f18d42ae418d832e14340c651718bb2188c32e516f82c6070a8b6c157029605e28b5c67b0cee44728b4c5690a4a15842bf516782b206ca8b2c569097e14b42c151638a5a15ea8b0c0ad0ab9457e2d3859322bb011c0f3515b827e0cda8acc1c503b1) (ReplayFast.packedGroup 6 0x3540db53a78c6a02cc13553a58b9e184602191ba8c0f181c30885aca74718942d653a18e420ef29cfc777085d4d9e06b936709154e7630c8714a737078c00481fca7331fa43d1539781d606f29cac44f0a414e4e93a857ea72305840ca538fa4ea16029c6c50b0a3e063a9c5c51f03214e262e8843aa70f14ec30a83a30e29039e0738024a69b1584292934ca70b1d3c36f8714a7070e8c047818ca703057493091a324694dfe36f87488d970cd4365537d8db64c8a9bdc60f0b594de62ea843ea6ef05740de53758a9a069a9b9c51f03294dc63f9880ea6df05740ca536d8c2611e29b5c0b703494da60af930aa6cf151c0d852af82ba4aba9a6c14526994d96022933aa6c7055c1c18178a60f011421d47338d92456a393d2ed0e4d15b605b93068a0715b40ab86db0a06215c39953618ace46729afc48725521cca2b5c78f0ad54d7607681bca6b702a406853598ace06aa9abc51f037d4d562629334a6a714c42c253518092069a9a7c56502964d3636984f0a6971bac1fa874ca6930fcc93953478fe61e5a050c05d01414d160a59218a687195c39b53418e361cca90bd21702e54cfe2a28732a67b152439a533ba2c20342955c78b22cf03dc92992ab22cd201e30f85b10bee1904403881ca67303541f081b722ea1cd23f8c03b01311e5605786508ad71e543f8856aa66f18b424e8480a66b11142515333807e10e2998c5cb0c914cbe29987590b1546962b391a482cb05ac0b2532da41a06da993d1a3023e030c0649326a65712349548736a65304a42b381a6a64f06f4992c16300494c8e38d8734a64314b42c1531f8a1a06f298ec5370c3249be9378476a63714cc98cc5670b094c5e2a38488a62b16dc8ac53138afa17f4278530582c6050a980c7650b1d4ba6375874aa5a7171c21d528382aa4c128c8c04b232149be28d8712a447195c1ee8738a443186423a51ab8e3649928cfc6e30e2545fe2228470a2e705ac8b6c05b0a4125ee37b8520909f146c238416582ca00922b5c56b2601210e2b192228ad315a494147938ad21e4a41ec1d122e520ee29c92e8906f1b6c969471f8e9e1c7a41ac56124411e362b7878c9067010c8c8482b8a5245b2414c2f512f5129e2b984a6904715a493741d98b820762219c5bb08652086107919e9033085c8d5481387ca45fa0dac56f0369160e2b4858283df071c0f7426183920982131c1c904c509960e48264885f10942174431884a10c2244c56b091113c627184f089df138c27744f389c613ca2c0c5690b011cd62b68734837315bc0dc41b18ade06c20dbc56f036d1cde2b687368e6715b4399473b8ada1cea247c56b091d12362b5848c890f15ac243448b8ad6122a281c8130a051db641b876c8fc720f43f1479f907a1e7a403c83d10451ee641987b88f0f20cc3c346c190861b023dbc8430f6d1eee42787ba8fa31f4441548058fa220823f4c7d10fd11dfe403877e8edf201c3b7476190761d823b3c83b10511b0641a86c08b1f20642c74503900a140a003c767000d4c462ed81f1838e07c22bdc5690af506ce2b781b28afb15a42be47398ada1ce296dc53b25b54b7629c92dca4230e6c90852038aee480a8e8c03523a1475e0e791d6a3db07448f651f3873247ca8e4c1cf239148060e89200a34715dc8d1530f8bd64662319c1d10c6546262b99188886f109c21b46cb89d21b2a0a1c4eb0285078e0e681e283ff073c0ff4201839e08022c4c5710b11161e2b885868b0b15c42c241fd839e07f20fdc1cf03f507e60e781f8890310ac2404439884e10e221dc4270875128e2b984a28b1715c42c5444f8852113a135c1d104d512962b984a4894315cc25044a98ae612a23a6c5750e991d262ba8748866f074c19b515b83a6456a8bdc16122f506f62bb81bc838315dc0e0474b8aea1d2a93ec3ef257d1b96372927ca36f0a1c8db516f8aee45ba986c0c901864c2e012923502b6063a951c5670ae24a8a984c5370c261c4a983c145034d070e2bb81c2837f15dc0df5305829605da981c4470a414c060d8854709114bfe22284c708f14bf601d809d25f700540a851638a5a15a40bd928522c54be63c88814a46715d41fa9232a5ef030c01252f58ae6111429052f386920d2c7e052618aee4982231c4630a414bc61f7816906e94bbe2b885370eb2133c2c552ed8fbe2122072c0e101ca0092975c15d254115fe2b4857ea5d3134c048818f25cf147423c52e58ade05540d952e38f1e05ea970d20707fd20e63e984028fd720e43f552df89ee490296ec15d0122063a426c84f0ada213439a52db8dc60e6c38a52d9a59e101a95cc56f2571116e221845aa5af1b7c3884765800e201c3b252438ade490a328c1d10ca14b560aa8176a3b7081478851678ade0f7c8b351bd8aea476a3ffc22b1a2d1f7e40987fe8f131f7c3c447858f1e1e123f7c84f0fdd25ee181830112f505f60e891bc82e705f427c8172a5a70f741ab482da4a620b2968c70d24fa1c7a967c177259b1e3c3eb52cb902a1f742034831906620c2964c50d0a3e1c42963c7d3080919be7ff822b0cdd0d5e0f58356a58b13148c052c390aa1ef641987bca41715bc90552c1a4521f528bbc56d22ed49062b69240a57f15dc0b481c2a54b118429043738ad2158c38d92a486e30dc428f8372a57b055490c5177a2ee06ca95dc5510779)) (q (ReplayFast.packedGroup 6 0x85c5e04bc398962f0c1058bce989708241118c70978f312c5e354f18b3609aaa6fc5550aea15dca6f83bca9df50842fa54ed880a481c39c4c5784de315a659ccb318fa09f462b54638086518aa75c59303c553a660c8c2304de307aa73c5c929cb010c0f154e3a59645a265fccbf18b5538602c8130997f145428b85190a0e32fc5f654df86c20fdaa6ec5e503f5536e2f2836103f553662e48249007a078a65fc281197d535e1408c18a9a7145c2ba85710a0e1d7c3578712990715d42b886b30ebd312e6258bcf0436318a625c21d29a52f1e6258bc70446320aa6ac05903fd534e1148bc0a9a317ac0fd54cf80be07e2a66cb1301ae2602a65c61f0c812c0e1ec83df1605532601d809aa98f01640fe54c580b207e2637c0590bca07f2550caa118de311c10e8c7098df08441028c629543312c641820b18dd28de51b8aa0a987013c03a54c1a98228f41ed8ab2a9830f841ee8a30946f15cc2bb80d901aa28daa5fc45109ad52f62958b62a97715d42bb83f6a9730144a5054b7846e0164a5ac5eb03f952ce02881f0a94b15cc2bb94a4a96303ec07a54af815e03e2a56c05501f152ae33e94a98bb217daa53c05305aa5282a52c11b01e9528e02c8024a94317740f7549f8d3a19b29d8c52527612a862b98577145e035c550549d900a1eaaa4dc6730cd952662f591c8a92f02bc02f80f8a92b14d42c354938a761c52a48c3451fb1523e10e82231a61523629b853b0139522e019842f0eee02e2a44c02d22b1521e2e782910c9d508e315828b23d91e862de80310f42190293fc5d90b6e508c01847c18c4a17ac34a927e806300c48ac40bb86121f0405d54858fd21dc2a41c0cd0349520632d8736a8ff24344858024a8fb2e3c2568b9ea8f70d1419d8fa4a8f351e41a2833b1f7551e67e4833f219551de2578b8c971312cc25c8b88a8eb189432354739cf23b9c1a28f40a4df14dc93754718b86172c386546f8a56160aa36c52b09722132a35cddf1f520a0484f50cd8c56173c148864a9edf3dd478f86831edd3466418880e9a17346410e82110452342a68cd0cd0446082c68c5469a8d2428a866d0cd1a1951a67ed827b1c19519e01d809ca8bb519ca2e8dc904ee368aa2ec27928b9519e7048fd504ea418aa32c11d0256128aa31c5cf03c5518625c8916a6271494989545f8f122052a2ec2811f29516e02191aea8b309fc834545784de09cc1388fb521964fbc6f654559f423fac1398fb0a8a736bc7f5827f1f6144c61a08ecaa1533ecc6d8827f1fd941ae19c8ee69c2341ac854826f04e609c47ef913127de3842a28c2771ce9433610b8f809f7b09048d74f919f223ef413b82751bdd3ef67dd82791b3d3e468248f9105023712754cea91f7a42141378fba9f7b09cc13b8fa49d534124819827d1f213a8e2e7915c9cff3a8c7548fbd069239fa754c347068a3aa2751d0cd1d460d2c7da544fa89e367c1378ddaa89f09d41388fa4a89b3714819827b1f21512e2e781e0a893253425f8a1aa88f122c29e857c81db03b407580249c7b040c71e5445839e073412a54438b3e169433554418b2619aa374c2010dd217ac3a6543f811209540218138a76f4edc2bf543d8cae429aa1dc545090d50e638d9338a86f15441df5435888a126423c5433a3260802a18c51d02ce128c23f8024a85f18a42404ef5857e3bd2072d41501c91cce1df87330775039607281c080ff022403f8024a7df010c9f7542d815203caa15c2ff1e3950a68c88254a16b14b42bf4e1da16a042470e5427878e1082a12c093026d508e2fb9421900a1e8aa0fc50d0a3a11daa0ec27d1f2d479e2db915923ce07baa03c093280d506e36d8372a5ef032497b541989a604e2a0bc163102150560b181bea82717dca08c07526af1dbc40f53258e424d5a940c49909b948660a592188eaf059c99243ed8eae0fb42c3850d25010fb62a883ed26af4d5c1f6874aa81f14c4267858aa77b052c9de540d890215723e6d20d0f99502e1e381a8a44b033415a52198aca48623e2d22509e10d3627887c5069950266f482752081501e30b84d308e95006a009409280e40daa04c26f04f63722a03c2751bbd50067d494011f295016137827d20c5500e13b909ea80309c46d153ff84de09ec6eb53fd827a05b29fdc00925f54fe602393f78ba646ea9fac00b0036054295ec56125794fce024843e8bc714fc2bf45e18bc6178429053f18ac213c2508c5250a52149c508512ba25643641a08fda996f32dc7a7484d909a15f29f7c5cf27dd1f3e3e78800a7df0a9c8dd53ed82ae05da9f5c13f02a14fa67a1840f1ea14bb69769204a7cf1b1c8ad53e58d8a456a9f1c3bd0c660eea9f0c00b04d54ef62b293bc996f32dc79345898992162265bc3411dad323e65b8c570682323a9efc29502f94f7613485aca7b701040a853d98f9e21623e2c7df0f894f5e2988586a5134a2442953d59ac633a40848e32a7a711142628478a7a312fc2c053cf87a205649e6c569080121364268808a79701b40b953c98a6e184c23853bd82ae1b4c9de53c7866a1b529e2c00b01314a3e1ca928ea78748a439553c1815e00929dfc3e308394ef61c19218a777052c1c18176a77302ac13553b7a2ce20229dac42b0ab94ece40a8789022d4ea61f093a8a76315842be53af8cca12829d6c2f301aa045a9d5c3db2753) (ReplayFast.packedGroup 6 0x57ee17e9242abf315d4375816124f2125429055f7860e25faafac303080d57ce1e48f50abe30a3cab555ef879206b2af6c6eb07e249e2af5c5cd086d57a60b083970325579e1718b2ea9070c5ca0c518f8792520a86ec445098e548a7efc161012a0e5c8c74eb9a1ba3ae419f8fdeabcb03240d246358c6a1202af1c65324f157862b39542abbf0d7429051e188524782aeed2290e51576e17d8ae4abb30bf420355d787b62c6aaeac3271e39045e3c38116aba7031c0b245898eaa1622730c6591cc1574639f855cab9f052c3e255cd84de3f6a8d4c75525452cd68d4883c8f4b206402887a495ff2bfc17882fd15c12bfe59a82e315fd572e55282e3152d5726200920b2b8f1f542a48840ab870f64ae155c5818603240b252b785de4ada912c3172449570e1ea8b36ab830f8458b55bf819a0c3c15555bd8272126409755bb867e37b2adccfc1218e0cfc75655b7a32607faac7c5912b1d56d6215847f2469475e12891d704b154562cf84290b4a10aca8a55b389521a7425155ad815256b2aadd55b16b956c60b08378ab5f0a647de55ad80aa03baa0cc091283156ae1cf830d084556a6234846704b24de60259378ab4f10e421b843d007e171c12c55a58d2a1d22ad1c2eb1e45568602391ccab3f02a4077559d83f207ec0319192ab3707f40318374ab3310347ac5597839a074415541f783a60ccc0fb5595a8f23aba969c46725a5564e39083beab2318ac323558f8b36191aac6c04702a138f66848e3d1e45562e285850d06e9122606b8488ab13015404b55879e7a561673a81711a09552e129954b04b1560ea1b940aab030a24ab5557f808a10faabed4791d5e3a14abdc3391d4d55e64a782f313e555de150864caaeb141c2ae55738b2a168c323557185e63c42ab7c3dd137955b62e791baaad702ac0685569895604e2073c0e301cd559e13383beaacb1ea423a55638b224732ab0c5d32399557e3548134aabb03dc360555b87b62cdaaacc3cb2905190e32185acaaaf142c8da52dda7024b72a48d491037d555607481bca92307040549490aaa71c6c42655518b9a4fcaaa7c03908360de4093823700b2026aaa6c4a509521114270554b80b20802aa4c4492a45551e96a9285216955162a481b4aa8703341e481aaaa830ffc9608728aa7f4b04201553d8012002c07752b781aa0f5495b81b6aa7720a417d8a96aa730c0c17e8a96aa6f0bec203553587b2482c2a49240a7b706a49ed81aa99a33214664867d19a154ce06381aaaa6310a42738520a81b006c275940c819703140658024a6d314349b45455a8aa54c413e826f20f154c685f8277208141be6f484ed1add40ee81d827f04e241ba81dd0ab04f240eaa97c15b028554b6282851303214e2e285938aaa57057c033552988fe02d2a93cd751ad609f46b7552583a6073c1bb545984e25162a91c47908e654862e3843e80f7015401c809a80f301e4000807a912b058404783970329224e449889500494ca629a85672652161299ac4c72669547e29884c30b0950962699424a63f132c98f8584a923059c09e80248f430a043d052198da6486299bc54f266d210e3698842851718ac1454b0387c22c0aa3ecb8928f951de2599476a91f0884a4752238db6488a989c5612625521e3159486a8070d24a48532587e64c929d5c26f28051b060ac93aa89cb1394360482b870620aa98ec57526394d3e38d92509f7b00f47de41d98a524d3a0e2c1c503b110ce01984328d8f1b1c2d1859d0cd61b243a6543b8caa50ec39b468f8af612e440788310d1d546e2568443090d51b62ae933781624cda98ec4e7085214ec36f8520a44b0334158439d878e0e74892c31f21a71d6c211439d878e0e740088597239a16a436a85a50c8e4494a8e90d2a24b0c4c91250d3a1d644941a38fd4873b0f1c2d485970daa489c011808f063245ec21183370eb6546498e90d3067a0e7487550d3873a434a98ec39d22491f1636987c4873b54741e580cd06260ad421380110b2e546c8e6839d011e106c1e6917b263a06ac2af8911122e246c46f88ff0e361b6ca36551d922e18fc45d551b8022165c18980cd07960ad48e6839d07ce106a758c42b0b4a10a42cf84cb1d6154662d285970c8d545e04a9510a2874504856867922853ac633484a09d0f39fc75883391d0d545633484a8aa2709040f154fb9a1624fc32d88d49a17196432a88d89043342ca7d88211f12086c68f5511884e10a429c8476aa1f507c8c6537fa8864dfaa86c7352a1714040d9516380da458aa84c31b0845541ea82905704fa40d2a82c26f04ee4242a81c909095a23faa80c4270852024429c8472a75f13349d754ff9bba37ec1398dc6a75f10ac21493aea9fb134c04b54fb9a1634d47d682091ffd4f262138429279153e612194e6a9ef14ec27384290dc60584290428b8516192a876ce6b0682398a86ad0d521da0ce47eb549581c611fc25154758e9e4dfa9bdd4750c8e189c3a447278aca1c9c278517f898a45fa397c60526f51ca6394853f0e5d490e31f868a98fb159ca4a4c778a7e15249214c5798fa315c63b54f58012004c06854f3a9ba2f1a9efcabf14660f7c555539b808a31c62e6843e98c7495c4784c4b8012002c07c4b2d81ae2cb2623c5e5045a17249cd4bcf83a607441e04bc381564f7a40cc1c710312f065e18c4718c6))) (q (q (ReplayFast.packedGroup 6 0x50b290bc14b242e076229ec4cb0a795b6eb6d8345067e433ab6dceb306723aaa801c2090436400ab6cce79067e3cc2b6bcd5108ae444ab6ac01f00220342b69c01d001e0342b68c47d09515b3eb678301060a2c62b67c98906062602b66c015003603cab65c67d0d064552b44c00b015e5a02a79d4f32b39572e3d491cd0b9211daa2fd45f022953b6a76968895c3572c17482f515c15b262da845700f25216a42842ead8f473c15891aeac230734b0891ccad8b3c7c3a18f22ad87013c01480fd00e95b062d885db08b21a042fb56bf8b6a5a8c40c567d9dae09bc780546ba8d659f2b5ec11b0152025ca978024ad77435c7ec833921dd5ae60ca85130a32157261bcc35186e1572b5bc577276957960a795e489171fbc929848aad6b0e3490c56b383d60b722c5c5330b155ac625084a5089a03bab57c651002607f2b56c53b0e215aae01e81e4ad530874018405380a60afc0f756a79f4e3f1c1088f82ad133b4476a82271dbd3a0674083431f9551aeb44946b04f63822b44c28104fa377ab3ecfd52cfa51aaa76d4ed043a086479d54ed9e360884788533f9dca398c2768eda9d973b2c88283451fdd4c7e97a92a989d21b52935c3cf24d5151ea0b83c727b5122e246848b09fa4cfa29ec0e9263e153c25184ff8a3a06f2247c65b07ae0bbca7641b1896a14f44049689036106d60db81b509fe14042a38549091e4aa439d502187ba07ac81056a58e421d22b51c7a72d431f8c217569f805216c4b4ec457085d0a46148956cad370174030852103124fea9c7d38f244554261cf9508ad330f4c95a934ead2f135499756958a661d442c356938dbe1d3c9c35691860e4b2c9e8568f8da6486e3e284f724355a361ec968b871a1002acdc62b23d9511e0ca841b00b208dc0fe46e786e21674373959a8f2f05843718796a6271b4c989536786fe0ff23cbc39b2a4914f63f780f726cd13d63cb94470fe613d424641b18b02160c29e81b0acff158c2c05317896a122698b880909114fc629293f089df149427746cb8dce1b2a03dc11b00f550c60b19430a49b587c92651b5a36a1c528b1c38f22c5596636286d4aa8b0f84aa255d782b25962aa2c0f72a8a59fa9a3c3d107b22d6a244c0d7096a575c2c185410a7a13d40da9347091106c627c81b0aa8b0354aa256898a8216020d8c0d70362122ab03c3d52c0d59de1ea82ef01aa0b72a9dc30727a254ec40a5167a2ce59dab43d6432d0b0e2c20355d7896a160498b880896072c0caeb8b42a6e3036c9b853cf86fe4f3a9e1d20b080215249e187d48e7303dc92987370e721524a8545e38ba61b5227dc3d90fa61f6c2b4925324ea178c27d56838e360dfc91f468f8be21a3ab40c2b1239e0aaab3fd25301ee0f8427d93a8acfb09fc6d1567b8dc21c52b3cc6d32c1959de4048580aceb1b049318580ace704fcac656718e5e0962b37c5c922b9180e3018714acdb4a140ba566b82964a1ab34c3a706f14a7e2e586d483ef0cd40fb472d8e361cb20bdd29f02f558e61f09638accf13ac2748336a8771ce427e943aaccb49548d556638e9e1b7c96b870d2cc318541d2565f8e9e46f2b26c0db2c9959763668834ac731c6ca40932d10ae13e493a9600a65b520442b80db265945de38d87368f171e2c3c780f7101a45daa8dd51b27610e261c4883696c32d84b1c8b6696c312e45b0565380da594ab2dd275241a45de85a854125c931de296815507be1b6c9db8c770a8245dab2cc6db22ed595e31f872cacab184c23a55478a5a551a9c7d38f10ad594e1c4817aaca3006400f842901de128a98bc7ef01ee035c0db81b509fe4c5ab27c155036d182e29696008c03182c30055f1808657c2b26c3d5036d180630085acac9705540d953b589ce4ed2b23c4bf0b052666b238999097e2d9ab24cfa31fda09e46d855a58d525692b23c4bb09722682b22c563240945ce8b9809a89df1584277564385f60c0454b42db85e603541f0865705b559063f1881ca6cf035c9b384ff0919546eaae8808a6e31d243a58653079a511c0da85410a8e15f49b8848aa53716b423d929aa88f1e5c07b87f31012511a2a2c5452a354af60a592bcac7f0ccc0a15639897258e25b0c4b316c14a5e289815f252d49a632d8b188dcb1b9493453738a164dcab1ec78f25a958ee25c8b5eac7312b45bc563784ee3c02b1acee7040a3be29c4c049271107ce0f98066ac670bf4201563185023c72b17c4b90b0558b63e887aaa7274e4c3ed562b808e46bab14cd091dce082477c5627898e03e2b12c3d507b22c32b11c15907a206da68cc1d3039e0dea346cd190d19588610794b887f70fec7895425863a5092b0fc1d303a20eeab0ec0472ac14c3e2a8874a8feb1bac1f8927906f64c3c1e1435782b20f6c1ab41b18fea1e6c0d8561b83ae3b52587cb6907c22c3ab0cc08f063a04e2b0bc5650f89585631c94ff04f209fc81a55cf8aca573a044c089025d47de03091f6ac271aac32655478ac6551a95cc3d102b24ae2a75c04301560a3ca75826aac23165c01255ddabba202aa9dc7dd080520a6414953b2a7225cab07c2fb0805583631f8728ac17024c09c479980be03ba0d9c799036516262c486650992153c2a884a10a361d22b04c63f05fa5502b03c2f10805581692d9600ac0709140ef56018ac615faaffd219165d57f620387dd1001) (ReplayFast.packedGroup 6 0x9e4780578d84da307cbc697972f3e173cbcd915d009600f4bcc82711cce3c0c67b81092f423c2c27689acaf43173cbd05799af1a5e5cbcf8c1f0b9e09b4bcc8d952f435e4c3275799af1a5e5cbcf979b007a33540258d8b04da307c2e7915d1ad213b4a2589ad05f60bfc0878d8d2f322dfc1cf83491b095e7ebcf8d7f04de35eabcfc27b04e23b3abcec2711e015e6e136956d183d5e663548d96af2f5e3460f8efb1b0209b413a8ed10b9e4574734864f2f263c842d191bb289600341a183491e1e3c441cc8336af27168c36a5641ac821632bc8c5a30c9d5e3660f826d2f1a53a4bc897952cfa068cbc991c30c9d59f6b3e8f12af2b30841378c16af270674bc98e6904de398abc9c5cb2f263c841a58ed08133114404c579384da19340ce85cd0b9609bc99f89ad2f2633cc01c9794af27043cbc9579584da06742e685cb04de4cfc4d6864d01a202a471681072f273b743548ee6af235e34a74826d183e30747678f01033a068c73391c30c9e172c1a58f0aaf1b4fbc60fc26d2f165df4bc68c1f187a30ec783826f1e963b840ce81a3008639d499d93f71eee0ebc1a18f2c983f09b413e82731d9e307c7808c1d008606740d1933b27ee0ebc77e8e6706863c2abc6c26d2f165df477d8f1d1846308413b8ed11e26010c0d1978d26755e3e1a48f10af1b06747348043075e4fdc78783431e415e2ebc5827f04f23beabc5cf0704e23c72bbecd811b2209cc6bf5609a48e5822b35c08f2f0158265aa9609174d5816296960508015826b358bab2d2e2eb4b048a1d070e57845958af7079e0b8c3699540acd7582450e852902ae0e1cb359168ac13246c48c853b2f164e04b04921317565df45d35609ad2e2eb45d395e115ee0dfc3699608aa8318fcaa0578b879a0f449018a84af13468c97b57878a52573a9ccc3d90e7117062e08431273207123f8c7f1013200e40d357858eae14829d6d5450f064eb2bc0c53b2f015e0e18c808f025d4cae32d932aaf030e8c0ca52d18dbe4b42bbfc2ef08055df61be9203079a4972bbdc07b034d5de60de8019003e03cabbbc3ab2d6d5dd66688c7b199719e43418ccaad7b015401c96bca4e71b7c93957738626106abb8c6df26915dbe32d873aa80b1d74a02576d897621321fec2e907f917862f0861aa8bf517c2c047c58aca149c3e2576b8a661612bb4c5cb0c8d18be3178480aecf13e4b005765a756202a97ac53725e95c6e1e383e52e355d8e29d80c301925d7c03e92b1246a5d860ad9266aebf4da40ca575d8a6e11e2badc4990cd95d662e9965907755d5ea1b81aaa61f1b7c9879694aeab074c0e78370ad3b16d4b4e56e18e420fcc1df513f8bba188c16496e0a0db07bca4e85f49ac335848a88457227d34ae83684571a555d4e2e18646aea344a483382c9203d5d3e371839b0a764b6c388974d8b8a5962ba5d66722b61b242ae5749812a46329aec15f26b95d1e19c90e4a99305841bc819503220164a645745828a585aba1c2f5154d5d064148ae92e7f5cfc55e82ff12d95cfe17b82f913415cf6788833d1e1d1dde6c080fd19f11cfe2ba873f22c25cd42ae40bf8eee02fab9dc45729155ce60af916cae6f5cdc7684f8f84f23e3ab9bcefb04ea360294bc15b252d5cd6316849109015cce359832695f3195c32d8af8a80b14cc2c353ab8bf60762979c75918f945ce8bd81610736499c01d86e30a6a15c4b4b8759233a4e1c977854d22e545ae979916b222a19d488b52f3a232447c34091229fab3f54a0293ab206d3f567d48fd504e63e52877d0f11fb6081c80f471d8d361c72756cead25e643ba863d0c7067a0d1c7db50c79f820d048635731848646e2b97c3e322b55cb6ab38024aacb134c309956510414e5603e809103064e529cec53b07464e72b95c6990e395ca601585b308ae13b42189727ac8217e2b90c1852e415c961d88b34adc708fcb715723852e3ef2b90c03b04960484ac451efa3de5672b8fc5bd050200c2b8ec2c10cb95c6e2b381ab03525246020949086e714b41b9571982c20dd2b8bc39325394f1e1f2841ea51f1b8c1f183a102c20dd429d928f25b617149e3571582c20dd41bc8335288e5c4e2c885e50daa1c4ab88c38106ad5c3e0fe805922f54d0e38d9342ae1b4e4c201570b8ac65a2e296857f102a1f74b4552cb8a5a0e349659600ae131b7c3a79348ae0f01940fe57058dbe1d449a45703879e0ff490496de8e3f1b7c3a796a48e3b1c7c38e9474ae03159cb4a51f1874647c2b7fc75118f91e4e29a931889f71f4c27d879324a64cf627b933cadfb0fbc90156fb82d206fab7cc15f010a463291fc387247d5bde8938fdb04ee419a41cc3d90e7220e2b7ac5c30e1d0fee7a183fb1e655bce3a1866cade317948e456ef9cde3d3c1a48f32addb115421756eb86b607ea260c67709815ba67168ed905963b3a260c48509815b9e19f83431dc930c66188c2f0a4147be1b391eeadcb166c30d56e3852e0782131c62104c53bd62f681ff00c61482161c2c31e3e3bd471d42c3adc60b0c16a8eeaadc738cc1608e2ea1af004c005809a9fb3435c7418fd906863eda86bd0d71d4a0d0475a50d786960cfc86b4101820236023d9c67729951dfe06f877f0f651ed63d587b52dc307bc00282609eb33d447ac84091e454fb61c393ecadbf036c0ac81b6a54f14bc95356dd80aa)) (q (ReplayFast.packedGroup 6 0x1dc7688d811dd6010c117945a80ef05242ed8d7f0b7209e4136876f28a216e413982791afe05243b085db046e013c10185bb1af63b3411a9485085e1fa43b8807702e25afa3b0c5d90bb6080c2dd8761046e38bc6bd8e2d1d9a3b8c08e805f285a126476e86812c825bb2717c5db04da1dbe11f822d1dda35f402193f71dee06741a48e648ec3176c1368ed11b0238cc77581cd008602a402f822f27ee3c447908349067a18447348f0f0b2e04fc0124149840635fc2dc827904e6514413681491da23604a8980431e0a4fdc7909729086306747344149829247442dc827904da10c41168d7d1c5e010c77e4431a8a205241018d7f0b7616e413c826d1af638b408e842f0fce207c2fb86731dce105c19341498406477c6bf85bb084a16e413c81c928a2029c8d68eff1036207440f87e30ede10c4a618237009e01dc3b081492d4208b4b62cd7b2d7f067473156a19afa067473254c3840616e413994511da23bacbcb823101f6530c67c4eff84063bfab4fc4172e6508de11b8cf5045a33ca11bc23704823b328efc5bb2d4547468ef8efb1afe16e413c827328a209b478291d12a2709b47688d81007a0914a2dd3f71e22067479083491cd1477e1018d7f0b7616e413c827328a209b416382c9058a3c0c78291df2d4217da8efc6730d02477c1208d7b1db23b74773812708125cca8efce331e3e3c5478c96c52eb547461208d7b1c5a00e4093935a9e0b09b46798cf919aa08fc0218cfd27ee0674683834919d93c0e77f881d0fc65a7277fc5bb0bf135fe2dc827328a218e41368ed72f323c4c0218d7f0482090c1168cff1e923bbc77d82c71c6a3bf6054811d01a13bee22b802f2d7d35fe31c94511df63b5a67bc043183f09b48d745b99e0235fc77f91d11e06307ca288ecf0c7209b46b48efd048a08fc67b978b0b72544cbbe4efd9e1616ec22891af03c20034023803d0b2a17247338cf71e0a47543f091c51df935fea288ecf0c7209b46bf8d691e1646bc02383491ccd3bee136945b2f3135fe780820323a23c0c2dd94511d9e18e41368efb1ad25cc4b91822d1e163c1467b8ee90bb65c9cb9495131afd3beea288ecf23a23c0c2dd8c1f08a2080c31c826d2f163becbbe804327ee3c2c30885c91e0a1a0c2c6881d0fc6544c8eac03523bd4746a288ecf232309b48c84c1fa8a23b3c1368c1f23223c0a60fc63928a23b3c60f91d52d3e08fc7808cf7085a35a478597a523a206746bf569fa3aa5144767826d2d3e5cc4782569fa8a23b3c136962b183e33dca288ecf04da20947818e6728b635fcb4f87e1238a46bc00691c703c23c2c2ca97a51dfb0d0c77e8337069e0d6c77481f180a2176c10b81f0af4b5e9473351d5a8a23b3c31c826d2f165df402191af0c725e2cbbe8f01033a51447678c1f19ee399c2dc843d1e0516e613694511d9e18e4bc5977d00863bec9fb8f0b0b7247543f3881f2f625e92bdbc5c90c215ec6101822f048e3ba478285db08ae1a0c2fb51d5805609b4a288ecf0c725e2cbbe804327ee3c2c2dc91df08ae47547824c1fa8a23b3c31c826d29b23c142d897b12f163becbbe86832f6a080c1188ee90bb617d440d91c500a638c408d8c1eaf6b09b4bd9c03d235d5ec6a288ecf1f7b09b47de57af88265eb61258320af43015c0c18096a8a309dc1408d7f0c7258dca2897a12a254a6611c9298a8a309dca2857ab82560c9aa28d4511e161bfc786545184ee18e4b1b82811afe06741a59450af4307541a294859daa09dc77f4d6984da471c9fc85d327ee18441018027009600f46b4978b2f5a5cc4116823f290a3c1c73a8f5f2f363db4ac38ef30392029421285db00a201dc3b591c50ec252cc09d834f03ce3cb2a42c2791cce3c0c7828eff1dd2115cb4f817100a21fa43b880769ad3080c1368d692efa36446c58cd52e6208b411f85bb1b1e35f46c2845700a205c4a428076af335e646c35451a8a2399ab1bd6371e9541b62ed906caa2706747334007af1a09b400397ab04ea5e82003c0072f1a09b4a898fbd2f5b341413c8cf6aa27001cbc6826d0b9e544cb098d08aa2700f4a8957abaf1a3b3c13682792f555e9e2d1929e800f5e3413680072f4e09e413a97ab9dc2584c77357a98a361c32bd3c0072f1a09b476797a185023c1cb098f0ca4df1c3437186dd066d01ae78082751dad001e13680072f323a8c9b5800780d64de4bc6826d23a2001c2e796e32f42584cb98870e800f09e49bc802900d209b47af80070ba65b8cb9891c72b0e3db4bcd8203045a16d477985db00a217e49ab8076800f09e473a93791ebe01a47bb800709da17244d697a924de507c29b823f031e2b240368a16a3a309b48e8406ba6f25e34136806b23a345742d785cf2f4d01ae0358eff26f23c0c034978d04da399c0c6817123a25e84bd58f0aa3a34de47818f072f5a16ecb9891c7040608b4b93406b80d65e34136823f028f104c190406baf3209b405b8ea30349001e21280a5039200a403480b709da26b48e881a50fd25b8c0c68a1700d6051c00357ad80d206347338f0b1dfe3c0c0b897ab89da285abd4cf771ebe5e6c73a84ed17155e9e13697310052011c8d78203045a5c9c13c8f6d1ebe5e6c77985db0bf25a86b50881cae4f3c1c7828f031dd25a7c22b85db2e4d5e961a48efeaf4708fc387579b9eda115c7af57999e96) (q (ReplayFast.packedGroup 6 0x25430c9510ad0b0d1479256538ea21d6449f52398da648e2b1bc38506060ffa907c8150fba483aafac15d26394f2626993c8ab6f14dca284391872257d2a89c721276b15c42b393b4a9a31b8ca6854e18dbe4d2493d874f28853f2e38d88429d0f39fc743833b067e3f2aa68c5710a6654c2a42c59f00325212a61c2492d555276b1b8ed6a90b0c640fe545b87ba506aa28c6e30aee05a4a98543b828a48429ebc5590aaa14825bdcda11b8e09dc6fd4b1b96f6196458d52e7852e471a321c6450c8547562d9845723a946368c6853925cd4e462e99658a6d70914ab052c7851a4fda95ac0ff19a94a3e6ee8da104de371a942c6d327e14a0eb0084f72645492e688820f1f09485e9f1826b0b460cda8efc6c7066d47463e4885326f946b61c3926aa30f0bc477b5185880a4b3495349dfa56e277a57ac30707a62bd49634f7b82aa4ada7b0c207211d3cde31686709e1f12543364755aeb63dea2c4c7550b113c163ad928e8ec31d841d192129e070c04b424eff87264e4277ed39924952bd692987ef0caa12dca1d4aef812a5e024bccaeb15ea489c8d289790ace4f5ca8f8aef0ea22ba41838af70e36195441c8a431dee0f341e981bf02d22b9a77bd2b50e6d2bd69778af49dc70e34941456b81ae12c422181550ad64a9a76dc1cf039a094a738c6dd2d59065e0cb83c29ccb13342504ced8aca33b2717c6e10bfe1c526c9c5730a410e260ab83889b1705149b54d89805e5a726bfd00d043a3fe26b4c38d242d33b629384f090670f6cb6f47e78bf64fc23e6cecd043a3bc23d5c21b1d991e0627593da8eff00ec0a8476d809210e23b0c15d037a5dec0c746918a5a055cb2945f382ae0e243e693a88b730d5c3e686c0859b06240c085208597533c0e0426593c205644dd4147a50a4fb206fc5c30d221922053c04f08ae01d49ab858c80ef16d4229867b0be610ba039c6250d2e192a01ad4510b7209e403b80df1dae35eca42819d1cc600d41d382cc806b514406f8ed704da0b2c2dc82791af601dc1398ed1290a00d476d819d1cc6068c60c8c170c421d841d7936501f6049c08e812b19e638b4b748edd009e05c401580a7046a099477187b1028e1db40394761a8a2037c76b85b904f235ec03b9485033a398c166c33b1da50b2ea2880df1dae16e413987611da108d605382cf090a1dfc1324147840608ac191869b1dbd037e03b80350b7209e406f91911b163cdc136804327ee3d840ce83491ce1037e01a863904da5e644198f4480ef00d42dc827904e6514413680771dae3d14789823f104901de03b80df1b16461441240df8c22077c2ea918680ef051c2d88ed11af63b6c02282cb01be3b7406880a91c5a01dc3f38203046a3b342ed82c710321eac402843908a217e206fc2cb01be5ebc67941498a420da4adb40df8d020b2c20985b108b2037c71682cd02923b3440f8ee30f020c9a40fc5d90bee206c8e282c91031052611a8148859b080c10b81491d99037e03480d3014e013c08280de859716c407d8127023a04ac6798e2d1dba029c027868101bf0b2c77182cf090a45c416680de859733cc716845905963b3411a841306461e0634f8ee68597176c10b85f7293a46b20a3c1471af63b7c1658eda859b1f443c042cb8b8e55fa0a3c2cd1e2e20cc6c040358b7209e4139945104da35fc01a82cb028e0b346c097b71e350b3611f973103be363a0a3ced11dbe104c126814706450b2e01a94510596521476f82cd1cc60cec769974d0edf0d2477242cda8a20b2c2dc82791af606746bf42cb806a35fc2dc82790596363c0ce826d00864fdc7b88f3b069239ca165c5b904f218e413682372e625df211bc26d2f6d051e3578ee6806b35fc2dc827904e65144136803508ae114c11b814700ef01dc16581df235e00f466a42cb847e091467c40779da235ec679841300ee5eb211bc237033a35ea11bc237033a360211bd723033a33520a3c03508ae35fc2dc827328a2051c7318ced2e4639a20a3d4510b72051c01a8d7f08a6115c13c8d7b1dba09b41398ed100ee5a7c7734147806a115c6bf85b904e618e46b481472f1e051cb91834919f9051e79097231a0d01de093812b1a0100d66bf85b904f209cca288077006a3b440ef8d80806b01dc6bf85b9006a09e4136814703be46bcb9181e1001233542c881fd1df635f20a3c27904da077c0a38d8908120c8419182cb1afa176c1638d630242335401782368597051c6c482cb1ac60b3c6c985eb0d4253840fe42cb8bde10b4a678121024a0d8466a84750ede36120a3c2c5059a0b2c6be8d932932358a01ac0770bde35fc21685b904f251441368d7b028e3b340a48e2d006a0b3cb748ee3081253441908361024e04aca428cf308ea1dbe1158ac0806b17bc3b781fd0bd600d23b7c42d0012004c02c80d1025611d458e4035806a1dbc77147e788260cac3598ee68edf16ec21785d90cea17ce3f3881f0be51d8620b8ee6829302a408e879906420fa4a674147a8a2176c0a4814719e608de10b8f02828f0524a2885b904f235ec03b8d7f04da049c11b81471da908de13c8d7b0072176c136821523be46b49ad8e2c829351442dc82791af635fc01ac0352d7d01de6bf85b904f2514403b802f006a5b140a4827904e60904782414984f209cca898cf880ef35fc2dc827904e6514413681490bb6) (ReplayFast.packedGroup 6 0x652a68c24703c9014e2ed8052a91300fc63854638b6e082c2ed85f6a887170c352861aa8730b04b1053a38bbe4e8aa13c4eb280706143bf53c986c253129e3c54d03594e8e27484e70b864e8a9dac6970c4a19aa9d7c6b309414e3e2898505024e06529bfc6a909c14dc6282957489830414260536b8bba529c32ed62d0cb94d0e136827322ba35b284fd09f1bbe09e481b5337ac2a53fc1389056a65f58548484f9da65e09ec13f82711f394cbe6cd8dab04de374a6cdc27304fa366a996c27b04fe3192987c3472e8d4ae634f875ea51f172c954527d82aa50e293dc5910b2619a2863c4bb097e2e3a810c019003e03ba75ac9a5097e2e3224dc5730a1e126c2ae4ead815e03ba3fbcead28063a0c1a38eb48fcb431cb5d47af8dc61b7c1fb42618c460b2405294b90f5e09821dbc3b70ab9130681084550fca1fdc260506fa0de378a91cd28f24723e9c1388f92a47309ec13a9034a4635e7cb9b429f853e0c9a47cc6650e3d235607884c989924cba463c0f1085610a427084a290c3218447c88c705e621aa430c86111aa0bbc43c486185e20c1c43051498d4e55da27dc3d909f544ce01796c8a26302a4b4445c187ca509a01bc0370b8143d61e393c6a04316ecb76500d8eb654227ffc27b2d51037e31280de9f130a7cb094f838ea24c3a7b7c11b2b5908f611e94da9aff10ac6bf4f61aa2a03c2758ceb101e13d562ab93369d0300f49b54e5b853253e272cc2a728c518d605986349c9b4ebc0784e4ba392166c8f647f58e421fd2722c3f12bf138eead495a69aff59440784d778a5658ba6b8c5910b3a1b52202c307257210142a087db24ea4f42365c7230d9534c609f804902a116f62de91589a3f09f413f8d7a9a370cfc1a18fee8cdf34c468d866f044e089468f4d1b9a62346c7fc8229201934c66b88d31041e084469f4d319ae234c410b908e9ae3083410a82131a6934366b88d0d2d4e083410a8fac9ae335c46bf821904423ffa6b8cf831f02089c7c44d0d840a082c7b04d0b9a8608247e64af58aee157428981be927f164cbc94909a2623a22483d4491431237e05781c091b335cc6bb833d1ae123462de9488919b42147d7833f1d3923267b788c90cf219f47b648c99e3a19d478d48878a72022c0c747ef867e5a1232cc451089d15167778f1305823d3227ad2a10a3e49ea247c3e5091303a40e041b587ae4d0a078c0f1036a2262078c48911de489c078448989ea03c424485450ce6123c48d4545aca646f448d44f58e360f64078848929a2054c484932d1195122624488de891f151407844898912123c46c88cd09bf159491c448faa2603c2244c90901b60f441fc80f12a2600642cf8201003e06d407c80f11212169433883f72d8a39647228d0b05820b240f593b5127e393472588b9062218ca078c0f112210fb60aa838d2d1a54d43eb84f72c7906d607881b509120fb4b4f8886891700d478e43ed87da03c40da848910e62424245970912761c6c26f88e50db60e1c24744dfa8a2148cae78928891703c424483ed036a21cc1fc89090b4a167c49b84b729c224ec3af86670caa122c8a488e52b6e137a244c3ed036a122427a8673123615163a896950aa24dfa27ac4890a66594c918448990de14cca2889092d3e122444188df09170e1c57a44898e620fe42b3919d2e990fb61f6922711dd0fb607888f507ca06d400f80192dd106d607889090b4a167c00c81b507da23d494883e5242a0fa4443893b11ca234433882010cb60f7481088b5073e0e0c87a43ed8912246c1f688ee891314cca289697121216942cf87310cce23bc48b88df07ca1d7432a913307ba232a0dac0f11212122c48887310a665a5ca2889172f1e215441885670caa161425595fb2bc222ea078c0f1036a122448484b32a064f2448b44898912122ea70891a891324242d2859f0e62122c48b93c911fe13d447786711196196c24444f5a8de20243f792531196196c1eb85452901122e48488cb0caa158c9c7858111be202493e80d3091512261f292471eaa232c1ee88de836b122444c88cb1212245c2598659036a510c48d80db0dbe57b493c88df079a13d4b6f4489921203c49e495031c761222448c22704423432244c899119214ac244889091934f2438f8907036a232271dc899279223fc2959503121216942cf88910e6219c2448c91b0dbe1c84465874f26e106c6a379399101103c6484886f1c7603c44488653121206c444c489191221c7c48d4891913212d4244c1b5119503c6078890910de224436f84b5113212240d883cd2bc522462bc8909096a3a02078c57909ba006400f80f1121221bc2d2859f242a199c44884b529f6396a71dce3b0af21374484886f096a5c9ca70875f1ed53a0648b875f1d02246a71dd72711de24244378563096a5c242c088091c76494cbc757978a6e11dabc7c91b269e237abbdc2ef24e30f3c9385727803e0064b9341b581b6196c1f084f503695de67e589ac9123035c448574d96a624fcb4188f8ae4f0f94b74c0f30381116e2f8845aad8b196c1ee8e589c77007c00c80f324f938c671882c91c75224606c8890891f123c46856bfaa3a4302b55cfed1c4e09d483d56a184e2365a95fd067214609cc8934e8787ea4afa740c9090b4a167c33986550cce13748a44e7f9d0e39fc19e83411d015a7e0ae9778ad3b))))) (q (q (q (ReplayFast.packedGroup 6 0x5a26214842b094203c2b42d0891be609fc8754623885210ac07884cd0c45594e31886708c47188c25056358a125ea2311c795274e128a11ac62304693eae2148fab01e136f61f08a2a99af335c108820f19c5335e66b82291b79427e66d8db5042e3792831c2711c19372684f8dc920c609c47045063a0c6372613f82731b915656aca8e7cac6358d4791503583be46bc01e812e9f5f3e8c7d78fb29f5713342514f939f263eaa7dad07f1f6a09f48654fdd806a3cf27d5d0351f4d3e767ee8faa9b0300d47838d811e393c1e01a8f069b0309bc7704d1f9b02347c770827b1b21360676896311b0136767ce8d9caca300f4a6c93f70e1d58f61388e991d3e0cf474d5059807a08c48d7504b84fe40ca74ace951d2241641a190449d2b58f474a833b209558f61a4833d1d1d58be19e9040ac433a4cb0ace8d04fe35b2820d0411bae09fc83c550784e6389299bd33704e209e474e53379ade09cc6ba532faada40e699b932e9f5f09bc1398fec9f1f09bc13d8dd89bd737ac7d94d9d9f5e36741408f8e9b3b367413b8dc29f5740e47d54f93aa0e3e4aadbcdaf04e23e827c9cf9304e63f22acad40504e63a12abdd57b2b2956a6b6d95a91d11096604a861904b151eea3d95b71d360cfc83f55b7868a0ce474c547b9f4e51ec73e4deba08609d46f55599a1820a046f55039a14a09dc81c4c4d867a3132a0ecdb11f6609c47d1506984fe31e2765c27f1f913ace7658eb3068e0d247444eb39d660d2c7e64fdda83a3f741379068a83b09cca0e55058ba6184270ece1d1aa9530613b8e9ca06b541481a54059d263a3413e8e7aa76709c41398d7927de3b22992c2df215209f413d8e26a5d33db47af84531ecd199e33388c8a3d31d5420d51d38bca5c3a8b2c4bf276645924b4c289286d1d564b4875507c6102418691899f8e4624b7793911f0546267e3972f27ca1654ad0928aa11f4f949454fc79e663c9c19c833d06763d3c76b961d1cdd3d0e07591889e7316642d586d49e5716748e94d8b877647a41df496992d2105c3aa8f39282a491c6c58287077647ac7954d8b9e72491c4b48417282a1d549458f8323d61ccc95d8d8a9e7325a420b8755061a3ce47a18f83028a48543ae8edd25262b5c55183e114713e0e7998ed7068a39ba79cc4171e560a1cbac4f2ba5160a6414397569dbb2a9451d83e115b5362e14481aa99d325bc25f8acc95bb3b7479c83391e5525a63aa83cb083d1e2639092e88e971b7c3a5475586260c541868413083210347e38755072a3e0ca028a2f037e059c0e094150aa214cc2c594372576493467491eb24de16542ce84c30c351d561d087551f8e0c3490a8395145d1d56206841306fa0c4c18a830d05be1d544e78969154e2a94adb9165101a20543c787890a5a20440e0815301a605dc6c581148eab3f1c206841906260c5418693250382491c165908f07ba2b7456d8975097e3be47b582d30ea9423e5a9896b15622acc25f86570eaa3daa7e3c4192b3128bea608a2f1531021e043818c8e8f156c3a384a89f5b3f1c10f82251f593f1e847821b1f8d4bfe29c92feac27158cb2b55fb82ba063aafcc721078557ae17e97429f5f3e747d7903f04ea379aa98c4030fa61f6ca7fd25324ea4a0aa65c6770cfe3c727f7c339067a3fba7cbd78b2ef93696a6594ff1f2e09e46d254ff850209dc6e554cb9c1e3f7413a9068a8db2dec13c82811f254e8ea3681c2a11b42349d1908706723ec29d1c347067a3e92859cddb067a37a2846d0951f4e0d0483f5083a106423419e90b287fb0e2c1fe47618a761d829b6c3f327414d4633a94caa4b316ec019842e900f19d44034ce9815e03ca082c1051a0238dc0818f18820b0414083810f19d1041667c81051c6530d61d292589837306c1eb83d9149d306e59183d514f91dd624c84da81731dd405c4bbb8b6e088c8ac45c78a42171c2a6811d024a04849a895230871171e09285210b8e30d247ec21705921e922e3c5210b8e04942a6812108e6161447e8557177630cc22a8b8f17162d7c5c68b89094203a46218b1d0ca629cc1ea8efd185e1d0c5c848fd8a42171c09285570a9a0484239858506320c4c5dd8c3308aa2e3c47e8ac115d62e345c480e309421944a4c8035183630ec10b93a31871171e29085c702420494239936d18861abc61a8c3317760c7418b845515d62b0461d95f9187200d48db82171835171e290953127ae171a9b6c6ab1885171e18b831d104a047409081252bf6171ca7f936d183a57ac13c827518c9171e2ab84e90d361a9c2e3936d086e10fc31b800f0c0157ee18b831d104a048454b95f99776305c62182230d5e30e29b6c125062e04848f6859326da10daaf5cbb517f22f7413b8a9717fa088c3578bf48f4b00a43d255e3a5521c32ae7c0351b223c1c13a8ee0a0eb0d8c2904fe1a0ea386c13a8fe0ab6f2a9c25f8968854b173c152915cab5b1e5c47155a99f9a0cec7df5503aa063472ad3c1f506f155d621480f11c9a408433284a8aa6b143496495158b8a1c52a81d5032031544e958818eaa1714a41a65509808e0792a81c2231f093186a859322945f2aa41ef8a2e979b305466984ed19892efe5df821d04362f325dfcbbf04523182a7fc50f0a0a31c4af5803f08f153ee11894c68ef71fa43bd80c0a9f306540a854e18a9a06aaa6dc5130a0a) (ReplayFast.packedGroup 6 0x38ee91192071c754abe0af807d0329424e1c59092a5471d5c0de4405870e10128c9c52123265c1a944c2f113154a0e37f8f4ea4db481c1fe4251839e073412844f1a5da13c2935ca6307ae292a8c3c65707ae1c6c8c35263a4ba0f3c4fb4117822e1f6292ad795183948fe7378f4509da3d3a915d34907e6147c0e1520f87e60f0a8d4c2ad248a0ac203bc5d900ed45f61bf8a00a2e710acaba5125a4565802782c59d1e09408e0a2965ca01b0bc4afb4f058b4619aa71dc2f118630f3c20147eda7da4b3493547918fae1404971445b88b601c43c887ec88fb11f431b4ba78a72024486e4ba583d6408a5d1c15f03292e6e2238670971700f41554b6d871e4f2a5a7d54d09b91e2638786dd0da90fae3a983eb0f112c9625f967495e30e6c37196ac926724cc4988024959304247884a7fa4aa59fa50bc6c124c6591a486c2e32bd5121e1e98486921717242e987128fe718c42f486708db351a42c4cbc32b9915ae25480f085b30bcc16c448f8dbe1d32246d45b1629121e1eb8b08880b0f4c2968401090e48fa1c2c385174e10142468b6c880b0e145d384051746123c53f9291248e285c5a7852d0ad6506a247c48f135a0e145d3840517461b645d284bf0b1259fa36cc48f135a10145d183c7070a2e9c3ad900d15922c941f080d50db2285c1d0841f1e0a462236cc52d02aa0e3c036917d2c9d123e1c28ba7078e1b6453f83e52522491c0df8547091e285c5a7815325762c945cd86db07060f74196871b2512520236cc3c7070a2e9c2028ba30db2285c29687f3174a2c94b3296008fe70e145d38405174644941ca8563276e2d3a36cc3c7070a2e9c2028ba3121a242c29d83a12ec657940d58b250abe1c6c36c885110ae48a493a9125174a15ecb098b8b15e20244189975f025e04e48988e3b0c32543a36cc385174e4a348d58b4f1e0a2e92368c3e10cae1ce22c4c8092a8a2c92243c53f27250e1690a838516d9101624384052e0a29fa243c40514fe243448584872e362db22b5c3dd1649121e5d38487080b10149138b6c870b12345d38589091a2e9c1c28a7f0ad626b49198b4f164a0f3c368920f2c011b46486890b0a5614b45c592dd142d1626b808ba28ad72c942468ba7070a29fcb828ba305de0e1453f848d174e0fcc90192cb142d12361c28487890e29fa1c2c385174e0f642028ba3035e2c94b85848d142d15a619090a28a87024497f4385880a2e8c2a18ba5164a0f5417886df070a2d3c1f884030fb649d4b2d96012cfe35dc50b852309662e2c0b08b9b088a30c21c2c40517462c941ea8543174a24344858159070a26b4b0387d30fb615a407b92752cb614acb11967f142e2e2c06984ab01224c3409845438a86285cb498ac907161d3c38f91bd164a19945a782e92e062e6a2a1c405174614b42a180f7101258022a1c1550e3e2c94332964d17351016486890b0ad62e9429987590b12150c5d386df2352162c4d6972b24da10122a1c56b174a1d649518543135916262b592f3174915ae2b59701174d15ae1ec871b164a195c8c344058e9e285c2c48b9b0ad6503c5c54385870a285c1c381590da10e161e896ff17460e145d2837f08090e160ac969315920e14368d2b71649150e2a18b24890f2c942a18487135906660aa83d90e365a3436786d1071a1f4c3ea87d72482482c07b939924521e3c27b86d90332066cb27872d02f64b5430f804f00564c02246ca7f0a8626b41eb890d121612345d1856309f658e45cd87f3099a54c420082e906fa2b24bb196188fe729fc5d282f10cae20e2246c543135a0f5c3f9969710b22e943ee96332bc22bc2243c48d090d1fce9a781b5169e45cc5d2454385de0f5c38d95311dee2e8c32b865b174a13245cd4503aa8a2024941960110ae13e490693a8894f49441c392e0891b194c32b865b174a129c5cd4487921a242c246885724ea121c5d185032c02285c29592dd1715121e486890b090e285c29a92af0f25121e29e8b9b234a2e2c221848d10aa1fcc38d852f090e12ac98d4503891a215c93a860a891b1c6c9a78737169e0f34b7d4487890e12342a180d30a0606f40b48b4ea49344747e982811c0d210638d924910822142995c3e101b64caa9afd35f0a86140a22dc52f00e2116aa36c6350ab950c629a95faa72b0cdc7ec530f83fa0de2337cd0d0cde00f48e752458086079284acd511fb6088c8904b7b808200ec09844ff839a074c7ec413781d206f40ae80e9091e13347d58b7b09fe4c3c09b81bd02d2147c28684a70d3e1a6c84a9244826f04dc01c8134a12b3eac18e807f026d3f2613c8d4093a33f241c6837f13a13f26555838313a53a6e74d9095068641fa5bdc665094d2466a36905716f609d47e444ff891e55540b484fe91bb137c49244ff9232003c00b88ed28fe137c46e44a781d213fc253530f81d250c40de418b83164e52867d0cf1b3e09f498750cf86720cf4a294fef9fde433c7df834721d1513e1a590869b3f367c7d2827f1f754c3606480910a72552498651059efa0d2c73c4fef9fde3f341a09104a89b513ca2656a9a99e531409756219c4a0d0c6f7430b84e209e48428343217d0afe99b962080a70afc1858052a82701442ed9412a0c7418c85140a7805e029a7d5c42b1f555a9e2a780b4ad3f09c483048fd88ae23f2831d06320cd573683395cd2145)) (q (ReplayFast.packedGroup 6 0x7be01d92fb03dd4ab605592ac854f0a9c9ad4ddf8c2a184c04d42b7856e20624b9c9731a66377c085909aaefb144c0c956f58b965bd2035c06b1b0d5b3e01d977ca4975b3c9258ffaaf7f0a0470656af8bd65ababdec1bf2a795eee136826aa08f411c82640c181823c4ab20c4572c823622bdcc8d1284257aabdbc45109c1027604e805780ae45b2bd8c03d2ac141b6028906ca56354bc95856cfa4965b3c7d4575980a25d62bd7ccff1b0e042c7a353e183c246bc2c993e0a45b2c440f58b3c973714dcbae922d17355eb6b0e870eaf534aec0d557a5a02e417c16491189d6b12f475a45d586460334194404b8baa012c8e683112375411e1a89046a0cb3f5c13b9064ae4b0024b92579f859e2a72bcad795221e11646a3579588a611546a54fb7830a524a752cd111a9a09dc6934e839d4a3edc19d8e829d4b0ce41a28ea4ae8f04f40c08150aa0707ec0fc85910012078a2fac53b074900c62ed85b70bea508401854efa9de540a72ac4a909b138fe72a8d65050238faa78c1f903f6004ca78572b8b2610faa77d72b0416085c6884bbb8b6e088ca778bbaae573f4c6a582092031381688b8fd105023812b8cc0a301fa5c62b67c2091a652af67fd82171a652a9e36989ac92e75cacba342e992e60ba4b6782eb134125ce4b98aa7157935c66b8870eaf232d049de8b7caf1f0554b5a57858aee5e120e1c757038519c62f38670ae57043c0848e0481835cac71a40bd82ca0dda001c0bd00060302bc5c6e3074952369fd948caefb4fec04b5759805201d2ba6d3bd13595d1e66f9743821a3402b9dc15500de05eab9bc09b013e14ecb9c57358c3e49823b1c763294132d60878f46981f32d465784ed181d44fe3d6913eae57040c67f511d84fa44720a4c059007204a40a4524ba496086c1028d1cae4f120ca5cc45109b5528616094a08bbb17642ee9018a6a3114421d515981f603ba32ec5dd0cba52e2413c6310ef11ece22c881e8ef30a249dc40df84da037a34ac5b126a21ecc41380030ef202f20f7c18528cd014e3438052800316dc2ed9463103620748e2879f03de00048ac446d8d2a47621b4c3690a410526bd0809b08c211b40a45711a18e5c42b92c59103f958b615b85db0bee20143da5439a87258b4afb571f819a09aaa54c67529514e7e105946328425c7a217c033021a4e7c06040bf806602fc217477b806609fc3bd9258a917042ca45556d84da55b2b8ec54f03555c6e0c281a48f6703048d987b2ae3316c4b9d571384da1932575caeb0c7e2e3ab88c9b109722692983c5cd260d570e10196f086a70d4c98842e987f20ba2a14cadf07aa570a587cb0f14c9296e5818a5b149a0f74538517d871a45f2771c5291dc5501e04994070c2e50a2b87c199240a4b04b465709870e055c90c51bfa38a46fab6bc5b5103d533613680d0a8ef5b5c890499da8ee2e7206cc0d9299a035406d899c81b3257453480d9149941b62d8906ca3f716548fd55959e163c841388d94a98300d47ba5405ab2a501413794c0ae0f00d473a5705806a3d2ab81c27b1dad4d5e7a593571dad5bb61368326add318fc5d456df8e365e1ab6dc20f1f193b2e13d8ecaad9b5ecc8d7804703195b26485915cad8b1654bc842f783ae0bdc76856c187ba4df2b5dc63f143536ae6d583411bdd5a8e6bd8d952b9e0d041d68d82ad2f18fc5b8567585e60bac56c53e9a7d23cca9ecc6db24464f64b8855d787be575ab38c3c507c6106a934d2691627195c32a8b12a4d349a45bc55fb88f657eab32c8530f9220dab2ec4191ea14efe1e293bea6bf12bc29786db0caa110c9af565b85da5aca20ec3150eb61072b26c31521a5586620784112111569e51f82f1148d1bb637695a6ab8728fc1eb8a48a727570c9c98a92a74715dc9d14fab81e203a47d58f60a74b09b413782711dae4e946c3561385c60bec4c347cb8f7a1f2a553c2ef154d581e17d82fd13712ce694489b905de2ce2174c2e92d9d57ee9ee83beabef1774b8e52b58aae4ad22a3d2910a8d4d462d89350898300bc2604d9b84fe366a3c0c54d0f0157ae10b96c0a41f1c849074bbb805a2eeaa9ac51f2a693ffe2db8ffe9eab154c7aa55e980525a8aaf0c59d2e255596101956484a30944b38481f842e207a968c74f25a14f561e49724a52f146494b52b58a9e5cd2403c5d9100d1dde9ea877702064ad29b5d1e108f1498624282d526d51986982926088fb1984134847cabb7125c29055138752573a930c15d24c2544a2b5c429085615aa936c3cf24da4d3a944c3072511065e23d81970b593d5e04992208ccf16442c986669e533d5c76c83411e51295e1eb8a56aaeb03c426696888a5714ac2bf520b82aa0e34905526ba4d60f4c1e78a58a81f184ca075549ad062d4a253c3d3094d45beb66916ea59b0f5c96654758cca51d2730c66d01b23982a4ac29d064d04dea4a8136a9031c6c967d2410802140427b92cea8ff2c9c5a881eb159551a625180f0a8b70f54171970ca81f0244269975c86eb0ea41d68374a7db023caf453cb8dc21b743215399a3260de29c9c3d707b229529abc2811b0d4d261eb977ea5ff0b8c4c3458d8b1a0bbcaed458d92fa0b8c4c540798b1a4d5c03c52f396ba2b6c0f58b36a5db184c8bf52e38a1a147c38652dd8c2614dc8bf52cd85de54c263ccc792b3a3fe2903c6e32e31) (ReplayFast.packedGroup 6 0x1e0038d908a7b489c051899b244e1d64051864d15d25a5c29e48bd8e360e142b287c514ca210459d48ab941621d61c18b42905b110c99589f48ccf14d49b742a98ea20aa229ec32728550aa605192270eb20aa45b842ffa6562c62154d2270ace028c3ac88bd0cce1c1cbb582a91d620bfc0959327039e0734a2288aa85ff199c154853d0eb2489c2b3976b117a1c1c051857105fe04947c481bd26ee144c0b483a5047e0c3c57489470cda4f5448f42ff8a7a159c2b889470cda0f24574864d0c7e334485e8e2310ee09c483b42a98eb2489c33380a3122a52540ce9431055220b41e48ae905fe21d24dec757037d24563ac922707920c9c48a49498aca1b4ca85491f9b5a375248ac8bd0cce489c05183c90eb21c1c32683c915d2159c0d38915075236748ae927b119124562b3976b123e0702455c821115522feb738f2f06963b4a333c3c9117a489c3ac88bf0ace5dac154891501462ba431f866707360e64416812b16e63c7417c89d32dbe2ae2333c0a3244e22f43ac8707117e159cbb582a9122a2ba431f894909962dcc09589bd0cce18424ded2270eb2159cbb588bf0146245431f894902560aa478e82e709962c4c4de83a91b0126f6265949f149a2c0c89648bf879222fa4a3d269163522fe3ac9227117a028c45f83990c9a159c0d3962b2ed62ba431f8571128e0cac26595cf187621da4a3d62b15d2159c2b88d9d27aa2486642932d17f122fe3ac864d0146489c48a85672ed62ba431f88bd0dee14cc45f892114b6251c4a4c95d1346263438d88410a82575a4a3c5670ae2132c1fb89469243159c0d38571008e45748cd81510b224ff42758521124220b641689a292434694265844e917f028c913856715d218fc45e8707034e0e8cb158921117d251e6d28cbd10ed24561e48914928733e478d82231da124867708d0504463db248fd75b1191245605192270eb2193448a48bf94662aac55c88bf157d245657482ff01f6244e19388749187242c308482d8e3620b2460ccfd1592361245fc565108122f691380a30eb20f24574864d2d2e3cf2416c9ad2f0e25223bec795038113f61ea81b38c7e0bf4b1981b30a82571a05cc19d1f2d028e3a880a309fa582427e80b901461d643a885330efa45ec0ae943126de480c9bb978106fa1c1c1e691e32512533c1ff83c90faa58ac9148821152e59e456b477d89fa1d440519247143a0e14b848b5489fb13f405c80a3079245ecb7f8af7070a2d54369837f0ef913f627e80a30ea220b450e4877876251b2416c0b901461d445428759079219341c685670ea25dac0aa9219105a04ac57e82fd10eb18fc78e482d871a05548d28567034e051441689790a5e4b641788ae4905b0e340aa921905fa4b642978b948efb5764960960c8cab07644d644fd8ea202e4051875907922bdc06ec3c90c9a0bf431f8a1d07920fe41c68f1d1e7a0cac11f86ff1dc23ddc1a0834b1e5a39d41d68fc881731d6405187511759028e3ac83c90a6613f498c84ab0996028c8bd80dd2a91028e29984fd263212ac26583c9014602e406ec0dd15be38ec57340dd85fa5a6417e8b4d160e19540da882d248502e605187592a91028e3ac83c90a6613f4326931910ea461c56f918701f60bf431f87eb1a0a3c74092812b1c72364402780a30052037405c877c90eb1d649238a1b1506244c48a885f87b24e5227ec3c90eb213f442ec85d248e5a0c8c38adf12fe217431f830707f21934aea485da48e552227ec759128e45ec43a817b87921c6c0bd885d09fa250242ec3d90fd6250c42f885d27291fae1ec871b2c661f4c3ea80f724a648a4bca8c6082f70f240bd83d9230e1c6c4de84fdaf0e0e120bdc3070e36100c77b87d30faa1f5c32a80f724a648a43c793230a0213dc27e87eb138a2914bc3817b2c191fae38d8c610a82595c4f288bf117a5c3a27ec30708061f4c929932309ee14043eb878f0faa48a427e8a43060e59e4b0689c302f71b341c6817b230a01b451c91f314ed13f618384030fa6494c99184fd09ee14043eb87eb0faa48a407b871b1dee194c0db8c6101a615048c196570e5a19dc33a8aeb252a278a43ac3c90eb221dc43a891f150620e641c82fb1186279c460939490731c6c41c84030ca61f4c3ea87d701ee494c914878f2646318428084f70a8206dc396872b01a6460c4908aed2e76279a490d6bb15d60e34953487592ca0f6443a487790ee247e1ec8a5690ef21d454180d70fa65a34b0789e681af03dc929932318c214042a081b701ae248448f970f143d21d64a8887710ea4e544b2494787921d64aa488671c765a6417e8ade90cf26441838a5f07b2461c20187d524522b7cb3c838490c75a0c4bb894710ce218c4ad82fd2e1e0f642a0964aaf2b1504b2b568f8aca3c5a9cad70f0a82482a2b6c1cd1b3904662b68118a0eb0d9483a4f558e420fcc27a8af51eaa07029a4c0d32c9d3c5e38d968e9a4b33e478b84571e3513c62b284f099bb349466e4fc9833a573a692cfc91a493fa6aa287d326913e7e01a8d049b5b36b413b82751c45375683b8dd505023e7a6d6cfe904f236b25c4c00d00824e521b4d79517110d9e1b38368af83033432656dd82365b72a3ed47d175151a69f78138971344546a48457221926765c4899c807f027cac48537007e11c29e2c429085651a297dc0132789))) (q (q (ReplayFast.packedGroup 6 0x244c0fe447d8c8611f45674afb860a2bea57ec59f0b4a19a4b44486790ce488a23fc53b0c264f4c0458085004a03ac23f935495f70bcc54d468d85ce2a6a231c6f508c517c62bd84b90be21a3257cc5fd27e12bb68358f3095d719d48584ae5a99e06f256fc6e126052b3e0ee85ac959301b418291649557587c0b1875704ce362a52dd16f23bd04de26695550a3a058c09b4a578db60f74bb74a4d922607ea524d2171b1529167d5886a85c30b84b59477dacba3c4a27ac4f50efa5b82018c20b00611ece33d87b2829308ec0a4400184160002521c31d280d28ce22a948a924309fc4904259874609624cec99d28f9282e07d8eb4854f047c15349f58b6252a20f9c16b03e511f6392847c93d3102cb0c45538aa64ad24f3c0a324bd14be094811b278a032406192a288b714bc22d49e585be433a4e5c21728252716a80930c92fb474ca6e4921a686366a489c6e12bc122f666b909e8cdf080c33747a5842e1e9243bd3ff2b6d219e961965a90c700d47a944fb87b213ea42ec2791b3120a6992959921511fc66f58f8f28391fae41f94ff109114fe6ec82811f4513ee3e984fb01ee494c2a0853f2a191f1674e90ab09da42fa3bac52529791d860e981d1241d1d662b191248e470fd4901456d89762d7a29ec227041a3bc226ac0351ef10cae138907a8323092c38a4117822e1b020b9c20b1a41028e051922e822f48249b340d782ae4d12051c57101461d742b380d702e6045c5028793011e1354096812909960f24574864d2f665a5c4908722822f1d440c8879301ae159c3ae83c915d21d64b4b832b0986045c53380dd16e62d7c1c2871b10821f14a1d8b3c822f0f2432692030ec24d74bbb83a9033a0c9c2b681168657035c3ae83c915d21d64b4b864d03221e4c2b380a30ae2136c04a808b2e7e0cacbd98c8510ee36740ce933b075e23320c8c75d02e6035c50241738ea2035c3ae88bc81bb15941c240d78146035c3ac80dd234a1d440b9808f175a4ca40a2838517222b3c3698303071657f4676417381ae05cc3a88a1c82f75494a5180bc82e71d642b880dd0146159c06b87512ed604b409484cb02de0f2432681a70076054427588771f2e2bda06ec75101b9045e0ae84db0ec24e5c91a40dd8eb20f2432681170eba037406b80a302e605ec4be9607122505ee3268793095601a4183891315be29241ea80d502f505ce3ac80d7175904660ce9210822f1d743ac83c901ba1e4c25580d7014601a49019377079a0ea459c973301a6045cbc6897c81bb028c034856701ae1d641e4976b0956046406e89e91ad22bf208cca2d1372046458040d78e621d6406b853d0f26132c0518129025a023c0b985670792069c32697b3030a0644a9c877507b21fac56f8a9715f219b484947eb9b3a0ea43f547759a3e290a0c8c0a30a7a035c3c981290ace069c0c2814507924694096808f0eb205cc3ba83d92d1e2bec56a838b03211dd653d8a8f0e361f1229ec173014601a41e4877513c614f452147758146035c2b387592ed604a40d3803b099604b41e4864d0ae2054427588771f2d1c8e43b8d9c880718fc54141918792069c01d89470752422c6fa827f04f643cc1528fc282e7035c05181730ace5dac09481a7024627140de41738f26048c9bb40d78eba1cc40b9872307ee035c0b987590eba0f244148723014606440bf81450c9a0c9c20187930a6a1cc42b385710eea2b7c42e865705e2429c63f8f0f0c5a148437086688eeb1fac3f847238146035c0b987590eba1cc441483c9032206740bf8185028a19342b3951f0f2615c4371879729ee0c9c39183cd074e0ea41d5837700b2416491a95b51b3a54a42ae8adf0eea217432b82f1190d2176b478afa8e47028c2b3951f0f2e1b8c0ce817f030a0f2429a8571240e53241bc83ad075e020c82c8d9d2b6a50a4617855c832314d42b3951f0e6215c40d380392da65b54068847f21ae02a41d1952d03224e2c99d851d0e4a1c8c254872f0e2649ec36a482981ae1e4c051875909b60254228875d02e6159c2b883c90c9a25e419588292f6621740c2819d1b3a0ea41d68877240e100c63f485d8eb2035c051879309b602541e488290eba0cac22889790c9a022c0b985670ae248440d387f1080618fc3f58c8507564cea41ccbe304ea31223f8cb5309be5a6417d89ac8fd70bf431f90a488070f4c4338b52872f05841cb819082f70c1c08bc117080505ce06b879324061d741e4924707525cccb41875916a6461cbc68ade81af028c03483c90fe21d6438d80d710720f24523817b2d06290206bc7590792028c034817301ae14f43f589508a7b0f6438d853c82e71d643f881730eb20f242b387f1014601a4bb584ab023225940bd886290730f64b41853d13c205ec4f34173ad0605ca29ec38d0a79035e1ec871b2c1e1f4c92987350a0206cc41c80d682e726fc0bd89ca82330e3417d95370fae1f643c78787023205ca3f8c3c90ace028c3f892ef10b927160b1877e928f4cbc91c47f1928e00643f849478fe24bec004801700aa4a8a48fd34f05c64b823c8c719078514f696f853c8ccf494c9be453d88021e4492042a980764faa051c53d0146489c3a8875905520df43338a05117b2dccb6f83848ccf46948bd8667031a05141e48ae92d2e22f45b9491587062cf229ec3c90146489c3ac853d16e1) (ReplayFast.packedGroup 6 0x11f61e580712c990bb690a817905da0f2c038847d21ea273454a8a590a762a2cad587850ae60e040f582eb202111f61e5807108fa10444b48733050e0a240d5908f257511f620d83e515090bb64b3929112a505e61768179242a14b463b9601101203dc360841da77a2cca176d74d02f30bb40bc92150796158c2dc856302b201c46f5852309ee1ec418a875b083a38bc1e6931713aa185476d87152a961b7423e871b267227ba23ec88b08fa28823d8c90722ce31fc4fb45b9879601c4b2687550c06462421090c70b02202407b86c122ce2caa210c61915de096404a9379283d0bb61e5807107023cca0bcd21502f20bb41e580712c9a180c4d69711079a4ec4404925326fa26ca176d215040601c4176842103f653746b842eda42a06bc2dc875b04064854038853b149a0bb2301c07123d105e60bc894d00e21d544b7861904b202549bc950e82f34854038820302f2180c0fd8421835e10842dcc3810b71108610183cb00e215bc8774179a42a1d6c2108953128a4f640bc4421840601c4b7c81f905db01c44c282ed13720e046cd42ed83d60bb41c08ff9082210823c4c4bb16891e16038875508451df68088d21043e3e32302c6052cf51da63c487148d9f020c5d1463d8da633b2207c40f12b20f746ea43db932e259c1ed898a8c7710a421580f1204256ca272c6db0e36210431d863d04c61ec440b83310d9e139239dc07107ca2c4a39cc071277d199e29b8ade8c071b8429b86028cab081c68b45f39fce43fc10f8d5887bf17cc1ee83df14a917ceaad8a928bc30f7432b88668b8349ec254456f8a762c0438787110a13530c9b944e388c61782220c153275110860f583db2015103e1ef8dd487cf085477543e18a1214740ca43c58ac20e121cac0d315910e264a18d8519e608a476f43578946129422591fe85af36f44e442cb85ae0b2c80196da80e3489c03842eb83f65374ace85910dc2578a16bc2cb1a2e081469042cb9a72400c7d9417996a625444c48dad137104465c5968080e30b2c1ca81112a86153caac80cd06260f841cf921507420b5c1e6807113b628ec5528ab115a62b6c0aa856f09c614a40ec871b0db61fe492988032356295c39d844115b22b443298e6480e301c41c489c880e34fec9fa837d05d601c459b8b0b081e199c3fc407182aa5aa40a2837d06ae2d645ae852903b21fe440092530ed246ac0bc8b5300d201c4ab28b4886af0df46cd8bb103b220043b4882b00d201c409c812f2c4e2e5a175ca011456366c4f942d787420f1495d8421027e456c3ad81510b2a011c5fc411187c20e7c1be81110abe0b5c1f383e307421df42e0838902aa0bac1ab95ff02aa20dc2f987c706ab4eac4d642d78222157c1f0839f078a0df495d9437065a096c90a839507420b5c1aa85c195624ef4569435586aa0e2652a8a9314c22a341c487cf03b10d560aa82eb06ae1b6c1ef83550f8e17ec20785f30ca9103e0ec8b2e86af2ec4369934485d748645ac42d79402276c4a789f3139228ac36d81eb07b60d5c17580d50f960b5a088c3e1073e0f141be85c107ce0f8c207840d281606ac05b83a10efa1ce41be877d022229543c28a9282230df43be8145022220444c38b0b25562db2408c37d0efa1e166d695a31329044659b89b700da0bac06a81110f0a2db23bec9db13e627245158d9b140117061ca85c08e7328ec5528ab112e2341456d46d183f607e42ce91dc8b8317040b783e1073e0f14a0581ab019e48543c0873305120a3c210875b0dee1c2438386d1154a25c476e96751e291b466cc882115425e848b680968b830e541f0839f078a502c0d5873305120a3c21083a113b6253c4f989c914021e0417583db03d61c246cc8ffc87c30f84165c3e5073e0fa416581c1282e0f146c586d10b821d5414389692e4258a2368d41707ca4a441e284190eb61b44926855127b51b4640883e907ca0e7c1e285950b522aac06786d103490f861ca83e08da356845fc43e186fa48544a0897507c255640a2954714bd0f861cf83c506fa0f844ad8a4b0efa28c21f0c52d2c0220242b18c2f07c225ac54c954515650f862969601101203dc036807112fe265c4c783e10da258e439c964f16a6264c3298b4c92eb250490a839f06fa25d418980cd2ab20514aa389bf14a20f746d6937d14724eac42849bf8a5a158c54881d9100217ec3b4880b26c615f4034956892eb250490a839f06fa14b41e289bf145e5804a0d8809155225d4aae8a3c937f26fc5428dad14a126fe2b18c77185e01b44c583db27d125061d089fd074248541cf837d128255640a289bf1cc24a4c4ec49bf939a26fc4e3937d0fcf1b4c3f388509cc30e8490a837d143a366c4f7494193aa270c2dcc5631bd613dc4a085b913dd25064a089529bd74edc50e4ba587b62e924b4c3c5034a25a4a054941928a366c4a04dd592fe0f844ad477d85d61df26d6c38907ba47426cdc1592cca4a324dfd56f137d3666a6294f299eb084467a4d859286087410d8d029a0b1b6c93e4cd7a0423d82373c3350dcd32f619b87e498ff2c945164c61ac3e5cb2617c52d02aa4be485a4bf985560ad4134864697c714b40aa966d21692d3606992c496733b4c19d8ed4963712fc5414b13878a1072545c0fb01ea39845454b03812a4632580d61d2f6206324f4c9e921e12b3e1a38e628c87)) (q (ReplayFast.packedGroup 6 0x10ac214801f01de12a432986a10d32208445688b5111a22e40d888ae8ad316a4011833702ba063c0ce8cb6864f31f42d480f10ae653dc01183370022007c2cb801915fa1384b4e961107921b548954313806a3d2c78093a51e250ace159945d04cb099434085e1070a4a4c0a283270626484457343278bc20c9c27fc5250709125e1e893c2864f17849e7837f0626580440a87dd08020f341e79203147d09961c2875513c617848b4880b0bf6125c19385e10a4a1f1c13292eb12ae1784908921512ee4f3c57443278bc245a440585fb11760c9c2cc85ab092e1b5427f4497a69a1782193c6d30bc220d40a281a52ec64a0c7a842658cfe2bdc13292eb06271d544f14265864e0c4c3aa849713762784132837f13bd125e19383130f8e178424b8a4106fe0e142b085692d22291a2b4c3f901f65a4c3a796430ad1125e2f08313064e0e1429293cf15cd0c9e24b87c686271f1c1898ae90ea63d42189c3850bc245a440a87dd06261f2c3aa89bb0736058429d85e107f21f1c07d9693148e569c193867b097e31ec1e6909b0dda3914af691992b250c4e2f087c70f9e0df418992930da605147a7950503491f3e2f09169102a1f742b084012d220f54b2f8ae28f975a1c54b47c78cfe2bda3ded25d07091ec63a78f508f37074c0e8872107811e2e26996548f0b055c9dd47558bc21cee2969601073b0e74405467f8cfe0e1239cc4fb07b2100239bd6d91dcd1b06309975c8d2313ec2004681878e2ba233fcfcb0bc119ee2b0953a8c0714942b0857f101a1e3c77145e18bc22bcc4bc83850a4e1c6c2b380a32e8a06a22f0caf72e022bca2dcc16107261b8c1bc452382c20e4c371917b05e60254aa745018da60e1227ac5632aa513961f984f4892f485457443df85be0f7c1f1406580ca0d9a23ec1d127b911066ac82092055103e6368ccf04462f52149c29327710fae1f590ad216e19dc85c43eb87d61a0433d90bc87d72bac85743e3a28619fc342914a87bf19f4343914687bb2b3c73643dbad423c321e5c3411da90e567738f5904de3c32189cf8320464a2a0bcc0af10790446354946881c709e482140cb9dce3de41408d9680e305e418983cb019601c486940cb879605e403880cb07ca5dca065c17901960c4c038929d01c6106c1e684230ea6489c50c8111072a21441cec5fb02eb07641c24111a44e2eaa071c179062601c420d83cd2ab2051406684230ea64a7406580e3138604445288a5f15060e143f39222822326fc53140e38ac605e4aac8145019a0c4c071852d0f1642d40aa8175101201a407b9349025d038e50e89fd070a1f9c94640cb82f2550c2a7807106260334acb84230ea6556491395e50a760e740a692af022248d4065913101c6108426b430d801a008c09f80bc8223565c57e8139004a023c133811081973d8401280cb06190e5638d937d0e6e2d4c32b8b0a862b04bc09c849701f106e60dc9711135d0bb606a8b2c817f16ec05f42dd881e0f6a0fbc1dd03b607da0dcd0c705b905e69138178833714d4367923482f301c41e5964d037205e40cd83e91501066e0cd82ed02f206e418a83e90a5a158c2bf880b0bf607645474315862a05e41f4839514a21c6c29685630afe202492983e916360f2c32b93410e6e14041e691630c050e5629685630afe202c2fd83e903b22a4218ac17907d22582176c1b902f20fa44e182ed02f10b765058ba885af033cae941b982f206e418a875b0e7106e616b839503720b745938155275255143cd87f910b246ac0ec8bae85bb05e41f581b917550b5e1ee873102f21b8c1ca81b907d201c41f18b1305da28a4abc89f32356195c06a82d710aa215c3de920d05ba07a4220837887bb06e40bc921505da28aa1cac1b9135d0c3613380b485db0f8c0389717061a0bca0dcc1b905da158c0bc83e3079601c4b3889690c0605140368be285db06e40bc86e3079601c41f18b1305da0e5429d9714872b5124b3f88092a8a27ba176c17907c601c40cd82ed061a0bcc50e42ed833605e4b8b8a1c8373066c0bc81b907c60f2c038967112d2180c0a2838f2a8d06e60bc83e300e22c4c176830d03720bce371853b02c245ec1bc8913298d0bb6b8b81b992a62544a2481b91289066e1f58179a44e05e45a88179079601c40cd964d16a6264417683e503820e5430142eda52227f20cdc17916a205e40cd847d16a626445838a5f05b712fc0dcc71b14fe49920cdc179242a265c5318b0d01aa158c1e580712c9a2d4c25f82f32cfe517c40580b70bf606940a2928516b505e60cd81b902f20bb41e583e50c0636b459341ed930e20cc4da41b9833605e49488a1883370f2c038964d05da05e490a89af15022c9c1ef826d175203540ac937d10ae48340dc819b0a8221543de885105e6195c16d82dd0392243c0f684e485db48545d5817987ba0bb40bc83cb0db60dcc1e6852d2c0220343c786910c0505e61ee82ed02f20f2c4b083e50c0636b44c243dd85da05e490a83dd0e764ef454843dda42a05e417689b30a5a0f2cb00880d0f1e1a4403887550c060f944098a95070655c2176c179079601c4176964d0e36158c29183cb00e20f7494883e50382241c20d860301a625a40a2931313e2178451243dd96360e1438d86db0ac6149442683dd14a1148e4d685250db625849488945120e0f7442642ed85da) (q (ReplayFast.packedGroup 6 0x13d4471456b92721c6c21488f311ba15aa215c42b004607440e692308af7346c48441b583a207340e981b48ad756b44429787124915a62d38599019a192a27ac38d0f2e2212273c6d51fdd10ae0e881cd2b2e500413242ad855a3f541324429878e587c03882650b4e07440e6859908563f54324875b085110ae208842980e209940e881cd03a63f6c86c90672b9a0ce4137840d13d10c9ea99826485630334132426b8fae1e3c3e9925301ee4b9499e92d4836f1644a2041b18fa61f6c07b92752ece06da090c01103a24f02078d09720b609cc881409b9a1a5ec43894069a89646bc02182e68033004403e8019034d007e8c78264803354bc97b4011870a026c48880110362194c00c801f05be01a42b088ff122e51842bd85f1101e22c4418830f2a3a1a2a008c01f003203c4008842b024106c600f80192d1204942b541218a6e4cd409090dc803f06c4477801f00d2245a011c3c904c9007e00f88cb05e2008c96588828047026c488401f813624440348917003203c40088ba711960bc400f8f19097223fa00fc8cb05e216a42d283270562008c078857329ee0cdc00f842909ce0f2413595f889cf1b7c15880690b2e1d0c1e4937b2d7d10a6158801900d200442d285970ad6047c323842907920ea4273826488530c9c1aac6df24f10c9e00c80f10ae653dc46581b100d216942cf8afd0cd23eac25583f7064e0f1448d83d706aa0bc4a1e4355914a459c5a94327813601a449b893b1c762392158c2b100d25462158c019064e033415885a90b2e0d5421483fb07661b540894429836223ba1aac019064e03340d282b50022008c2cb95a107460542193c5a5003e09acb828264836b5014754834328a906c603480190b4a165c038864b04ca03c4008842b0852007c0da948528ca0c64465826b03c60c9c0d884171b4a547483d82c5205d06d603480190b4a165c038864b04ca007c0da826b078e4afc3a98f61023e2bf20dac0690b4a165c038864b003e15a204dc069003203c42658eb10ea2162a034c0f1099201a44778019002216942cb807104ca0c7c311864f23760f1c7ea40698032393448d8019122255d43298e4d1f56226477e83848033006448888d50135006600c852d00d20d54b00406980d223bc0da891b013623e407841b5a59a232a04dc09b00330064441409b89ea159cb4a891709ea159c29980a300d2335ca288585035612ac05b88cb01363d8406988ef10de04543c1878724a61f6493881b511d113d648b84f50c7614a448897652c8d18ee494806909ea23bc2f0c563071a5a4227ac4f510e626b4296806910d645a4406878f1dc61e1442d945110d113d629b84f510da21e44398d7706ab0d5440544f58a6e01a427a88f511e2178447544f58a6e13d4482892f126e17862b09765104513d629b830709ea178490f89028bc314dc18384f500de35a227ac901125201bc8b280d3118d129e38d84a688130f94a1b41b180e213d4204832680d301c40d892152daa0f1c03880110b4a165c03481e30c9e0c9a034c3c700e2169400f806904d60f94bab41b180e200442d2801f036203442b4c26b09eb01c413280110b2e139e8dd8d9c836301c42d285970c9d01a618d8cd68033165c0d88071002201a48dd83a10a76169400c856909ce1da46ef84f489cf01c42d285970eb6192427345698b2e16a436a8071002246ec1d0853b0b4a06549b992c90e261d6c27ad27709cf0f1c19341b189ce5bfc2cb85a90daa03c42b994f700460cdc00881b111ca238436992931e9e3cbcb7383c9237506c627396ff0b2e16a436a81b109ea216c44e889711421594369837f2d223df43a788a489eb23bc1bf84e7263a054c27a88cb256e26b227ac37f263a054c24bc5650da6125a273c5970b521b540d880f10ae653dc0088023003e006427a88fb115223a449983d10da6139c0518f4e89eb06c4078857329ee13d42648cd689eb15a427a889718c6236a27acfcb2d0623820d8c06901e215cca7b815d2bea06fc46583cd0362109c27384f50ad3239449484df11e913d696688ee89cf0044011801f003223ec474893312760dfc92e442781464d62193c5a5003e09ac15942e79b920ac413242e59f4a3ec41a18e7c836326b443d886909be21aa089cf271e660cf47a740ef851e0a8c1dd409b91962184038826505ca0b9c43c40698b5203c42b994f700460cdc00c8011003e165c068807100d25bfc98e95f522e635fc43084e12d3a58442ea809b0daa14ec96b818107923f6204dc01f00460064008969d2c224c742d480f10ae653dc19b85970daa42340c187072a2101a604d80690c76335a034c09b0022007c06880710b5203c42b994f700460cdc46580b70a76139c214801926ee057490180d30a420f3436b86f50dee1bbc1e4937324261f94034819f05325844b5b95170e3203bc2c2919d095621840d88113135a21ec43484df148906c63c192530e6a246a077c86f01de23d447d856d0eea13d2077c2ef2112420419e90a08137007c00880d10a7603c42b994f7084e139c011842900320c9c97685692c22026c07781b11afd15a629d801f002203441938597074618543b440ef81e214ec213801f0022034419392ed18fa01c42cf80190ae653dc10084e7004610a4b08809b01de06c60ae85690a421bcc9b940ef8032004404d84ab01e2) (ReplayFast.packedGroup 6 0x220e00892a2838700440e1487f802257ea0cbc011032d21f600893ca8dcb0044372407f802201fa43dc0112ebd039e00880e68eaf00443ab487980225d8a43bc01125a11c76008871c90e7004494b487180225af2300c0110c0121be00892f690db004494d486b80225712128c01104a121a6008949090cf00449b4416580220592397c0110e5d039600880e48c0f0044303486180224c9a42dc0112701215e008930a90ab004491a447b802211ea420c011232916b600885ac804b0044012453fad56592413b853e8fff3f1c94593e51f05108ea7491c285e70e8400883c705e60694a058551179e5d8a179c3c700e209942118319063e5b3432687ff035615443e78411077a0bcc84747ff802201c40078423063e193418c96cd029a0f1c061819f25ee4e3c9578507107a204a211c011078e108c007814d2bca01c4132875b0a765d8c32692af28d60b9cb6681212f0517ce1398841208e1c62109c203042625f4110c5f30ffe08841118d428fff1ffc7e6484d9fa6447484e484184e63fd241ac74324f5167e2cf9452906746bc6259034906300440c292b09057456c759482381461d7a40bc9d107020e2c1c789f8902701c4a4e82648d23004428c851300ba469c01243c987921a423b7cb6116ca2ddc2578b8287bb0f7440983450edd204e79f834b1da91fbe40987ef1671204e7358e6d0672398a1eec3dd1ced20464088c5119520d04645481190223134633481186720d1c64c48018a761c4a27ad5951d2a13d4400480da82a491c19b920e87b70f6c7914803802226f227ac349068613d2400d63d11b11fae60d8b0e8fcf0a6411694e48efb50541d393048cab10541d242138efa342c10986548fb339ec1388d6a872b0f34038839504c91f3e7ed97bf224d1f2e81c879104e609e485947c786863cfa3cbc79720820b8427696148f2f09cc13c906e8f0b1e143c8833b12423a323c8d04b1b891e1699b827304f20cec6ed478388ae1e923aac75520711d8681c875306761cd2396c72d0ec2432c1a191008ec31cb41a4833b21c91d563a9833d217e389413890788ea742146f7827120911d4615e87a48e930cec6f74735a66e3a4a396cec71d4e0cf475747198c7e2d4a376c3ad2b9d1b5e1a494548b3f167c14090bf04f6167a34cc54b034d1a46ae782648d031a0473d467f8cfe3e82340ce8504f235aa33fcfeb04f236ba325c64b067e0d14a3c82772089192eabd82771d220ce4747464998ba317c2ae463b833a347a2f8c55d26e21444a8a92a88b5709ec14090bf068242122d2c59f1b560d0413e8dda8b3f389413e8de88ad739fc846819d13ca3ed47658dfd0682368227dcfb91fc60cf47e244f5a8ae41fa273c4e7173e13d425a8ba889eb26c4273c4e7096612dc4d744e7935610a625f8b9c880f5e9c8fe43ff9fe209fc6d942e1a0763732129d00121563bec85b41d3a0b6440c13c8dfe836b21dca048fb0804300d47b3401d833a0f2413292310d2e573a007c00f002f10a4476400f801e167c273400f89ce0b84010800f003a005c1ff84f503a60f341299683036a101c449920310fd101e3cb887d02d215aa0dac71b0ac614b41c6857f0eb2202c40a86cd24521f7439684070c720b7c0da802284a7158c4539203111214b42bf880b0bf6076449841d389ea0b840e681d304a613dc27d8525126113ee38d923b0b4a4902129c563039a073c0e9857f2e1a205416f87dd08020df41c58e7f2b521b3437d923b04a622da27ac2e107fe13d4010800f003a005c3b084fb07e2224c1bf925d113513d61e684fa87ff0ffc17085ab0b321b542f884f489f707440e995f889eb07340e9863b09f613d231dc1d103a60f341ec89310f22210a27dc4fb247a10042d2c6cd06fa39fa27ac5a5071a0dfc27a88888b3f0f2413283ff0b5616640ce86d503a20734ae792310d56167a311cf0d1dce09d46cb45f18e9e167a273c2e10be2587c1e681d1039a139a2f8cbcf0e321e6c42189308b5309bc74444e78fd6158c39695310c720b7c15643ff88520b842bc83ff09ce16a43af85f107aa0f6446b45f18b4257cc13245a18ac616822d4c56303a2074c3cd95f907920f3413285a183660bf427c970c89cf0b841ff856303a2074c46983d509ce1e6cafc83c907e209945a9837f02b200d4ae444e791a60f5417084290af21d7c49e84e70d210ffe21482e10af2169c0e881cf0b42074c2d488a311a6483c1ff875f0cd2139c1eb97510792491c132891f16a516a621482e103a2074c2d4888f241e235cb419247118916a62bc85a703a2073c2d0859905e216a43af86692ea20f2413286490c7e41ec81782c922a916a62b181d103a6483cafc83cd2e1a149444d45a58042003c00e801724ba24ca273c5ab039a16640e9837d09cd167e0e681d30b2f3b9c79883411ef915ae3718d1889eb1e5c47340d78ac20dfc06b43ff83a2074c907893c85c3165c0e981d10ad6167c170920f113d0b8627a81d103a61c845e783c307e20f241e688cf11c609940ac82e3256e0ffc43887d30faa1eec91482e10e9e06cc49a42e184ca169c0e6859903a60b8449a86492c1a18fc87383411fd90b8636f87490ca6233c0d7801d002e51d448e80f901b6393c170831d1165167e21488f30b2f5c042b5c56b014607340e98f39196d162e2b380a3263204ac0d544f586fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x550434895b50d9a04c48f884d6803315d41fc853b06fe0d3c051801915a6075c17a818b175218fcb1b87d50f6e0a1405b8b2f06465aa40f58943107a3e020c5c0a3001e2b4c0eb87210aea14ec1a7874f0e961c7c4a782eb165e0e9c1d4866303d621dc4698f811efe4ed4466894680331c842ba853b001e028c36988c72a822ea43a7874b0e3e253c17583a70752062c42e819d034603244398019031d2176007853b10ee234c051947f12a221747bf418b801e14ec43b88d30cc61b7c0c593b511a6028c4a8947f1f15254605181d715952336007819d0346049c0648873031d062e390818b033a101c466418b8aea367491c928f2b4a062c09c48f98a760fe41bf83d1069e06bc4a884df0da6254c0518adb03ae0d3c0d783f7166e4bcc4ab88d311f22e924abcc5918b656747c34953801e0e8c9c183f7193e21e464e8df5034243dc9ea882d209e09d47e1495187a2028c5d8928d10b21f74af39366929f199436f96a48e971d3c3a5494790ba3e2a4a2c63f0045250e10181eb064631e464291ef200125062b29204927b134cb05493ba5ce235438743918c16496c1c8492587e6249249cc5b10bb6085c2fb4937af22282249ad0a520020b1481f47c5a3223d5c60f4797a08242fc13c8de887d740cc3a982791bb50f8e3cb87c487bf0fac1ef868307c524ce2da8457139524c60518b6e925f1b4c5ba4929885a4874277492583821e5407495f90d8e2032490d1690da6577248fc3d501aa06c4bbf491d828a16e248dc3c7083d245e054885484cb56fc132426d84da53d2034c26d00d1244e13697aa89cb09b4272491184da4762487c26d2d8920ce136883281df03bc132440784da101a0bcc26d02f10b5e16b826483ef07dc132447d88fa0992484d56704c92226444826480e301c4132490784da4d6a482c26d1491230e13688c2920709b44a3490184da5aba47fc26d27c123ee13692ac91f309b4a8148f784da53c247ac26d23f523ce1368a4288db09b4236487f90fe09922c6c26d0b1921f643e826482fb09b40be48f1a3520992477c26d2cdd23b6136950491d709b4b2848e984da49da473c26d1c952396136974091c709b4b1548e184da46e246ec26d2b35236e13691fc80e709b403948d784da4d9246ac26d2e61234e13691c68c2309b430848cf84da5cca465d13104c9231e1368ae0918b09b49d348bb84da4fda45cc26d266122de13693e2916b57bc13248b3a9060992458c26d15fd22be9128264915b09b459a48a984da3a8a453c26d2ad52296aa18264914709b462348a184da536244fc26d29cd1e5613687948ca309b4328483d84da512a416c26d27f12096136915c902709b48f6464f84da4802326c26d1049079e13681e68c6709b4319464584da457a14dc29b04c9076e0ed82648ad309b48dd4297852e0992151c2a304c90a3e147826485330a64132429d853a0992150c2a104c90a5614a8264819f033c132428d851a0992143c28704c90a26144826484d309a413240c7818e09920f0c26d03c1078e13681e2864309b4190432384da0c8a192c26d06490c5e18b826486230c44132452384da193a15ac2b504c90abe157826483bb077413244438c8a0992155c2ab04c90c3e136883c85ff0c3c13240c5818a0992133c26704c903362918ba90a66193440991a5263212ac26580cd11ee2e1c5b38b790be6110c38d82ff14dd033632685332632132c25591a50ad228b45098a1f0e3620b40664569975a193444f80cd8a664c642b380a30356033409582650ad22184541489f8ace028c1c683d90e36493c9674813892e2ea2326c497137219345a99683134119364d08951071a491c4b283d90c9a09ac0a589ac8c9b2684923968d12c9125e24b8c7c8ad3028c0e681d10ad23f522f9c861084d148e9138ba8833306643954117879e045a068c0d116e1125e068800f113a2dc42b380a30ae214ec24b8b530dc645ec9088523035516e62b286d307b21c6c90d452398565ce442a9533015609943269704892f5bfc1bf81592d06125c5d9441ba7da2d4a068c3a105e601c4068938b031a0f1ca0581a50aa200e4326956b0782204ca6c93911001102e8f583370b2a167436e861b100103460a783a100e214ec068840b078e06ac95d841b23765964945441b8b2216548ad8161288e16e2205c00f07420bcc038853b033a148c20d83250d9e2154055873281a30e843ae82f300e209942058411113e067c0a7971707420bcc03882650a761934a7a80d12ad6204c056806911864fdc210851f0a22145c27081b928665d2c88b85f32105227e0a7853b113e2d4c326968528d60b9c03493f722ba0ecc36784210b2213840dc820121a20cf41a89028913f14ec371864d2d9251aa44eca8325220ba654182e925d61d7a174ca832dfe0ba244dc00f10a90ba6007889b26ee05742bb875f0a76028c4f38427029e053405480ed004a5b749b797810dee0ca41748c7b2d35226e007885b13ce1d7a44cc05526ed225e60e8c7b04de315215ec2bd1df5224e01a8ee0911f471489f4069a7c201a2446c19f0ab916ae7a58ed704fa3c4a2d2c5ab0b49066e371816506f10046008819a91170044bc442d780220b5a0fbc01103ed11f6008847c8cc3004433040ed802203b223fc01108fd22260088c6082f700440bd40bd802202f2442c0112f09) (ReplayFast.packedGroup 6 0x1d26bdd87608d7f1d246ba432b8656163e45d800b128d0fae1c1838d10ea5b7c59f432b8c72038c476882d0ba64e443c240e39176002c2e997932f76178c362894f0dfe038a0e5c27f17de2f845f982bd17ed04ee5da8bb70ab9038e20388ed06561afc1f580e3080e464447686bf207610940e588d3129e091c11788bb007a009c4168735207e34dc80090b70276029422b80510bb616d448587652bd20cc440c825f0b1d0cae4a9827f0655254e6ec82731c4d25466cb8f7904fe3c8a4a7c8bb001623b42039039128f174cbc997ba92872f9c8348ca692771414bbe4927999e2f548998cc685c309cc1ff82e11b96374415e8cd89217234c10188bb007a464447686bf1a6e42ac80090b700a24c442da84572bd11afe45d803d19b620b46b780270016234c8c88de3084a379c2dd85e30b461afc3628ddb03960cec09d8ddd048e08bc6f28db5121601442ed97bb1b86188412e930092470914bda490b9d02464466d8efb1bc5240e371880091f3237409a48c7918e3b4a466c8cd068e0ce464d48cd98d20cf462748bf918e22fc77288c7868e0ce479748bf867a3b4a458ccab0682314a439c3b1238121b68f593e52ec1217660c8c290672309a163c2c705aa3c22419caed1e8101e622b807890470e8c40045f58e1e17d438647d78406343441081850749197e32f80f50eed1f560c281388fa7086469a478d8a760542217c4530b6a10ba32fc65f12a91dbe2a5852085cb0b943b78e9906823a7a3b7c33f289d1b9637f86628d230d6c3684663917e43b473b465f803225b2325c505251e1c32317c4d701ce04ba2f8c53b242515067d6854104463e9a1e5cf3f07963c922d0c14f10aa5ce443d45078a0e14640c7457b807653f4a33456199260ce4651454986c20e92200c57b1f7e1004874454184523eb227ed1051dcd12b68648fc5068243ea200c34b1d5503fe78c8d8d01fe38da1fcc0a31476006455d43d196e20a742598b6a85fb028c3b7801905fa2ea453d84ad15110bf605183d105fa12bc53c43d1897212cc53a42fd81462a1c00c8b76853b028c540801916dd065e14e80350332077c0cb42ed982e301419f8c2484d7028c4b18019133d066614e8035033208fc0cbc3ad04d60ea40d1800f0ef2164c2cd85a3032e1b5460b8c05069630fa135cc19180e0cfc6134199853a00d40cc829d03db18442c9829283d7006493541b3858a3bea0d8d6970032100a0ccc29d006a0eb43f7418b84ee09e46d44159a0aa43f413c8df881130d24b83401d8d46208a00cc0190112056400e416d833a0f720acc2df02b100760118089003205841fc86e3073600741ba816d031606620d7d66906ed0666908917b033a5c8cae7418b8d561a9c96d416d803202240acc0230dc605841cd837507361b8c29d921122f6067491880db807a242c2b4401d814600743af802302c23c8c191966b2dd90076371816107360dd429d80230aea0fc41bc801d2cd65bb4bc6401d864630848c94019803200740518b50803b008c044853b0032003c0ac872102da2d4c38f96930e9e51d43a583cd074e0ea443b88d3003a56a41be840124ba06c458480db16ad05b601180190c7e168449083d51611056600c96250032008c5aa80191f9654c41718b08811300640ac802302da062c1c680890e720f340cc8b5b0c161c8440a874b0fba57645a9419982b2062c04483d5071a1ce40b680231666182c8de88150e9e1f74aec8b30831705b40118159003227fc0c58a2707b254c417189f0831746f43a78a1b0b420f544f8416d8046056400c85250ac2180ca2d89eb02b2008c292856128b645a47e5880b2452180c4fb872107e21d2cb3c8a1a82b30064051815914022d648be8b0b02aa052c294802305c64b620acc0a302b22ea4011816d02aa0e34aec87d70f1e3b8c27e8b2e82db028c0ac8ba900460bf451189f32cf20f54a9f4159acbe05640d780a327262864051838d241610042a085490faa09ac914814b124e248c0cc4159814628acbc78bb0822f470c2e68522811314b40aa838d27990066011837f00320f443de401981121c8400c815907a2028c0d98ba928ea045c07b87d32c264d9a08bd62305da07b2044c01901465a0c4db82fb022e2cda00cc089031600641fc837f07a20d3c0d780a307ee5a0c59b82e31e6a0e9418e8f148113062c00c83f9069e003c2ba87210dbe1d3c3a5871f28ea0ea432f86630112068c061862f26e221b4b3194710ba617c41d2831d1b0102261fc818b0e421d2c1d494750e3e00641bf83d1069e06bc051816d03d602241718b2f13e61b4c3c641eb834e4dc49fa862e8113062c1fc871f0cc61c843a583a9074e51d43a7801906fe0d3c0d781a103d6312c325831d0111192e1d2864b106651ea325d3b51276192c76a41eb87f206840d7834f06fe00640c5871f0e421d2c1d4816d0cc60e9ca3a81eb063a4ed41d28c1f123107ae00789030e061b940f585cf1f2d07aea2681b506860d0473e416d8cc6197c39094750e9e1b7c2ba966303d6069c203854d02da22ec48c8d9d063a0e920b6c009001a312c0b68521089e509461a41eb83424fec9fa80f9281a05445bd803b0d4204ba0c5c15907a2028c0d98ba880330dfc1e8800f014614ec47c85750e421b7c00c9693074659ac0479383175222c443c92af0a26056c0a781a12382)) (q (ReplayFast.packedGroup 6 0x20f414d4067a6f2019a1c9ccb104f22faa18fd191052d0c0628885050e25047e0638024817f02fc180830516fd02fe55c830715a9019e03380bf023e104401e831f117655b44918943081a0e4c5eb834917f502d605a8024882314142878477063e1864470440d928630541a48cd2872718e413f894318160d24644431f8a9a019c08f88b486372f5c5fd834317c908ce60a8cd30686325a08fc5590aae13ac287854d0a0a011c0a8811f08ee5344b5c411f89d6011c0a88511298602540c297b1100102fe033854d017e5c8c0d540bf817e011c287850508ee090cae540bf80ce143c282811f08ee2354143829b183a11445ec8c3b1866029405f411f80ce1534062d7230359019e2878505018a019c72d82991f7a11da062c04309d6143c289850502a2031404a9749048e11da062c4eb008605440ce81cd0a1e15342828cf72b960c9c042885480cf4fbc02181cd0ab2155c274850f0a0a0c6c23b84732b96185c2e48607046618441478637063e047c0628066863f0c7c4f39280863f031c033431b8a1e1414a61847102520c6c151854d03510c6eaf8978c84db090c38a41e383c618ac038831b078e0c7c1c9890f0a46172c1364393882201ac48d831f83c601c40be801b00160f1c208831f081a0694bd4890f22b60e4c0a84411878e01c418f80a70637078c315897700e1078e03881e3063e0f1c3a9831f078e06920f1c3c700e210442e781e306365c4a208c31f13650f962d3852287971fdc09f87e4873f36546bd83411b050e5645f83ca86af13346254325a73611d218fc31f064a104cb2e4325864a2f0c1794325864a06749f7858900e10c965e1832486570d6ca6a432580e20c949f7967d03464a3c2118952864b0c7c19293ef082a13f2192c31f00e20e7c72c967c863f2f0c18f426d84da1fda18fc2f317864fbc1e38395083d0c66115889085e701ac1e3831300e109b6b9787e480d701c420b82f300d609b418f80712e260bcc20b807126ae0c94136922706320c7c17984110832105c0388127025604743bc85930b360cac30d87050df602ac06488b703a2548c8f0813f0fed0cae03888c506ae032421f8475133a3d1a192c26d05e6106420b832506320c7c038832b2e264d5a195c8272bda1ffa192c2f3082e01c4035c06b082e0bcc136831f00e25f04a4e426d84da26d43ae851b05e6104420c841700e2587ca1b83bb077e564ca0586c90ab61c94434832506561accaa686b324f62444a4e432b89461294225869f0cd10c960548f6f0f320c9434f86b32d610c96192872f04ad09b620b83e500e2146c05589b5118a209c3ae832b0d665534136959e936b1d6c3ae841709ba139c7a349b380d601c24d8c8550a761b3a4d0d41501da0702412d6f910a9146e28d8071104a5c4a28dc07105e6105c9ab450b8a16146c3678ead095118ce46288df0c662bd2412c2f3082e01c4355935685e7105c179831b0d5620940388cf713412096038831b11fd1ac687582791be50bce20886b105e6105cac146b1904a08b412084110832011c35883712aae04fc77f81508d630bcc208841700e21ac41dd49abaaae467a4d0d79900e1209620b8071130a307a179c411082e2094179831929d626aa412d1b70822106420b8071064a57c412081a5134226c40a6882523ca5ea24d8d5f113570694b3997a893430dc4aab8eff2ce5264e0df88df0ead262e25584e7230206e24c4cce91595078e4c281e2930f015c04b4985808e010c0d240678a26143c275806692ff11bc37a973692fb00d47b6497990d2279a4bbc5cf0a4525d6315894e92e3006c00694cc92db4fbc45481a492d7307c0f0800d23c90fa61f495cc8d6320942ca915a8a8f05f4005829088131ac435282b487d34afc9f7906287cb505c1f480710a8e0f9420488df120925a61118c6a828f14b40a3860a92cb02acbdd410d855a32cc08646358c6a50bc156410d978602acbdd830f0b2604343088c48914f06a40d58041114d258e1f981c081b7248c06d419baeaa066a0d8c3c7036120361f9880c861b006c18640538422014a4abc043171124f6b6382aa926700bc4994353863a24f210ac21506a5101e203802291d7248c475495580e252ea153c043054d0abe6ce82ae917322e4011495391b6008a4a7d7bb00e10aaea0082aa928f0d7c9f3490b80fa06a40d5814d10dd046e42d815d037e19840de818f02360e9c0d241ef830a07ba43fc2112c5912beb0f887e88b712bc22d42b5a8d60ad211ac03529823c1c01082351c7121d62a883c08f0b0fdc3994761801e4ddc9fa88828097185c120804b08e91d4e17388a92801019e03380248e933154086ccb104fa31ea080c055024103fe07f81011ac604347194101820e0402195c8c50ca25ac2071cd4d1a6609f468840a79e265c0c6c34079905a22ec01e832b0bc601e407180a7080e33ba071c90f1d39029e416832b2722178c2d180e306fa22ec00588ed014e22e43a440a780f2178c2d193910656038c1be88d304064644476882d0ce6185448786bf0ec23aec76081091026029c71540798bc6168c9c8832b01c622ec00588ed067601e445c97bb0ea501e641688d323220cac9c885e301c60cec3c2887502e2080c47686730c2a243c35f90e121be042403c4875921e42123c2c32b117600f49c884071a751d965a983831435) (ReplayFast.packedGroup 6 0xd0c3ec44978ebe14fa0e3cfe1092e0a040e3438f8406115c1c7439388ae0e4a254cdd704ee389224bcda71c3609dc6e7440b829625320bdc4e102f508ce097877704be00640e9417b83723daa086cc1d107209bc1388bdc81df5b7c5be40e38342198a06dc19d033103661fb93e50779026e29d83a30c09020e80283412039016e0e681d1055900460718567233a31f43c980a3001e04340bd890b0022036c00a8083010a01648d0805b0dc61bd43d78ab50816343403480ef0355016eb7f8567233a003c24b817b0022028c485899b01b6020c57d8c7d0f26468402c808500b6043411980e30a6a15c402b855717fe0364254927b2396026c55a40db801e109c06d885513cd05ee00780e318fa14d42b884e9031a536c2d080db084d00462b380a3001e242c08680e318fa1e4cb7f89e7084e036c00891a107f605ec1fb40db801e0434063817b01b508ce2b380a304650436071853513ce109c9b793771132245a071c567233a31f43c985352dfe028c1d1839b0e0e1bfc0078497021a038c26d850509da1b4c28585f326ee4684a678abd2139142e1fb850b268e49aa285c0a30ae232b48848d4523de085c8094505adfe0e8c1cd8c7d0dfe159c8ce849701c6136cb7f84ed0da62abc5518e3b15ad13b629a80a32142162c19444db86060bc454c8aa909be2a8a071c3a3156a04342b3839b01c6266c06d88a4821b159c05181850351038e63e8793074603ec8d087070ace4674b7f80a30712261403491cd064e49ec0d5800f0146261429a885710ce159c8ce849718fa1bdc38387930ae2038c9f797750a41038e00a844d23c2136a06dc567233a125c63e80a32e26036c27484ed07461c1c191935900d22134071810d0452243434644ed801e14d4b7f80a30ae24dbc0c694db0b42109c055878489d31bdc9b940db8ace4674b89800f0f2614d4b7f80a312165bb42748985124601a42b480db0842020c93d851f2716136c42a93970f0a56d428544e98ace028c45382ac82f7159c8ce87930a6a028c8bd86e3084e3dbc0bd80c701565c4c06d8913055905ee2b380a3001e45ec4859211029a0e6c371816109d2467463e87930a6a15c442a80110b4205ec412805b2992155c26d84a9106a472cb2c919e89d3053c90844a383463d5222dc0a316ba2d64b6f8a008897010c483442583ae0dda211c6b30d56381220fc3cb1979106622c96d6882f3f443598fda882b419489144119b72382cb9a8e0883173e6c0c58fe487a73b840ce819686ef3f9c7c682171a2d0cc6386978b0e1d001e01a8006865f58846ba425f832a268a12eca71048229aa0e9c19512cd07260518195136d071e7cc82791b4d056648c8159207207240e38cdd2e4637cc13c904c838f072412f90391232071c0e982791fe608b40f0859123925c6472341d39b6e08b40f09725183d071e0e4825f005e10942d881c70bb6014477d81e703e2074c6e38621058a09746f98df5074e0cbc6f641d38392097c028821708ae00bc81c827924b20e0c3f495eb0ee2414c03a81d301f60c7e03588ce84bf40e448c825f04f2414418f904c84bf40e448c8df71b8e0c7c35841e786ee1e9a0e4d0391232415c6fd80a521d65c8c18f8cdd21f2115c01484250b6a0f4c88092e7045a403caf480510bb607240f88819069e097c0f390cb065f0cbc198930087a743ac18f90f90b6a1b341e988e303c2307c757872d0b2200248ea896b0fc20d3c8e281f103fa403a1e9c457040608b480783938bb60e3e2fc8383903a0dde3f18d88863716d42d985b122790c0674195b884db08fc1364191849e064214bd4c31d021c52135c94d02aa055c4ad426392f2109a120c6d3128108ce7b781aa80ab01540124195aef2008c05183c7133e09ac923899507a64d3c42c87dd25fe4d9a0b8c38f08b504ee275958c80cf019c1c240c584860c8a033c067018a4fbc9ba40c580ce22a414d406789d605c40628067087a04ec1198c0e82774f1c062c195018a04ec033843d09d213ac2888513052e10441d683a7066e30741bc8279045a2fc45eb88d309da2fea0cac0c500ce10f40ca9391179908ce4768298832b13ac0b8c04702a205c409d854d29b656bc0d541718276144c28297230329031661d8067087a05c4062822d236e3074119839317d632bc8db8c1d0066098a119c29711c64b9c13c831a818b04ec27585130a0a031402394f9018a04ec120823284c702948d887730f5a098a119d61d29860c02062c54d02e203140b88233052e4f1a119c13b12761444289837700ce10f446a823319422f2c6068ca508ae052c506423384660e0c20a833b06a2302220ac067087a32445e48c9508ae2832119c23300ce10f46088c131772115c5a24233829627f20b8c54d082a05c420881a882e304ec20a95af1276396c033843d0a22144c6628ca7182a325c5e68cc917a2174c22b81710fce0ddc1198c72882b0a640ce8645036510460cc81de84670d444fd413b82760a6411f854d03be238c0d441b38ab21de41e0413b847e019c21e840d29c20a5c973972311c6238411984110ab2155c27484eb0a1e1444289854d0a0a2fc418d813b17ea0eb41d3833706b630745f681b317bd08ce033843d09d213ac662823317a22f34664833706b6115c639821715851046a70823f052e307c00596e30b2609e4bdd8c1c881b))) (q (q (ReplayFast.packedGroup 6 0x22c29d811b003a008c04380bf01a20e14b3c884924ea4ec4b1d854307a102fe043800f011614ec08d874f070a1b4c05f83fe835f14ec0b0839b0dc622540d792af0c8502fe42487df107e494c36993f1028a48445338b3d251a2dca043c00f011614ec08d80a314da2df40438b85048220fc929928d017e2d02043c25f0046003c29d808b02360074051874f175218fc04384f507f20be41919713217d021e12f80a31752583442487df0c7e022c5be8565003a1bfc49f8087117222ec1c081450c7a13cc5b2842d0122543a1c0d21110da55f212fc0a30da62df205fc0a3170a1c6c908814516fa585c12084f7107e494cae09322811724c400e808b017e480c1e683810e9e097c24e924724060f342b1847f16d248dc59d447f897611fca37449d8eea158c36686d305c22e0459f8b630e361b6cbb64381817e09760ae811981464a843af40bf8116158c00e825d0e9e1b7c06881190d9a1b4c5538823017e2d8c55c89450d1d04662b1808b04ba1d3c06889990232160212ec08b0702097c2b1877504ba12743698b3f276e2e0224ed60108ff202c91483ffac8a2dca1c0c08b003a0584170839b0dc61b343ba87590e362e040118375006a248212eca6504ba12ec8c5946e811714ec00e80a301160e044ae83ff09b61d7a1ffc74f05d212fc1ff8a6a87030e04b7e8b3c8703022c2b1853b001e0074051899b093a1d7c26d920302ba0f345778381096a2dcc38d937d10a248a4395892f08fe05343be4381a4060f349bb815d001e13bc1c088091016494c2fd937d17021b4c9f88729028a18e401183a70752063c4438c1f064221c415743818ac64ec42be8b81157213e49be838110a61f2441b8b1489df20fc424925324ea4df49d88b8089b729ac12e86d3109249d43ef93b109de12d4216917f14d112764cd808b0e9e0ba425f83ff25d629aa1ffd3b1069f202c91483fe8117158c045899b069e1d3c0688b2516210ffeb3c8022869f0e1492b8b728233202c914960d0045022e59e801d02320584170839b22f6022c04a95610dc6008c1ba8321246106d60c783a30dfe003c01183a70752248c190887103690d0e69f948f1a1d0b861cd890284a70d2424e41e7869e464449183590a0a094c170834304f240ec1ff903d1a46085c0f343439b6a22f46f28de319b6079e02881e726210b8613f82e084a7464412984db0b92374c70f8e1519ca36fc15c8efa858b0afc1a182c509b658821a1c2bf068609e4139856a868741041a1879087c70f8c3aa42539a6e24d4129456b9bb637a41a18d6e86170c2c74a82790e590b0e161827487c71f2c0ac83e3067a09fc3cb449b81f2126c6c9451f984e301c1a18c4089f73c943e38e6c89eb023c2748822867f13d427d90e5067e3b1a27dc34b06823a9a27acfeb1d0a0d0c7dd44ed9a8235741a48cee811302247bb44ad806a573c7cf8f6d1b223bcc8c8979b0f49021e0a780868953198c0ce839e800716ec32091b30005007600e802285cb028c27084ad0372231c19c84fa803b1bec1728237033a00743838e7e85cb0074172850b11aa01e4477830b09ea13b413f872d0d464332172c2e50d465c4a172c6fb0ad612a400e8e7f0b4e16942cf851f05c915ae1e3801d1f220abc35786fb04ea0cf42b58918895306841e3801d014612a435785a70df620442cd875f0e4222b22d3c6af078e15ae126832289531c1c00e86fb0ad500761e3801c84eb19fc2548275050241e224ed0410f2e136ca8342c3868e16fa00ec01d0045037e09787770586256400c8980803b007438386f50e0a1bec1d683a706aa037c24e85a711de230c219449d8df61c1c00e874f074e0d5446a86f50646183c30c849d07b916fe1a48680803b028c2df801d0df6028c1d680230ebe1c1c304861503c2169a2e4d4591c1e09cc6e545bf8d5e1d7a2d3c2af033a169a2d9c9472719169e2d38f928a371cb4185827f09db146c74d443380f240e427684328b4f1b5ca02430b861623622cdc8cd11623232256c0a309c206e4256449d875a23bc0ce80df055e15d41e381a10bbe472c94c824f0b36456cba58f050922127409896ec8b37003c36581af0b5a144c316458b922a28122c4c0191ea23ccc37f85011e9d155e9168ab48a6b0eb46c0451f9b3e0d0ca93827f1d09146e28d83490676421a28dce9f067a3a62219c79706924cdc74643e3a0721d5485982732c5e1e42185c30b1be20cec6fe430b86920d0c6f642bd858a1cb4123822f07c60c2c6ae914d205a44f415e912e87c73b0475d8eb719de3a2c22b81090ea10c2e1a190df21c2401c86d82bd1a750b1685f8e9d068642120f8d19100f213b43cb82c503e21cd4783830b06920e9c84889230a0a34dc49a850b04a507c68c8903b00f213b43cb83e304f210cc74687e106860d248e290332072248c2828d2307fe146c470896b207a0d3c0f8451b9246348c8c8903b0b7e080c123839320790b1603c84ed0f2e46446e18d6f1bc60d0c1a48ddb20720e9c49185051bc2336c6da82c51df6142c6f244eda32201e426d84ed266e09ccb108e151c4a0e9c1a48e0f20720ae44918ce50a0a36fc77d8e1f0a17091c470450586b608bc4b544ed80f2136c8c88dd3208235b41a183491b8a40e41d3892309da23844b5835b05c113b6123822f05c1136e1388f06836b06d4172944d0682) (ReplayFast.packedGroup 6 0x5941498be702d905960ac8c1d18ea413c06180c9145e05949cc404d81de021c0cb81af0d561a7c359800700961bf4377832101f6205c37380e30daa16440c583790c86472402682348317021c00388170642003c43581a681c7038c1ba416d9daa3cf40ac828117d24f52077c01d010e065c0d786ab000e012c03b86b329a604340b680ee821b0ec41d688c51cfe20448e040ef807e021c00e81c702b209d46d288bf102e0b0c1a3874f0dc64c240c587eb1a62116422982a91a2501de67b88ff25ce307c0f081590012164440b81fd1355012e003832101f606bc359869f0d5619cc043801d0dfe1d3c0258cf7232223fc7de8c1f03c21e2c00480270b2216bc0fe80ef00ee34040cc8279021a384a0ccd0731fee34ac4e5410d9b7624cc70c4077821a06640da8ce700ee338a0dac2791a5e01dc69641999a5209e4670410d821a140483882791c2d043622a8385141a5b7c5c840efa32203bc0868e231c2a374c6df8e1f08323392086d1911e0e04346ad8d5700ee354a086c0a5146644ec81287b3227103be6809027228224cc89a404b810e06bc355869f0d66001c32a86ff00961bdc19081972b9e5a8c1d686630342038c1bd88e70262509c9ea94d71879038e289851927a9012e19080fb001e02dc0ce811d10d658fc437804d09520eb411a4007835e1acc3558197007e021c18e80070096092c37f80ef01c606740cc83d31cea0d2c7bb40e3ab9e0ec41d688c51e52038c9b88c37021a598c16e40ef810e06bc35580070732012e02595cf075a1fbc1ca893f00cf4fd4bdd404b833a06641e98f3d068a39d2003c1af063a080c359869f0d5619cc0cb803f010e00748c880671f7a08b411f804b01de06840ce882d29a64f5400340ef81460b7c0da8035075a0dc40dd81c9053a074c4d287890ada0dfc07741d3897626b44cd826b2d6907264a68a0d097628620ddcd011eb659047b241b59eea3d4c9748ef32b0e0b4c4f641af832e0b7c04380a30ebe0d5432996ed06465c4c0dd81b5016e067448980c9024e06640d781d511da08fc3e282852b0e13b43db8a1b105e1a243458459141906be19181bb036a06740cc9713112606bcb8341bb81461d7c0cb83552e260c8c01f8087075a1944005801b02a206c40e4823f258e1cb20dac32304065c4c00e95cf12fa00d48c88fbd045a3d7c7cf8ef30b6a0e4a0d7c34506963f7437f8f76832f0e9c0d7819d036a06ec0cb81c9aafa1bfc19f41bb99ee23b411f81990e5906d60d786ab2f820a7a0d7cf89035e0ea41d382df010e0074051951323223ef40da81bb0ebe57b4b76832301f608fc11681590eca18fc0e485db03a6076c19e915320f2357471288fd2279076e8c8831b1a760e3c86f41d38c7e46440ea86cd105a5834ac286bf108e1ee414181d321c634ec47e90de83a70cec1a88ec5059227aa0e4d00706760cf4745882d205906eea898fbd035e0ea41d38087003a001c18e92e711c60c2c2a4800701f600d478394c1095a0b2477941b5875200744be41af81461d0c95c40b18b8e143c030855d0162126a0cac2bd065d04664d6899b032a07242c694e2821b0e7c0858cfb19e60d0468340ef8ada538c1c240bf9b02079c162408d8c4221fa01fd247007e021c0468a05017e2d0c9de8b80817f021c0468a05014603bcb6f8b3f0a5a1232046c08d007e021c05f810d1406289c05192631455043608680a316ba4ef45d8410d8ac6182cb45880b0bf607645ad83cf166502fe05f871b2f0e04342b184872d150436b41845a817f028c05f9683140102fe38d810d107e494c92880be821b0904b4189fe811b028c01f8087248e02341c6837f22fa280c05fcfcb13fd023605188ab0e360fac5048843140d00fe3a7803e8117266c1c6894c807f028c3af8963023206ec0b381690a1a028c3af86df010e003c00e803f01d20394390874d01161ba40db8f05024a048c36a8713074a095449281da807f028c3af8721007e04640dd816901461d7c01186df0e9a1e54b7680bf0932023205fca5b241d023640688f51eaa128c0d081f1038d00fe08c81bb02ce05a428e850d01461d7c36f8087003a023405f874d09ce12ac007801d014626840dc803f286902fe05187210ebd023625580e90e42022e00780e50dbe1d343748f05036e1b5438983a5287e249417f403f811a00fa043c08700320e1405f808b05d20a741a79168811700641c280bf0e9e022c08681450da606bc29284f1150906be36980a314f2149c2788a92821b00649088a850032137c52f408b8e9e00641c280bf003a022c086883b03a5043600c8a850032028c7e584df048229844258fdf0fba3c0c1fc408b829e1d3c00c8385017e007405180230116074c08681b50c7255b412c82f7124228ea045c023029e06740d0874f017e503c2699419035e1f14287808a836b008c0ce801d021a10844718d1e821b1acc19083a3160502fe007857724064ddc12e81b5034206740a6814f01da02fc011956d11ba1aac08683ab0aba02c4a1741b5801e14ec08d937702ba480c0da85f0817f480c00e80bf033a008c1d383a9055e20b447183a307c502fe0ce81a1001e14ec08d937702ba480c2bb801d00460e9c1d483ab06420e8cbc089b102b23ef40588f910aba0ce460e8c6504f22f72045c02300321aac93583f7197e4f546d24087801e)) (q (ReplayFast.packedGroup 6 0x3c043866100f202241cd83a1003a001c0118507031e54bc175840702be21bc04d951324e502c6007808900fa20c4043952f003a0e6ca628183012201e4bd8853b0cc21bcc1d08007004621bc34c81a70a9a148404d92732d4a0ea424f96a68137001c1fb809b03ae28bc75c409b87ee001c75c8f8d03d6155a043c079011206840ce800f0a76046c0c2801d2c3a03ec380839b074205bc003802301360fdc0588323010e14542aa940f07864e2447b8bc1124d021e04483a1073601e41fb80230342067400e961d0e0214ec00382eb01664f541e186c3010d02ce0c2961d000e10941fb8007145e3302058c3f7000e5aa409787d7145e330c66081791c21026e01181a1033a003c29d811b0302061403c801d2c3a1bcc1d080070aea49cc39096a50752026c20382ae81370c8c350809a811f174c0f080228113023c00393732926022400e88e10045023e03c801d2f620226003883280f301e4038801d000e0e8438788e12d5a1b74578882b00e2001c38788e11fdd01e60038af1003a008c04488e300f2248c285938d0be90226011800715e214ec044819d029a023c8ad83ad24de028c47a86a70fe1028e003853e813702c4098408f800e165a044c00709f901e600396ad0a121c3a00ec53b000e0e8c00e80790e1e4b240c982491d6501e600e83a300f20632043d29f0a7d01e6003802311d600741d1853b072e21b4ad4401d8746001c0ce814d029e021c03c9373270e4e7400380a3003a05ea03cc087001e0e8c4d8814d03420674003853b0146023c04a8079270e3edc38882970c1e4aa4b2c893f0daa22e436182af09c202cc0dc855d0ac2192203cc6dd0dc60cdc36e8095011e001c04d83a30112178c03c40898112185437882e481131b8caa54087874606840ce80070a760224b91824f0322144428b80872dea02e42ae83b1079102e60448095000e0e8c127819d001e26c429d8191010e5bd42c986df2e46023c36780a3016656d426c86710d6a0f1c24b802281130e8c0a680070a7645ecbc093732a6a4b249c3939d04da47ac9b786cf0342003c05186d50d865ae41e395b505fa135c56e4087800e1da203cc3a3000e5ab4387824926e501ae6688ccb190219d4643404b9c0e5a7c84e403580960bcc055806b00e2001c4ba85ab008600d44a740779b0e5e74789404b800e01c403581e3007f3d2c789827f1b0d00d62c98568805706a409f93da804301e428d83ad0041001e1e38006804301e481c8253057d007600780a30c5e04e200cc0e709ad001e0038019010e0074011807900560eb401a802127de02247ee40219f2e008401e956c805713ec0158e7706763cba015c33d069239aa010c0211f2d007600c8077048a001c00e80230a8e0086b8981112f19007600c8077048a08bc0438203000e00fc00e80210046464403c802b075a0ea40f6819503621a7406f80af2f76164c2b483572a7900ae8c89707006a25f47cf8ef31eee3d7c2ed97288043008c37b86ff003201dc122822f010e001c00e80a32322012c3af802100560ea493c402b80320eb4051875f2322021c03b8007007e1d0c32781b103290086b8380350042122c4be8f9f1de64ba418d86870056043c4e5404b809601dc00c8245232248841be8007007e00743a786b907ee02e401a886325d21faa05cc64f0f2a04e43bb8118810f006400382a5010e0eb405c4087810e00644168022810f0064043813b054a01dc003810d045e03bc05f816502b20a320b5d58b233d059600c8007054a02e2086c019010e04ec1528077000e00740b28245021a02e605c8022821b0a9414688c5075246440ce88731846043461e41658032021c09d82a5000e03bc05f802302b306747cb827f03420ec45ed88ac821b072c5de40bf9e5a3ddc19e8f3c80cf15ccaed40198032008a025c39900ed00660038067017e1b940038067017e012c60b8c19021a00fc1d383ad0a6a3b649188ecf03460ae42038117267e0062025c0670dca04341378067075a1bfc025410d80ce001c7688e69068a0d2c78886ff1e41019e003819d246218ec315808700cd01de03b802281df5cf4790407780ee001c0778159021a23fc41e88e30865043691883ad0b3604320acc00700ee03bc03c8159075a231468f87ef10ba4a3c439415980f248c2077c19d19ee02fe1ee87ef080e14d203bc007010e003c00e86ff0caa1bdc3848023017e01dc0f480ef1b0253a491880b7034612a41ae8333075e49548e1852122c21574bc68481089a21ba077c3ad07522314077866306f614644394077803a001c04386ff0caa008c05f80771dd6056476640bf99ee23fc41e88e3017d056613e827b04de3bcc6be8bc31dd101de01180870dfe152434880ef00ee310428f8c2711c60d0460c40ef8ab230fc61283c3068223fc60b401994a6006458a40e38a9615348f740778e1247ba026cedf1ce60d2c7b8404b9e160d2c73340078046021c00e8197035e1aac003804b00ee03bc02681a1033a038c76a8f3d02da0a045f340e3833a068404388170dde038cae7404d81de00740438197035e1aac003804b00ee1bf4377804d0a9615340d18159102e4e640b586430dda0dc20acced51e7a056414083ad2b7635ca026c0ef003a021c01f8197035e1aac003804b0e9e1bf4377893f00ee0c84007804d1daa586c79e82770502) (q (ReplayFast.packedGroup 6 0x6b600381ac8353001c0d442bd800e0efa15cc00707790abe00390808553001c88a42a5800e352a151c00721390a7e0038ffa853b001c7d4429b800e426a14bc007202d0a4e0038cde851b001c6c34283800e3f42140c0071a9109fe0038e4284fb001c804427b800e347213cc0071e2509d60038cfe84df001c799426d800e34ca135c0071ca5097e0038d6484bb001c1e04259800e0eea129c00720bd092e0038e488493001c7804247800e4182120c00720cd08d600390368467001c69341f1800e33aa0f6c0071c6907ae003908883cf001c69e41e3800e38320f0c0072235077e003912083b7001c80f41d3800e43c20e5c0071aa1072600390d8838f001c72b41bb800e428a0dcc007221506d613e8164806b00d405441b1800e0c040ac87e4835f001c7a341a7800e32da0d2c0070625068e34f96f28343001c0d2419d800e1b62029c10700a5066600381a5035615341664197800e1ec20c8c0071f0a406c0c88db8832b001c7eb9119223e5ee46a741918c3e1e8207ac0071ddd016e38f8007056a0ab402d866501ea50b41f980091325062e003924a82f7001c02d86bb0d6e180426c4179800e13920b6c6a12eb502ee44f828e800b0b0405d8309000a1d8c3e14165800e3d2a0acc00702b220b4155862b11b50566003882d0b962f0c62b88970a46189c314888c80e7001c1588073024e047409580c92f82452429186ab064a18ac314843b094a419c72b912906d2446c1678485163d044600380c302560ac409d86112dee0444bdd86b5127e01e209dc0070562164c09d8779063a33dca4e8007024e0474095831d0b261de434b86a70b9a0c948338e5722520da484a979e827704ec2c980c32e3d04ee00383e9056104c6560811992de12ec5654111800e5bdc32787ce821b042c34a40f1800e3d22077c007008615a42c989650625039e0038f4e81bf001cb8240db800e59f2062c007197502a60038f50811f001c2d58007015a02a43fb80412b0202e2043c0072cce0ecc043808e8153001c054875b06420e640568cb7000e52747a78ed70ef20d2c2d1915b1cdd02a600380ad015201e435a88272ded02b600393568153001c25580a9056a108c3e740a9814a1acc03c80a9000e1c3436e86e312ae5604b7b40a980f2029435996350d4214cc29b80c5015202b472a40c5800e14dc29980a500f21acc97196350d42533426c80411fb203143bc83b32f7a5b42062c0072ded01e600380790e0e3d4205cc0072939029600385aa80f3001c30a800f00f2227c3fb83cb014a1bd438286af19660ab43a480070156067c2d093da814b001c30a8079113e1fdc02080a5000e0f2c3fb841f1ce20542052c0070fee01041e58af102a101e630a88e1000e0ad435787ce80e3001cbcc4023881626b2010c03b291900362a08342800f00840038023001a01c40ce862280e3001c0388e78801b01e40388023001a0084003919111aa02e474b8cf11d7a3b0c2da80a51af2077c9f780db1d91029613c80a51d9228cc75f86ad2e2502e60118021000e0a9426a4079804601e4062819d054a02e2062c07900e2008c01080071d2e4ecc750407980e2008c010800701ce067474b85a91d4101c603c893f12a601c203cc0c50046008400383db00e20514011800709fa001c03c883c818b0514003807127de13f2038c023000e008426a400d818a06740038071001a51ca038c0c5001a008400382a32e464fbc07880c505464fbcb9188ed00e20d2407780df018a5c8c21840ef818a0a8c9f7972311da01c41a48007033a3b2206fc0c505464fbcb9188ed00e20d24010800704e6067474b40718042001c83e915704e64312006c0c52c060034038841301bd0036062800d024e580c15880df8042001c786810d1dcd00360628007001a03bc06f8c43188a00e4088835f07321c0c4c34111818a001cb01800d1dce008478683a50496008c086c26f1e45037e06280072c06037c39b4055807202a402a40ef800e037c062960309f9031606280071b2d039e01080070fe2008a06fc0c5000e06746cb40c5818a02dc01080070c46008a062c021000e3c34b9180071e4609c401140218042008a05fc6e3236902c60589151229e19e485d4021878e02fc3158953004102fe05f858f000e24fc14980ca817f0f1c010c0bf000e008401183ad0802067406540bf8c56001c0108023001a0eb4bdd93f50801008601183ad000e151c05f80790042091c47782370a350086003802125c60ea40df40bf91fe008a010c0230a8e0ea4011800711d6464493983ad03da23fc03c8233015e5eec2c986450ad20654010953d189606c4285822f099a50fa05cc00712a102ce0a8940300925e5a058d6cb218219d434190c28147031414d408f81562412044d2270021021e00d830e80f3090cbd1401d8b2a167430d400d810e001cba78079003a021c00383a724e6022429d808f078e008c19091eb001a55841d6800712e21fc2047c3c7004647ac006956102b60e9c1d693e50d8a001c94f818f0146049c7ce81eb27be075c7d74089810e0e9c901408780f200740478023003a02241d08087064201e438086f3000e02c40c2819d017202cc3258828817315dc2b98bc70cbd02ce04483a1016206840ce801d010e0c8400393d50fe102c6003873681374a94b9b408780f2007404780b10a76) (ReplayFast.packedGroup 6 0x1e417b91ad0fb649d4b2389a483ef0bc40fb83f324062832178c2f113820bc41e182f712be01e40fb8a4f079e5bfc5c6867b14ed0bde0fb82f10ce60c0c539407985e207dc03c867314ba0bdc181c72107e60f8c24486c7073d0bde15e8b8d078601e44c782f114ba07dc1f992030bc227ea178c07905e22d1217ac14525260e12178c3c306fe162215ed70103ed01e603c81f785962e4203cc3c30dd601e4b808b8d246657b41f88a4f05e20bdc96583c1138245eca5b95b080f35c041e18b8d0e4257b41f8845b05720af419983350c620bd419e8265085a0f5c18182f1153a0e640fb807f00f10f5e96583c2867b0f0c19e92ca85eb2e341e182f507ae27b448f894a87af1bacaf6865307e20e6cad881e9078619ccb88967f10121eec4d2967716390cf620f83c285eb116c1f88a0d07361bac2ba81610a760bd4b35854d27310996339863f04c90b2e01a82cb0022283416585670352051438d83c32f0e0fb4b418a77248e2d1a165c03505961cc43af80a885970f0c9b082cb07ae0f9419e83c287af0f0c5c68563080a5a2c1eb8b04883f0c1c178898287cb5a0c4fd43c3806a2d7a19ecb8d1f960cf4b7e83c2867b0cf41e1d683168d0cf601a8a7707b21cc45c682cb0ebe0f9491d974f067a0722165cb8d05960e6cb7e86e30e36210c1f2838b14ee48f436688010c2a2b0a165c197171a0f0c92382ca87cb1c6c421873914ed0f0e38d8b8d1086283a1ddd45b16450e9e9bb935d035203ac42a43a585de129a1c8c1450351047e067811e86630514b474323806a5bb217bc39b073227041c88a3485eb125c8bd42cb806a158c3f5968a84cb5c4c0b241858d461a940c24251807200f415a4213a53e107a0ffc2dd04f20ad414686a30d2603c417e85b7043a3ffca1087be83af0d6c8ee81fe830b0d1c0e5845503c1060624d81e481b300d419840c5806a24da03cc2ff04ca09a41284019806a00641d280350032205c137401d806a0c8a00cc019001e13d200cc0350a760bd4007814f029a004406c8185003a238cad09561056216548ad8079090e22943d789550916066414382670faa04bc8f0801880f300d4158887707ee121a00ec2f501b2061455680c503021c1c37c859722b6599c00e94dd00f100762d18595001e053c0a68aad0c8e00740eb82b1114a0acc2a5826723c20b320ebc1d70e323fb203cc70705961a9c03c83168303031417a80d9030a14ec0a68aad04261bdc26d81810bda1b441d385210a9a06ac15881d705ed084e9378596818b0bd406c8181030a14ec55686ff0de61c0426d85ed018a12bc29040d98a760bd40078aad10f24abc42a81ab0a9615341dd83f901b24a7c2ce86dd2ae6243c77a88b3062e19bc1e194430269036617a800f10f20eec1fc853b255e06ac2a88855155a0ad406c86fb07ca024410940d985660364133871902c9036601a938501b10f9601a800f0b8a1b5400e871d01b10eee01a82f5001e14ec9578855029e004447181e5239e2c042b791f90ebe099c1dd41cd839a07441f280b885eb00d40d082b100222ab4007887906fa2cf45a8838505ea538a27bc035102d13d629d811a89e700d41d244f1a82227d223fd4150c664acc46f847e810f05f4bdd893f011e164c064843f014a023c15f812b024e0c743578475010e067c1ee80070d22136c5604087810e0b8401543e58b320f92059c13d016513be2a881aa836b05140d0419d833a06d2276c5932dc906d60dd81b505e5139672c80de89c3389c72f80fd1abd0da624581aa800f001c1b44077800e01da01fc007007d00ae003802a8107001c0414415800e1052025c007009506ce00381b2883f001c20f44db800e53ba1e5c0070795108e0038422895f001c65c4411800e104220bc007082d12b600394e081b3001c06c40a7800e029a204c007081112a6003971a8947001c752449f800e38fa24ec0070c69126e0038984892f001c485448d800e1e12245c00710e9121e00397a8890b001c4b64265800e0992240c00728ed0c9e003832688ff001c4824069800e01a222dc0070f35044e00381128877001cb8e4433800e564a218c0072f4910b60038908884b001c4444421800e25ca20cc0072f5d030600380c08827001c65a440b800e1772203c007247d100600384ae87ff001c47843fb800e49221fcc00725150fae0038fc687d3001c49e42e7800e0b9a1f1c00726d90f4e003854487a3001c3c043c9800e5bba1e3c00722d50f0e00388ca856b001c15a43c1800e0fea1dfc0072c3d0ef60038bce8777001c45743b1800e4f6a1d7c00721a90eb600394de8757001c39943a9800e50da155c00705550e9e0038c8e8743001c9d0439f800e49321cbc00710810e4e0038db8871f001c7c24381800e381a1bdc00720310dd60038fd286e3001c80e4357800e38021aac0071c050d3e0038e508693001c8834347800e444a1a2c0071a8d0d0e003905c867f001c84c433b800e3d1219cc007221d0cbe0039014864b001c886431b800e4442189c00722310c3e0038d4e8617001c88f4309800e382a180c00722510bf60038f4c85f3001c80d42f7800e3152179c0071fb50bae0038f9485d3001c6d142e5800e3f3a159c00705650b760038ed685a7001c68842cf800e3f02156c00705590b160038e6e8587001c61542bf800e30b20d5c0070355))))) (q (q (q (ReplayFast.packedGroup 6 0x27c03d80af10aa0ad4093d673090d028626694af05ce0aac35486a52f59027e03d805d22f200540048151034101ee0978777004500e602885db0416479a01bc0c9076e3964011827905ba00e406081e704ea104c01686a90a120a54124803701e216dc98a879d0f4647143b38805056e03d43e082fd0cfa0aeca55972722e100de06483b704f2008c01c827508261aa428480cf03ce030472c82dd25a60cec03d845108d6117c01b82bf05861bec37a8407001e0284290813d023d01ee354958f0ff500e606483b704f20afc16180230072027c03d81ed020e25fc0d7407b8d4600e403d9588813f049c06494890022027c11b808926fd049e06494890676396416e80f10b6e0edc13c821d08a2049c01b81c50f462014a5582fd0c4a1a4c1259769080d092e34982bf058603240cf824b0e7e563c1eb951f232d092e0d793531311049e1db88fb0449032609382b1044a03245e180a481930ac40648c1e844b139406d41eb8686130412541e79cb20e2438381e703d609b410f829c83d7089410c82d283cf079c167821b03d5049e095812701920ac428386ab0d5e037c003972b0ef1107e30985ff0e0a1bd4227888480f7170c03d8539294a138c007815b00a90ede19082a0843b0b7410e80f0846f06bc19d845301e1061614d82a308a60cfa03cc18500f10736187831b08ae0c2a0bec27b065e115c1bd40e98186073406488031106222c08e80e90a5e2184158823727de05f406d4237876e4de411b8006876f13ac2bb849d055a0edc1d9819f260907360e682b087eb134c00841f783ee0c843268d8f0256049c23a801107ea107c22a8f5c883f07dc1908d8f02563d921fac1f70642363c0938d0283ef0a646c7419387ea3a1c9a580ed09d64e8a045d4c32a12064a011c02313225d344a689ad03ee022c292841f00464f3c4c8408b8116258222dc2b52b220aaa1c3c0390341008e011894d083e0e34054826f0dfe050c4d64023804607de04489ae804726b494981452422008a045c41f090a05e424283e3028a022c975894d070e0cb44a489ac82f306a42a883f308b605e421681f6890b022c242894d0112480c4d683cd2d060dfc92e89b6890b5d34045d247011626542429779132d12160cb92470116146424292eb129912165a98485132a4034965408ba48e1214432808904c6279cb80894d01160f340a29481132d14661eb80a88a2f111400845158a6200420e1c1cf0012004c02f81c2807b00f4ab194fa81471ae43ca82e6806b00d4051408b806a022a288c0350b15143e01a9660891b00d4246450b806a1522284c03511c9141e01a85d48a0b00d4b4b4501806a1eba27dc03519050eb601a83ac89f300d455d4321806a0c82194c035065113d601a8b7289b700d455a44af806a2daa253c03514cd129601a8b3c892f00d45b84489806a2dba242c0351319107e01a899a883700d455b4405806a2df21fec03515710fde01a8abe87db00d450243e5806a274a1ebc0350ebd0f3e01a8b10879300d454d43c5806a2c5a1e1c03516310eee01a8a6c877300d4537434b806a0fda19ec035170d0cd601a8b84822f464415540b9866a0b0c8c882bf010e069c08b80872322023c0d58049034e04fc05c800f22c2235c01291e109a6020436040b9a322069c04381ab260e02e416182bf077222b208bc3b9022e02e219ac0870e2e06a2162c0a906760a3435186a901e210bc0d741438da6039a047c0e705ba0d2c1624087866a0cf419a83c3010e24fc47687790171021e1e1819f07920f0c0cf83bb066a003c1e280b9104e02ac1e78143011e198c0438110828700d40d7854f0172209c25280ab033e159c2a8898b133a02a406481270e0e1d7c384975d091e4dac28e83b302850f3e2b3854f0256023c5a743c5847e33da1e1c335034201c4056864511c620b47de88d5047e5eec9fa937310010eee19a83bb0786126c2b48593102601c408e844a878700d41dd8335015a02e408e88132dda0efe49f808e87770cd419ed7130d5602a219ac33501df0294077803e866b069424283339786029a17bc09100210bc62a581aa85c700d41908286800f001c165c4750021025604a8010857b557c15a407989021aa4003401f85ce0aac2e786468023004400f82bd171a0b2c2928b9480230f0c15e801f171a00441659601102a1f7403c8a7d16460b8c61892cb16965bf450a407987860af400f8b8d0ac6004416583ba803f065c03c40118596007c03c8011032e29f2008c079032e004415e82f105962c8a178c3c307aa0e34178407980f22e3a008c03505960bdc008970114290bde00f8079171a0bdc50d8b2114f62e4c29d83c322d220543ee852507aa01e494983fd123e4f3c0a28ac50836269a17bc19707862e3400f82cb14fa28545ca852525264f3c0a292111695007e03c82cb0786007c1e683f307de2e645a59361171a0dfc92e8b9485e30f0cb028b8c803f0b2c90183bf04c62e3400f8721142a182c40585fb03b22e520a9c0c71005007e90180790596007c50a874b1435007e1e183bf04c62e3429682f1003e06fc1e2814502a615fc1c6928685e30efc13182f107862e34165833305ee26a2199c3c3077e098c5c682f100f21d2c4d382f785de4b2a178c07905962c8c3a58b2080f301e458e41f79006033c0d04079878607dc15e8b8d0a5a) (ReplayFast.packedGroup 6 0xf6a03ec007022e00e6b898039006e01f404884d30022067421e8078812304cc3ca86bc80fb00e401b86a900f900e6315803711ba04cc35288e8806f008c01f877711ba01da019c089143500b601181bb03960674081844b038d001601b8005005a1acc26980c901220952016c0370d521a743598033014a0b7407a827507a603c40168038806700dc01984cf0123004421e808d84ea03c422b833a806700dc35980050d52059434e86732be200cc228808d01ea0f4c83680f080b709cc02d408d84da09ec15282330b6209cc0464033802210f426c817d039a120c30f840b006609b411982c12bee1f4413987b480671974a1c82c90469001601b86a90d3a1acc15a8091000a008c13a827902120a32002c67301f6134c21e801102fa0734051826d05260d1401980048147014405182a312660cfa051c2c1237e528204ec35512660e02048c0370d521acc01f407d82662374051403780fa00dc09c80070192095421e88f30561016e2d8887e806f001c9bc807d0046041421093610ce6095401b86b900b609540118421006e0ab4318810502ca001c022890701220a045cd813081230244087829705520a0c2ed8bba81230a8c14f829b2f720a7203ec69f0d5601f4048832102ca02cc22880d701220c840118165021a03d4085809d06120a640ca409d821602740fb8375070200b42de82890f3a223c123409daf720272086c3210ce60a5c18982a90b6227d440f881d04a61e7c17188d1082d03fe0ef81cb042e076a059c0b30872001a059c007008a10640114091800e02e4188408186fa00840408091000e02cc190919104ad02ce01093610102024405486ab02ca1a7c3398311016604640d740b38166035e1528807061d02ce05982f9052e0dec4fa810d103a0e4c3cf829911a20e3a059c0f1004624e440d881d238a1e7c40c88d1013a10c41718282813b10642d88299051206543d982ea81230204010867309561acc35686a103be072c0ed8165060201442ed85b101220c4404d89f5103e206c12091c5296608541a881b90766072204dc0b9090102462ed81cb0ce60c840488bbb082d02461438299048209840f1408180420c5c18e80810d6604ac35684d301960044326848081030c7418b80fb004219cc003864d00fa077c0e581db03c20bcc22c85b7005a272a03ec31d062e001c32680fb0ce6032434f86ab0566108c1fd807d102606842c993f280fb05940c885b100c2127c22c84110052272a030c27b061e0a04b9a81f080431abc054401981020684030803b084e02a403e83d1004200641eb85750dbe02740a880b3027a118c389401980fa02040d08061007600644718151056a04fc0d84019812202a43a78061034201f4010809b010200ec213842b25fa054430984d3027a04fc07f82b5079621f434984430d9a4c7c1d781a1027e4fec0a284870c860f3418680190236035c36d81270cb62a940a389ce824f275c1b98ad081af277456d80d715ad046e1fb83c90cb6106a07fd61d0f52213c389409181521d3c03081a100fa00841e8809b038a020401d81ab02a2152c00a813d25fa15ec3098667026a47240938d0d0cde09a4b0e87a90d721c4c96e867080fb026c05481c50342018401d842b00fa0534090802501220af447182668123018404d80910152020421381a107ae1b7c0598801030213b4ba982b48167587415a85cb08b5026e05481c50342018401d8427004602cc0a6817f030e040408d812f07ae15d40d5854d013603fa097c0a90e9e046c03081a1010202cc0c3817f038a00ec21581ab0a9615342d0809b0a425cdc2318267088a1fcc98481590d71046e03081a1010202cc0a686e30dba0cdc1f540b3ad9e068204fc13501fe008a040c0610952068401d81c509e60f44371802103de491c0598081013e0484057813d25ea52b2059c2f1130d027e25483d1034204d4230846f01661dbc0d54061884e10ac0d0807b00c215dc0d5854d013e0714057812f09e605340a781892406215407683b32d36049c1f186dd0dc21bdc134965308fa05ac08d802282d703ec0b584dd09ce38720b5c44302f504be9238061813e04bc2b9807b034205ac0e280af035601842a684f30a164fec1b2836325ea3ab418a852100221db407d95bd0e161c246b08d251ee6342477c8f630cfa24ca0b5c07b038a02bc09785730342018427983d1090e0d7437193fb1d5a0c542908709015104be04f807b0342071405780f927f6018603d81a1029a053c0e2812100c206ac2a581990b66140424340a18d520f5a04fc1c50142027a093c06911ba0ad2050c3b307d5027e03d842b0342071405780a1056a027c42a81268143071421380a1034204bc004862b219a563cab986472ea64a7cb7a83d70dbe1c4c2868395261e456a097c1c500f602bc21581a1013e009409f8486817f123c1eb40a1814201ec21581a1038a02bc0978855017e13dc24d961d03ca59cc0b5412f8012017c02e819b22f213da05fc07b038a02bc050842b0342215427b96fb1d5a0ad403d8139099a10243549497017d028603d842b034223040118139013e04bc05080e5093602a435482b4825f07140978181056a18acba941c587d2126c155412f884e2304011842b013e04e425583c100f606840a280af10aa04bc866800d09f20f941fe86d315f24c82097c1a10856)) (q (ReplayFast.packedGroup 6 0x3ee01880838106125a04cc0fb013104c607d94b8825f03ecbdb409781f6025a096c0fb09b903ce07d80f2825703ec19440238272008a072c0e5004504a61fa80228127024c011412785ee008a092c2b10045048e2658022823b0494011411b825a008a08cc1290045045e17f80228187030c01140318062008a016c02d004500f6118803c80b71a0c02d4111844a01da087c22f0d21043622884368217114421c401188f20042084c4710021041623980108207131400840ff88ce0042074c46900210396263801081c3118400840d788ba0042068c6170021033630980108127024c00840cb886a0042064c4650021021604280108173112400840b3888e0042056c5370021028e007887a8107028cb808ba91506020c50d860317522a0cb8583d51661020e04180a88147028c05685190112286c2b296b503b21b4c0aa87fd152a211490240a3867a0ee405685190af203340448a1b03b2028c3fc40ad892e14645478bb30112286c495892d10bd028eaa283c2814310cc12e83f122b501f603e8d54813b0ddc220822302e5026e30c8010812300442688022810f133c008408381a2227404180231752247c594408381060e140a186ff04dd020e29d838b06fe2d4c44a8acc80ff0d7caef40798df601e203ed14508ae44da03ac4b3091101462618010806301440cb803080a30c0c018c0e9010e00b40d08075006100d60ba83ec806303a4043802d00a20d4c0d0842b10b600c40a28427056a18e41c28a110da61c9c38d84f4806300c409b8086806303a4213807d0136014409c809300620f5c0484031813603a421581a100fa04e401d80e5026a027492382ab056a00d41e680e100a201fc09f91a30126216c0d5855f0a9a109c054842b0ce60ad400893330076051420f869301421bfc11d81850146020c01882c1015a5a2c4f74031861200c418540ad965e3c5c59b40a385ca0dd4174842f05050286aa5859d0425027607480750341026e016808781d2021a048c99d1ed501f6074807d0022134c043c4270a3102060a38b5280fb03a40d0842708a2135c0168075005a03a403e81a108a21db421382b508120284240407d81d2068401d81230ec101d607484ef077a216c0d593f50a9a109c8d180fb008e4de4b3987570ec20f8c1b4955505220594054828d04f20cec1eb841f0ef608dc091808c80e704fc3c68713233e4f9a038ced119e6040c716406197860892028c0e90031013e29c8010809708ec9e4400d801a0c647d687d31a2900de7b38f690cf23c6201acbc311f100b618b802d0d5600d40388317063a23fc18b8035005a1aac0564035805a0c74064402f83f60d841b58394805b00b401784d5062d00be0168317063a044447f80ca805b00b418b8bc3010e06aa016c31d081a0c5c311813b00e500a63bf81a080435e5c008401d84f209d411480f0800b00dc016801d0042396c003812b064600b4010801d006e396c003812b000a0c82010c02d003a008441380290d36037c2e18910805300b400e8021006e001c09586a106450086016801d006e0084003812b00522f0c19183bf0ef10086016802f00420c8a017c02d003a04740958029006a080c11c8bc302ca00bc030830f0cee0a02017c029005a007409580350ef218745e181650472080c08e803705fa00bc192834f065e19dc9304035819202a2017c165023a04ac0d784c103d900a60178029005a0c8c01497c1003900be16e801d005a059420a8277048200bc095831e805f059413b802d006e00742518241000e094c35781eb023a0c8a00ec01d005e5c4a00ec01d015900be00e802d005200bc35980ca805f0074014802d006e001c35780ca805300dc017802c803b00dc016801d005200be35686a7000d00a601b802d009600a446a8006805312ac01682df03aa007431c8029050a1edc417827501020e4c028803706aa00bc07d812504be013c1c0809d08ae085c03a876b238a529c3454029805a09d4040801d005200d401b802d000e173c19180fb024a0d3c135827f051611b47188782805309d400e85cf010200dc014807d000e024423680f5058e03f43d280f0812300dc046407d803a013e01a802c8053433400ec275010200dc03e802d02ca001c04880a9011a00741aa832f06720c8c10b80510052004407d8125098e1e94278834f05a20c6c0d18348803b004419180fb024a131c02792590fd21dc400e826b04fe085cbac401da4b21fa43b896c304060072027c02f04be0e041c9804f042e3bec27882d10612068c1ab4091806e01f4003802d0d421acc0b2808104ea03fc04d834703be0c041c189f480fb00b4010807d0059020601691b701be00b41168037003a228c356800680fb090c00e4005840608b411f8243000a01f201bc037005a02e4191407d8102074a01bc0b9006e011402481a0806f10e401b8165005a4644056800f234a04ac4e280e90a0a0e14b7484030c065aea03cc6ff04ad012e191802c806f02e4b89402d81de00dc9cd802c807311dc008402d81de00dc01697c1005a03bc03c878b002100b601c80ef006e00b4b8980ee805b1aa40164039804606bc13a810f04f100de01f8039055600dc21e8037002200e4048804b1a4a028c22b80b2806f01f401b84d32e2501f603e809180720244b8940b3852609c411940a386aa09c41a140918d46) (ReplayFast.packedGroup 6 0x1d5c06381ac803715dc2a683d70dbe2214290871300365d1c19b8662813b4fccabf81a0802b55449cd81a0801b004c06880ff01d24de4101809d0026034407f80d701d203249bc80a326f2034406480e901ae03fc00a937901a203a407f8bc7001a080c00980d7019200cc18280d9020d005610180150d6600345e38107177e03666408c4904462f1200ac20300290336ba383d112f5027641080cd0139028e101812b0d660056110840f020e33344b48bd28027034407280ff01d203249bc8031024a0684024871701b2004c08b82ab292e01ea009c12501c6467c0d081f900260054051815081c7038c0d5410786ce567206cc0d1024a068407f80d701d24de4083811d021e0acc06c81d12a56099c42a40d981a203fc9bc80e9022204940d08717020e045c06480d882234de406880e901fe049408381a10e2e012409480d701920f5c27d86df0e2606ac2a697470a41043e09295510341041e12a801881a3034409281a101b7012408540d181b6041c068410da0ea0d2a068d37901a2043422182b4820f036c3599379021a1744085804909f904162078a371805036e06d812e81eb2ff45e980fd180103be7108e5d01fa356206fc567024a06aa06dc56703560346022810a818714048fb40bf8cea0bf205dc1f508fa0e5c1b584008137025404d83a309d2200438b818c809718b42f385ac805b00b401940478d6600ca021c243025500a60e080c303a221a413180bb037e059c0b4813d0a3a14349018031024213bc21d8487005211fc0248047073e4f942ce8201017e5dc4021804b284600648eb850f04a9012e15a83f9062213ca021c59d0b2a1474286804b23fe116c2508043025502fe27780d1006602fc24c8105097a06ba068c43b01a20ad400c86a304a9034634f93ae818706fc0b483aa817706fc0b3813d240600c40e080f30016054203ec6ef00f902ae9fd93f501e502961eb80ad0e79027e25b842881270c440ee82b480fb1bdc1ca407187e61d041f893fd0a4101a601d809880cb19cc09540618136208a00ec01d04f1016e0af815b023d01662f48658809700cc01c84bd025e01f2021c12f013500f605886b7006500de047813f034d008e0498022804b1c5c0d0401d803a06945e188dd013d0076012801d007e037c0558651006e04dc0688032804b007401e80db014a18acb8985230c1a009201ec0ef290e173c03b804326a208dc4508004804b173411b401d804a007401e804b05de2a7a025c01d09b500f600c803d0249009600c8e5902ca007400c80250096049444f864d046d012e0d78685097612c40198acb09922b1a012c0250095014e2b385150b09012e0c080f0804b006472c85ef026e0094025812501861944088404b803239642f7813700960444480879505f606bc07a805303d9012e1478248804b006472c85ef026e09cc0128125035e03d4083949903d90096310805a803b0074101804b02220ffc01280610406051a01bc03729963c7c3428f74804b00740258025055a530c0344025840602ec72c8025003a1c1c032402580b200940388eec81770074034804b29860aaa034c203004a062c0a38cf900d200cc182813880d3080c012801d0176043c0c5924500d1043e101804b0222007408786a307fd04e602582e704060444092410f804a58c4a61801c8177080c0258111003a1a941ff406999aa33e4ba1802280c30184104820f1da1018601287ab1dd5012e025801d00c201a4383807180b2476c76a406980960196012963080c3012c0129631003a012c02c80250e0e3bb202cc02500b23bac10c8ecc80b308341038ed08097007410180bb0031009600e805904060074012804b248a01ea02cc5e50406531a012c01d0bca080c0128ed100b23c4410f94c719f101660128c21184600742f2820329ba07f438580648097570c00e402584060064012803d80c20292012c0250406006400e96f10bca0494a6380710436086467e4025840600742f296eb004a007411e820300325bc42f281cf057211ec2e180a5024a01c410d8274804b080c637801d840600f413c801d071204ec3e6804b021e094402c81cf055a0ad4055802509d60eb4a5a8138809701a400e838904f204ec3e6803d0096007413c813b0f9a043c12c413b8422081476f406980d20a540ac406986660076034813b029200f400e8159051e012c12c415984060062034c20300d104ee09d82788293080c00c8203007a09e402191cd0b2205240b18159045233d20b1c5950b22075a0accef1041e340a0a4c279007a080c195813b81ea08440784139856a052409b410f807a080c1ad810f298a0e2201ec13b02723c6c788822b007a33e20a3ce59003104ee09d853d1e760844776413b9e360f9c788403d807a53b209bc3df026d04e6137822701e104de35c8032826b145c072810481c3038429040818a2a0202066c6b30255020e01980cd0105048e2b3853302461612099c04f024e063a084c1970065024690183cd0f79020e0818517021102060488584802302b428b80108067020401985188103020c1f9808082274d7444d40fb8022548408240818106480c50d80331752125c0bc9233028a0202019c033245e044c04189e70ace03ec0b783d107624fec9fa816313ce109c02087610a664c6c03380f28227279c2b3816f076204fc37786f70225))) (q (q (ReplayFast.packedGroup 6 0x4f44001405fa356000a02ad49b0005014e1838002809b195c0014047897e000a009c013000500fe25e8002806712e4001402d8966000a006c00d000500961328002802b000c25e80ad000612fc25e84ab00a61224183809f0a2e0e1405480151432050c13c80650df6025404d8038802b000c25f84bd0956014c24483850a520e340a580151502491c59387ed16a1005600184bf097a12ac0298489071a3dec5934003802a0094026802d02de0314012804d005a101400a81d90ff203dc1e29247004a013400a8003077604240aa93a9066900960128015000600cc3058809102a494c3ee934f2ef6042420e40338212009400a93bd002a01340018b2f074a2ec2012c0dd004a00b408483850dc600541c68003009a14a46b496df2d6a052c369806d15b605541a6839915260cb4978402d8e760052012c025002a01345ac81092dbe2d72012c0150006182c965880b05de17ec0ec8b08803713ac08f4015803600547e58384803b05749cb8112802b005408484f4802b042400a801d001e05749bb801b012202a41be85f122f2017c0a7814d020206bc02a8025008e0b9a00ec1091439006e00d804d1431006e0168385003600cc00e83a30736137c556401d802a00cc29d9203079a0cc4909401b802a0424026920302ba080c1c5801b17621b4c1f78ae525e609f40ed86ff06e1006e00a801b009a480c1e6838516a250ecb47401b809a49b426f8b2e802b006c01f801502122a1400a8003003a4b347e58a52802b0074001891f00ee0f6491d96831f961b3400a8b0880ef0424001891f1655017e00184bb096a0e145d080830da624a200ac1610a760b841cd801501160fe201fc04d150200740198003009a3fa45934033821201345d5401d803a00b60268488803b0f3c2538003070a45a408488092a8a13d200dc3ed009a28640018109143a270c1ec850313dd000e0168003003a0492001c02d007e006400a80a904f20a34078803326f20cec02f842f02ca06bc001801b0c3e0bf200ec0050232007201fc03f00ee521c053402380460062027c517009e04cc093814f01f5020e0568082810f15c42ba800c80fb02e401c40438ce6010a038c673025d01ae33994be80c719cc09840618ce604b200fc673003d00ce0ff803280bf0b14019405d8ce606da026d36100650116339927a807b19cc795402f8ce61fd2014c6732ae5009e3399576804b1aa4019401b8d3a00ca00ac6150065004e339866a801b19cc1eb400980ae0262000c0010ace00249cd81aa801300241e880d10002021c064803300a203fc00585670b0e0c9c2b8866d0aa65742005c0f1017e0592004c08900030004abf85990012016c2ca802501a203fc07480c926f20b840c7915b034d00269bc802500020114047803702a100060139379002a0ad4005800d0026034407f80d701d203242c8801b0ce6040c00486a106221acc01794b1020a00f427080f5000207f48fa810703f6018c1b69398803716540d580d100264de400a82b50256032c15980d701d215342a881a1003600a4243813f084a07cc8ad4029a6f2005415980250051006e0688013025a15cc012800b01fe03a40649379015e456402f91f704ae251c00d40298766006a013d3f3034100962e8957f0049006e0048013003604ac00580d101fe035c07480c926f2009ca5884930ae600a4abf80c70512164c8ac805f00ba095c12c81b309161d14086402981a2002c009801501924de424382b3015e4564a5885730356153406140278012004c09685730012004c00d812b01a2035c0649379004e165c1eb86df074201840d083d127f601c2013c0d101ae55fc144825d04b2156c3a385c08037002400580150026034407f80d701d24de415a812d2afe031c3318033033e006c249849922b201ac058805d0149006e0198e3d07ae0e8441a88c88013002c00980d101d24de408180092962174406086b30b2d002e06880ff01ae03249bc801b001216542e880cb0016009c014402f8d66077a014c5770cc60e542cb974700fa30e42904027809a00a41f7915a8017034400d8009019617442c88015001a004c07493790016009c15a80930d6647243398ee71b2e3de49cf8ef8804f4de40688015003600242e880cb0b3200bc0a98027034d00be9bc80d101d2004c0068015003600242e880cb001602dc06984ab05be0c4408a8787101e59fc565400b8b32002c0638882804f0ecc156400b8b2219cc15a80930d421acc01e84e1000207f401781c28003002c6e08e291ace0b54000400ba73e49fc818400981a2040c3398015001a004c07f80e926f255fc21f82b50012002c01386a106221acc07980ef007a4c543d1880528c602742db85f70bb2455204ec5b10bee27d42eb81fd2061006e009812d0036027201ece411a2e03f46d8401b81a21664065801b0a2613ac07681bc8037006c06880cb0ba203a400a801301fe035c0649379007a028c915927a81474de406880c901d2035c07f8013002a006c2e880cb007a16647a18882807b16642ca849901da03ac01e88850256028c27e915b0b2d028e06c825706de0db405140d986be0d94051c0292609006e06880ff01ae03249bc809d0b2a16642e880cb003615dc37181690a424f5c2a6819307ad006e2bb801b074e03641fc86f70146148206cc4eb2cce054417640a3ae8e) (ReplayFast.packedGroup 5 0x184021851700ae148400d81a1023e033c0a08097048a198a00dc03b2e8d006600180890a761c1c038801a8027001c01280a90006003c09281a108761c1c384801307460064256811d029e053409284a901120004166804100fa11340354013815200940038709024a0684018803907a24fd49fd801300320e649fe803700f6019c07c40138152009400380010e0e1c2406f800d024a06849fd83d1000600e408b811b09e657b41f886cb03560114243863100fe004c24a8058800f009401a8125034202a400187070e124c6c00680070046036c11b4023804a04940d080230092045cba3815109e6033409f8517005d001e09281a10952053c0038c71087e042c01e8082806b00540d74005806a122401c80a9006a00343838005002200fa00dc0610086145c04281830952006c290403f808e0fb41708385094a4bac253951b079d0046023839d2641001601880a9006a1c1c1be803f0912129c1c286d3257a0fb40938005024a012c0008031094e122436992bd036a0fb4989812700ea0044257404b8062129c1c286d3257a06d41f69313024e12ac165403f806a00fc2af8489070a00cc2959313101606d49148091024900dea018245006d010642a8267016900fe1c2848900660e4498940358112159cb8080350062048c04084f507da129c257871b02aa024c2528399013a136a01ac089006a00fc21389e726360104028804a807f02241f6837d094e055490c8384806b0f3c04483ed2e0213d4007804d007e129c13183cd22ee21442fd8034807f01bc01f808a8013015c0048069070d0126024803b0595012e0558760808b0ea4245835922b500e637f80a8802704d401c80b30025010e0388086807b004402e402b804a037c0158053055d00ae2b3802b0e4201e412e402b81be01942b3802b008600f400582a1035500f60078045007a159c0d48399091901162b38427064e5dac067816d110500f601e8045001e109c14c804b0bd602ec1a584008097011402583dd2cb21fba025c0c7019e00f402a8045001e159c0448571091a0b5c1e8976b0096124405e8379076a223203cc2890355010e14484268057010c1268239049e01e42b3808900560e5203cc079245d021e03080010a2e0082001c0870005002e00580028087010c001407180e2000a035c06b0005018e031800280c30184001406580ca000a00fc01f000501d603a8002813f285c001409d82e2000a02ec05d0005026e16d800281330b640014093a6be000a048d6790005023e5928002808b0114001403d807a000a045d3ad0005020e1e38002805f00bc00140298052000a013c027000501de464800280db)) (q (ReplayFast.packedGroup 4 0x3491989fd186227ba001c025000604940d08145000e00141f6851101be000c01884a72a8e1222002c005028a000c044814f09120e1498984ab006602b409383e101f5001e001800707da02240b08489070a009409281a1028a4c4c2558033005a013c25740078006002401280de8007000c00584a70112491c25285110006002c25389e7028a005c13183cd000e13d404483ed02ae4df4429878f02ee14a41c2400b800e13d4001808907da05541e793a922ea017a003d7010007000c006800b094e4bac00383ec8017002c25284890ac6023c1e7400b8912011c001800d0dbe001400483ed0e46129cb3f88090f7657b41f883cf0ca610ccad880d504b607a404c40098e761222003c0110911000e244804709fe160c2fe8489008e160c4049253000e129400184a72ee213d4b6083ce800f12248de84f502ea0fb4b7e84a701360f3a001c09f079d000605486f701521c2400780a9004a001c009801907a2000c01c87070046279c000800900360382000c00f0152001401280070026006438380390006008cb8089e70002002c04680208017000400580cf084d002e2b383d100a600e40d58151027e00ac013805101663cdc00580e7018201dc1a082a70539002e2b3800b0355009e02980631a4a1254005c0270015008e1e8800f00e2) (q (ReplayFast.packedGroup 3 0x1c00289e7143100260018007000a2864b808a1d001224744e14009800e001450c9701143a220413189e7079a0514b478384800f001c0018089004a014c1c28015028602a413c81af0df6019403880950085001e0028089070a000c0128031024a2a040d08145000216e45d586df0aea04940d0814f029a14ec00784ef035615342d0842d04ce0fc424580a123d601cc2d18029003e0acc08b8180800b0094002812505ea0682002c005000e270c001891f13dd001e01283850ac601b440585fb00024d3400781a100b6499a002c579008e06bc030800502ba00740009266800b000c2b1806d102a1f742bc80530152) (ReplayFast.packedGroup 0 0x3000a0e34000826e800b00140048384800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30093 : (runProg 6 (evenMask 217) (s30093,get4 s30093 0) p30093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h38 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,Z7508,(R u1 Z3 1)⟩,⟨(R Z988 u87 87),Z4997,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6166 u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2660,(R Z7001 u30 30),Z2660,Z2660⟩⟩,⟨⟨Z174,(R (R Z4090 u38 38) u102 102),(R Z7634 u30 30),Z174⟩,⟨Z1114,(R (R Z5287 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z1939 u102 102),Z6474,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2852,Z7192,Z2852,Z2852⟩⟩,⟨⟨Z357,(R Z4600 u106 106),Z7764,Z357⟩,⟨Z1218,Z5505,Z1218,Z1218⟩,⟨(R u43 Z2224 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3093 124),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z594,(R Z4816 u87 87),Z594,Z594⟩,⟨(R u26 Z1415 26),(R Z5778 u106 106),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6920 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3390,Z7399,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7543,(R u65 Z31 65)⟩,⟨Z1004,Z5041,Z1004,Z1004⟩,⟨(R Z1675 u80 80),(R (R Z6246 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2688 49),(R Z7030 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z193,Z4236,(R Z7658 u30 30),Z193⟩,⟨Z1137,(R Z5333 u87 87),Z1137,Z1137⟩,⟨Z2043,Z6542,Z2043,Z2043⟩,⟨Z2876,(R Z7237 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z385,Z4659,(R (R Z7790 u30 30) u64 64),Z385⟩,⟨(R Z1248 u87 87),(R Z5555 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2241 107),(R Z6805 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7341 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u78 Z716 78),Z4864,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u124 Z1458 124),(R (R Z5822 u38 38) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2514 113),Z6936,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,Z7421,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7576,(R u65 Z66 65)⟩,⟨Z1027,Z5210,Z1027,Z1027⟩,⟨Z1784,(R (R Z6288 u16 16) u80 80),Z1784,Z1784⟩,⟨(R Z2757 u38 38),(R Z7081 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4353,(R Z7684 u64 64),(R (R Z273 u14 14) u38 38)⟩,⟨Z1155,(R (R Z5382 u38 38) u102 102),Z1155,Z1155⟩,⟨(R Z2072 u38 38),(R Z6626 u64 64),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2916,Z7283,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z446 65),Z4734,Z7833,(R u65 Z446 65)⟩,⟨(R u26 Z1316 26),Z5667,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2301 45),Z6844,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3244,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4928,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5972,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u49 Z2532 49),(R Z6958 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,(R Z7444 u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3996 u87 87),(R Z7600 u30 30),(R u65 Z127 65)⟩,⟨Z1065,Z5253,Z1065,Z1065⟩,⟨Z1870,Z6330,Z1870,Z1870⟩,⟨Z2816,(R Z7171 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z328,(R Z4492 u106 106),Z7723,Z328⟩,⟨Z1202,(R Z5426 u87 87),Z1202,Z1202⟩,⟨(R Z2101 u102 102),Z6724,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7303 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4776 u38 38) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1391,Z5754,Z1391,Z1391⟩,⟨(R u45 Z2330 45),(R Z6882 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R (R Z7381 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z931 u90 90),Z4954,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1592,Z6048,Z1592,Z1592⟩,⟨(R u113 Z2603 113),Z6974,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7475,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7522 u30 30),(R u65 Z19 65)⟩,⟨Z992,Z5016,Z992,Z992⟩,⟨Z1653,Z6178,Z1653,Z1653⟩,⟨(R u124 Z2665 124),(R Z7005 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z179,Z4118,(R Z7643 u30 30),Z179⟩,⟨Z1124,Z5294,Z1124,Z1124⟩,⟨Z2018,Z6486,Z2018,Z2018⟩,⟨(R Z2862 u64 64),(R Z7201 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z365,(R (R Z4624 u38 38) u102 102),(R Z7771 u30 30),Z365⟩,⟨Z1224,(R (R Z5526 u87 87) u106 106),Z1224,Z1224⟩,⟨(R u107 Z2228 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3097 124),(R (R Z7329 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z607,(R Z4822 u87 87),Z607,Z607⟩,⟨Z1421,(R (R Z5789 u38 38) u102 102),Z1421,Z1421⟩,⟨(R Z2485 u80 80),(R (R Z6924 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3399,Z7406,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,Z7555,(R u1 Z36 1)⟩,⟨Z1008,Z5047,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6256 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7035 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4252,(R Z7666 u64 64),(R u65 Z221 65)⟩,⟨Z1141,(R Z5339 u87 87),Z1141,Z1141⟩,⟨Z2048,Z6562,Z2048,Z2048⟩,⟨Z2880,Z7246,Z2880,Z2880⟩⟩,⟨⟨Z392,(R Z4676 u106 106),(R (R Z7795 u30 30) u64 64),Z392⟩,⟨(R Z1252 u87 87),(R (R (R Z5562 u38 38) u87 87) u102 102),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2246 43),Z6811,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R Z7345 u16 16) u80 80),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4875,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5828 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z6941,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,(R Z7425 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,Z7584,(R u65 Z70 65)⟩,⟨Z1031,Z5221,Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z6302,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2782 u126 126),(R Z7098 u30 30),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4388 u87 87),Z7691,(R u78 Z284 78)⟩,⟨Z1161,(R (R (R Z5391 u38 38) u102 102) u106 106),Z1161,Z1161⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨(R u113 Z2937 113),(R Z7289 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z463,Z4741,(R Z7841 u64 64),Z463⟩,⟨(R u26 Z1323 26),Z5675,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2311 45),(R Z6850 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3258,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4932,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5986,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u113 Z2552 113),(R Z6962 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z7449,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z7608,Z141⟩,⟨(R u93 Z1077 93),Z5270,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1876,Z6344,Z1876,Z1876⟩,⟨(R Z2835 u87 87),(R (R Z7176 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z335,Z4512,(R Z7732 u64 64),Z335⟩,⟨Z1206,(R (R Z5465 u38 38) u102 102),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6732 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7307 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4785 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1395,Z5760,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6901 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3339,(R (R Z7385 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4965,Z936,Z936⟩,⟨Z1604,Z6064,Z1604,Z1604⟩,⟨(R u113 Z2613 113),Z6980,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,Z7483,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7530 u64 64),(R u65 Z23 65)⟩,⟨Z996,Z5024,Z996,Z996⟩,⟨Z1660,Z6206,Z1660,Z1660⟩,⟨Z2670,(R Z7015 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z185,(R Z4200 u87 87),Z7648,Z185⟩,⟨Z1128,(R Z5302 u106 106),Z1128,Z1128⟩,⟨Z2025,Z6506,Z2025,Z2025⟩,⟨Z2867,Z7217,Z2867,Z2867⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4632 u38 38) u102 102),(R Z7779 u30 30),(R Z374 u16 16)⟩,⟨Z1240,(R (R (R Z5543 u38 38) u87 87) u102 102),Z1240,Z1240⟩,⟨(R u107 Z2233 107),(R Z6784 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3101 124),(R (R Z7333 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4841 u38 38) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,(R (R Z5795 u38 38) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2506 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7412,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7565 u64 64),(R u1 Z41 1)⟩,⟨Z1018,Z5196,Z1018,Z1018⟩,⟨Z1755,(R (R Z6264 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2720 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4284 u38 38) u102 102),Z7675,(R u65 Z233 65)⟩,⟨Z1145,Z5358,Z1145,Z1145⟩,⟨Z2056,(R Z6586 u30 30),Z2056,Z2056⟩,⟨Z2885,Z7255,Z2885,Z2885⟩⟩,⟨⟨(R Z401 u80 80),(R Z4690 u106 106),(R Z7814 u64 64),(R Z401 u80 80)⟩,⟨(R u26 Z1258 26),(R (R Z5573 u87 87) u106 106),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2273 107),Z6819,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3211,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4879 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1501 93),(R Z5856 u106 106),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u49 Z2523 49),(R Z6945 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3521,Z7432,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7590,(R u1 Z91 1)⟩,⟨Z1036,(R (R (R Z5227 u38 38) u87 87) u102 102),Z1036,Z1036⟩,⟨Z1837,Z6310,Z1837,Z1837⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7138 u30 30),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4404 u87 87),(R Z7699 u30 30),(R Z296 u102 102)⟩,⟨Z1165,Z5398,Z1165,Z1165⟩,⟨Z2093,Z6690,Z2093,Z2093⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7295 u16 16) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4747,(R Z7847 u64 64),(R (R Z509 u90 90) u106 106)⟩,⟨Z1362,(R (R Z5682 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u109 Z2316 109),(R (R Z6855 u30 30) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3296 124),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4940,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,Z6014,Z1578,Z1578⟩,⟨(R u113 Z2556 113),Z6966,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R Z7455 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z4030,Z7616,Z161⟩,⟨Z1098,Z5276,Z1098,Z1098⟩,⟨Z1884,Z6384,Z1884,Z1884⟩,⟨(R Z2839 u87 87),(R (R Z7181 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z348,(R Z4568 u106 106),(R (R Z7740 u30 30) u64 64),Z348⟩,⟨Z1210,(R (R (R Z5482 u38 38) u102 102) u106 106),Z1210,Z1210⟩,⟨Z2178,(R Z6763 u64 64),Z2178,Z2178⟩,⟨(R u124 Z3080 124),(R (R Z7315 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z579,Z4794,Z579,Z579⟩,⟨Z1407,(R (R Z5764 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6906,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3359,(R (R Z7390 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z960,(R (R Z4973 u87 87) u106 106),Z960,Z960⟩,⟨(R u93 Z1611 93),Z6074,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2647,Z6990,Z2647,Z2647⟩,⟨Z3683,Z7489,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7534 u30 30),(R u65 Z27 65)⟩,⟨Z1000,(R (R Z5031 u38 38) u102 102),Z1000,Z1000⟩,⟨Z1669,(R (R Z6236 u16 16) u80 80),Z1669,Z1669⟩,⟨(R u124 Z2674 124),Z7022,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z189,(R (R Z4224 u38 38) u102 102),(R Z7653 u30 30),Z189⟩,⟨Z1133,(R Z5328 u87 87),Z1133,Z1133⟩,⟨Z2032,Z6526,Z2032,Z2032⟩,⟨Z2872,Z7227,Z2872,Z2872⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4646 u38 38) u102 102),(R Z7784 u30 30),(R Z379 u16 16)⟩,⟨Z1244,(R Z5547 u87 87),Z1244,Z1244⟩,⟨(R u107 Z2237 107),Z6794,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,(R (R Z7337 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z631 45),Z4859,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 Z1448 124),Z5813,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2510 113),Z6932,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,Z7417,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7570,(R u65 Z62 65)⟩,⟨Z1022,(R Z5202 u106 106),Z1022,Z1022⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z6274 u16 16) u80 80),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2734,(R (R Z7064 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4312,Z7679,(R (R Z269 u14 14) u38 38)⟩,⟨Z1150,(R Z5376 u106 106),Z1150,Z1150⟩,⟨Z2066,(R (R Z6598 u30 30) u64 64),Z2066,Z2066⟩,⟨Z2889,(R Z7271 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z405 u80 80),Z4706,Z7823,(R Z405 u80 80)⟩,⟨(R u26 Z1309 26),(R Z5583 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2277 107),(R Z6828 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3236 u64 64),(R (R Z7356 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z750,Z4900,Z750,Z750⟩,⟨(R u93 Z1510 93),Z5962,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2527 49),(R Z6950 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3531,Z7438,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,Z7595,(R u65 Z117 65)⟩,⟨Z1041,(R Z5234 u87 87),Z1041,Z1041⟩,⟨Z1856,Z6318,Z1856,Z1856⟩,⟨Z2797,Z7149,Z2797,Z2797⟩⟩,⟨⟨Z310,(R Z4420 u87 87),(R (R Z7704 u30 30) u64 64),Z310⟩,⟨Z1171,Z5408,Z1171,Z1171⟩,⟨(R Z2097 u102 102),Z6718,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u43 Z3016 43),(R (R Z7299 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4770 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1387,(R Z5693 u106 106),Z1387,Z1387⟩,⟨(R u109 Z2323 109),(R Z6877 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3307 124),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z906,(R Z4946 u106 106),Z906,Z906⟩,⟨Z1582,(R (R Z6038 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u49 Z2576 49),(R Z6970 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3617,(R Z7459 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z166,Z4036,Z7628,Z166⟩,⟨Z1105,Z5280,Z1105,Z1105⟩,⟨Z1888,Z6454,Z1888,Z1888⟩,⟨Z2844,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z352 u87 87),Z4576,Z7750,(R Z352 u87 87)⟩,⟨Z1214,Z5490,Z1214,Z1214⟩,⟨(R u43 Z2214 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3087 124),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z589,(R (R Z4805 u38 38) u102 102),Z589,Z589⟩,⟨Z1411,Z5770,Z1411,Z1411⟩,⟨Z2435,(R Z6916 u64 64),Z2435,Z2435⟩,⟨Z3378,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z983 u87 87),Z4992,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1625,Z6086,Z1625,Z1625⟩,⟨(R Z2652 u60 60),Z6996,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3707,Z7502,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7511 u64 64),(R u1 Z4 1)⟩,⟨Z989,Z5001,Z989,Z989⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6168 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u124 Z2662 124),(R Z7002 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z175,(R (R Z4092 u38 38) u102 102),Z7637,Z175⟩,⟨(R Z1117 u30 30),(R (R Z5288 u38 38) u102 102),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1996,Z6476,Z1996,Z1996⟩,⟨Z2853,(R Z7193 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z359,Z4604,(R Z7765 u64 64),Z359⟩,⟨Z1219,(R Z5522 u87 87),Z1219,Z1219⟩,⟨(R u43 Z2225 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3094 124),(R (R Z7325 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z599,(R Z4817 u87 87),Z599,Z599⟩,⟨(R u26 Z1416 26),Z5779,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6921 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,Z7401,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,Z7544,(R u65 Z32 65)⟩,⟨Z1005,(R Z5042 u106 106),Z1005,Z1005⟩,⟨(R Z1677 u80 80),(R (R Z6248 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2694 49),Z7031,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4238,(R (R Z7659 u30 30) u64 64),(R u1 Z195 1)⟩,⟨Z1138,(R (R Z5334 u87 87) u106 106),Z1138,Z1138⟩,⟨Z2044,Z6548,Z2044,Z2044⟩,⟨Z2877,Z7238,Z2877,Z2877⟩⟩,⟨⟨Z386,(R Z4673 u106 106),(R Z7791 u30 30),Z386⟩,⟨(R Z1249 u87 87),(R Z5558 u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2242,Z6806,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u78 Z717 78),Z4867,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u124 Z1459 124),(R (R (R Z5823 u38 38) u102 102) u106 106),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2515 113),(R Z6937 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R Z7422 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7577 u64 64),(R u65 Z67 65)⟩,⟨Z1028,(R (R Z5214 u38 38) u102 102),Z1028,Z1028⟩,⟨(R u43 Z1789 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2764,(R Z7086 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z275 78),Z4355,(R Z7686 u64 64),(R u78 Z275 78)⟩,⟨Z1158,(R Z5384 u106 106),Z1158,Z1158⟩,⟨Z2080,(R Z6628 u64 64),Z2080,Z2080⟩,⟨(R u113 Z2924 113),(R Z7286 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4736,Z7834,(R Z455 u77 77)⟩,⟨(R u26 Z1317 26),Z5671,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2306 45),(R Z6847 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3246,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4929 u38 38) u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5976,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,Z7445,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R Z7601 u30 30),(R u65 Z128 65)⟩,⟨(R Z1067 u29 29),Z5257,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1873,Z6332,Z1873,Z1873⟩,⟨Z2818,(R (R Z7173 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z330,Z4494,Z7727,Z330⟩,⟨Z1203,(R Z5427 u87 87),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6726,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7304 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4779,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1392,(R Z5755 u106 106),Z1392,Z1392⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6885 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3322,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z932,(R (R Z4958 u38 38) u102 102),Z932,Z932⟩,⟨(R u93 Z1599 93),Z6054,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2604 113),Z6975,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z7477,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7523,(R u65 Z20 65)⟩,⟨Z993,Z5020,Z993,Z993⟩,⟨Z1655,Z6186,Z1655,Z1655⟩,⟨Z2666,(R Z7006 u30 30),Z2666,Z2666⟩⟩,⟨⟨Z182,Z4120,Z7644,Z182⟩,⟨Z1125,Z5297,Z1125,Z1125⟩,⟨Z2020,Z6494,Z2020,Z2020⟩,⟨(R Z2864 u64 64),Z7211,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z366,(R (R (R Z4626 u38 38) u102 102) u106 106),(R (R Z7775 u30 30) u64 64),Z366⟩,⟨Z1226,(R Z5527 u87 87),Z1226,Z1226⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3098 124),(R (R Z7330 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z611,(R Z4825 u87 87),Z611,Z611⟩,⟨(R u26 Z1424 26),(R (R (R Z5790 u38 38) u102 102) u106 106),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R Z2486 u80 80),(R (R Z6925 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3432,Z7407,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R Z7560 u64 64),(R u1 Z37 1)⟩,⟨Z1009,Z5050,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2714 113),Z7049,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4274,Z7669,(R u65 Z226 65)⟩,⟨Z1142,Z5353,Z1142,Z1142⟩,⟨Z2049,Z6564,Z2049,Z2049⟩,⟨Z2881,(R Z7247 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z395,(R Z4677 u106 106),(R (R Z7796 u30 30) u64 64),Z395⟩,⟨Z1253,(R (R (R Z5565 u38 38) u87 87) u102 102),Z1253,Z1253⟩,⟨(R u43 Z2247 43),Z6812,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z7347 u16 16) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4876 u38 38) u102 102),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5831 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z6942,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7426,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7586,(R u65 Z71 65)⟩,⟨Z1032,(R Z5223 u87 87),Z1032,Z1032⟩,⟨(R u107 Z1827 107),Z6304,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2783 u102 102),Z7099,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z285,(R (R (R Z4392 u38 38) u87 87) u102 102),Z7693,Z285⟩,⟨Z1162,(R (R Z5392 u38 38) u102 102),Z1162,Z1162⟩,⟨Z2084,Z6678,Z2084,Z2084⟩,⟨Z2942,(R Z7292 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u26 Z475 26),Z4742,Z7843,(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),Z5679,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2313 109),(R Z6851 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4933,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1559 78),Z5990,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2553 113),Z6963,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3577,Z7451,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z146,Z4012,(R Z7611 u64 64),Z146⟩,⟨(R Z1091 u87 87),(R Z5271 u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,(R Z6346 u64 64),Z1880,Z1880⟩,⟨(R Z2836 u87 87),(R (R Z7177 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z341,Z4556,(R Z7737 u30 30),Z341⟩,⟨Z1207,(R (R Z5473 u38 38) u102 102),Z1207,Z1207⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R (R Z7308 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4787,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,(R (R Z5761 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6902,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3351,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z941,(R Z4967 u87 87),Z941,Z941⟩,⟨Z1605,(R Z6066 u30 30),Z1605,Z1605⟩,⟨(R u113 Z2614 113),(R Z6981 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3654,Z7484,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7531 u30 30),(R u65 Z24 65)⟩,⟨Z997,Z5025,Z997,Z997⟩,⟨Z1662,Z6214,Z1662,Z1662⟩,⟨(R u124 Z2671 124),Z7016,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z186,Z4206,Z7649,Z186⟩,⟨Z1129,Z5306,Z1129,Z1129⟩,⟨Z2026,Z6512,Z2026,Z2026⟩,⟨Z2868,Z7223,Z2868,Z2868⟩⟩,⟨⟨Z376,(R (R Z4633 u38 38) u102 102),(R (R Z7781 u30 30) u64 64),Z376⟩,⟨Z1241,(R Z5544 u87 87),Z1241,Z1241⟩,⟨(R u107 Z2234 107),Z6786,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3102 124),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z615,Z4842,Z615,Z615⟩,⟨Z1445,(R Z5803 u106 106),Z1445,Z1445⟩,⟨(R u113 Z2507 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,Z7413,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7567,(R u1 Z42 1)⟩,⟨Z1019,Z5198,Z1019,Z1019⟩,⟨(R Z1756 u38 38),(R (R Z6266 u16 16) u80 80),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2725 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4294,Z7676,(R u65 Z239 65)⟩,⟨Z1146,Z5362,Z1146,Z1146⟩,⟨Z2057,(R Z6588 u30 30),Z2057,Z2057⟩,⟨Z2886,(R Z7256 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z402,(R Z4692 u106 106),(R Z7816 u64 64),Z402⟩,⟨(R u93 Z1292 93),(R (R Z5576 u87 87) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6820 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z3232 u64 64),(R (R (R Z7353 u16 16) u30 30) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4882 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1503 93),(R Z5859 u106 106),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2524 49),Z6946,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z7433 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,Z7591,(R u1 Z100 1)⟩,⟨Z1037,(R (R Z5229 u87 87) u106 106),Z1037,Z1037⟩,⟨Z1849,Z6312,Z1849,Z1849⟩,⟨Z2787,(R Z7140 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4406 u87 87),(R Z7701 u30 30),Z300⟩,⟨Z1166,(R Z5403 u106 106),Z1166,Z1166⟩,⟨Z2094,Z6694,Z2094,Z2094⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7296 u16 16) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z512,Z4750,Z7849,Z512⟩,⟨Z1365,(R (R Z5683 u38 38) u102 102),Z1365,Z1365⟩,⟨(R u109 Z2319 109),Z6865,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3297 124),(R (R Z7373 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4942,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1579,(R Z6026 u64 64),Z1579,Z1579⟩,⟨(R u113 Z2557 113),Z6967,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R Z7456 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z4032,Z7618,Z162⟩,⟨Z1099,(R (R Z5277 u38 38) u102 102),Z1099,Z1099⟩,⟨Z1885,Z6386,Z1885,Z1885⟩,⟨Z2840,(R (R Z7183 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u87 87),Z4570,Z7744,(R Z349 u87 87)⟩,⟨Z1211,(R (R Z5483 u38 38) u102 102),Z1211,Z1211⟩,⟨Z2180,(R (R Z6764 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3082 124),(R (R Z7316 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4795,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1408,(R (R Z5767 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6907,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3372,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z970,(R Z4974 u87 87),Z970,Z970⟩,⟨(R u93 Z1614 93),Z6076,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2649 u60 60),(R Z6992 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3684,Z7491,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7536 u30 30),(R u65 Z28 65)⟩,⟨Z1001,(R (R Z5032 u38 38) u102 102),Z1001,Z1001⟩,⟨(R Z1672 u80 80),(R (R Z6238 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2677,Z7023,Z2677,Z2677⟩⟩,⟨⟨Z190,(R Z4230 u106 106),(R Z7654 u30 30),Z190⟩,⟨Z1134,(R Z5330 u87 87),Z1134,Z1134⟩,⟨Z2035,Z6528,Z2035,Z2035⟩,⟨Z2873,Z7228,Z2873,Z2873⟩⟩,⟨⟨Z380,(R (R Z4648 u38 38) u102 102),(R (R Z7786 u30 30) u64 64),Z380⟩,⟨Z1245,(R Z5550 u87 87),Z1245,Z1245⟩,⟨(R u107 Z2238 107),Z6796,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7338 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4860 u38 38) u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u124 Z1449 124),(R (R (R Z5817 u38 38) u102 102) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2511 113),Z6933,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z7418,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7571,(R u65 Z63 65)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨(R Z1780 u102 102),(R (R Z6278 u16 16) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u62 Z2736 62),(R (R Z7065 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4340 u38 38) u102 102),(R Z7681 u64 64),(R Z270 u38 38)⟩,⟨Z1152,Z5377,Z1152,Z1152⟩,⟨Z2067,(R (R Z6600 u30 30) u64 64),Z2067,Z2067⟩,⟨Z2890,Z7274,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z414 1),Z4708,Z7827,(R u1 Z414 1)⟩,⟨(R u26 Z1310 26),Z5663,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6835,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3237,(R (R Z7357 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z767,Z4922,Z767,Z767⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (R Z5966 u16 16) u80 80),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u49 Z2528 49),Z6953,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3536,Z7440,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R Z7596 u64 64),(R u65 Z118 65)⟩,⟨Z1042,Z5248,Z1042,Z1042⟩,⟨Z1862,Z6320,Z1862,Z1862⟩,⟨Z2807,Z7160,Z2807,Z2807⟩⟩,⟨⟨Z320,Z4476,Z7708,Z320⟩,⟨Z1172,Z5411,Z1172,Z1172⟩,⟨(R Z2098 u102 102),Z6719,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u43 Z3018 43),(R (R Z7300 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4772,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1388,(R Z5697 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6878,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3308 124),(R (R Z7377 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z921,Z4947,Z921,Z921⟩,⟨Z1589,(R (R Z6040 u16 16) u80 80),Z1589,Z1589⟩,⟨(R u49 Z2579 49),Z6971,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,(R (R Z7460 u30 30) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z167,Z4048,(R Z7629 u64 64),Z167⟩,⟨Z1107,Z5281,Z1107,Z1107⟩,⟨Z1889,(R Z6458 u30 30),Z1889,Z1889⟩,⟨Z2846,Z7189,Z2846,Z2846⟩⟩,⟨⟨Z353,Z4588,Z7757,Z353⟩,⟨Z1215,(R Z5495 u106 106),Z1215,Z1215⟩,⟨(R u43 Z2221 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3089 124),(R (R Z7320 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4809,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,Z5773,Z1412,Z1412⟩,⟨(R Z2456 u64 64),(R (R Z6917 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3380,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z984 u87 87),Z4993,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1630,Z6094,Z1630,Z1630⟩,⟨(R Z2653 u60 60),Z6997,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3708,(R Z7503 u30 30),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z7513 u30 30),(R u1 Z8 1)⟩,⟨Z990,(R (R Z5013 u38 38) u102 102),Z990,Z990⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6170 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u124 Z2663 124),(R Z7003 u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z176,Z4102,Z7639,Z176⟩,⟨(R Z1121 u30 30),(R (R Z5291 u38 38) u102 102),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨Z2856,Z7198,Z2856,Z2856⟩⟩,⟨⟨Z360,Z4608,(R Z7768 u64 64),Z360⟩,⟨Z1220,(R Z5523 u87 87),Z1220,Z1220⟩,⟨(R u107 Z2226 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3095 124),(R (R Z7327 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z605,(R (R (R Z4818 u38 38) u87 87) u102 102),Z605,Z605⟩,⟨Z1418,Z5782,Z1418,Z1418⟩,⟨(R Z2483 u80 80),(R (R Z6922 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3394,(R Z7402 u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z7548,(R u65 Z34 65)⟩,⟨Z1006,(R Z5043 u106 106),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6250 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2708 113),Z7032,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4240,Z7663,(R u1 Z200 1)⟩,⟨Z1139,(R Z5335 u87 87),Z1139,Z1139⟩,⟨Z2046,Z6550,Z2046,Z2046⟩,⟨Z2878,(R Z7239 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z389,(R Z4674 u106 106),(R Z7792 u30 30),Z389⟩,⟨(R Z1250 u87 87),(R (R (R (R Z5560 u38 38) u87 87) u102 102) u106 106),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2243 43),Z6808,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7343 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4868 u38 38) u102 102),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1460 u90 90),(R (R (R Z5824 u38 38) u102 102) u106 106),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2516 113),Z6938,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7423,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7578,(R u65 Z68 65)⟩,⟨Z1029,Z5215,Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2773,Z7087,Z2773,Z2773⟩⟩,⟨⟨Z276,(R Z4374 u87 87),(R Z7687 u64 64),Z276⟩,⟨Z1159,Z5386,Z1159,Z1159⟩,⟨Z2081,Z6638,Z2081,Z2081⟩,⟨(R u113 Z2928 113),Z7287,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R Z4737 u87 87),(R Z7836 u64 64),Z459⟩,⟨(R u26 Z1321 26),(R (R Z5672 u38 38) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2309 45),(R Z6848 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3250,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3250,Z3250⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4930,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1547 93),Z5982,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2550 113),Z6960,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3569,Z7447,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R Z7602 u30 30),(R u65 Z130 65)⟩,⟨(R Z1068 u29 29),Z5268,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1874,Z6334,Z1874,Z1874⟩,⟨Z2821,(R (R Z7174 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z331,Z4496,Z7728,Z331⟩,⟨Z1204,(R Z5430 u87 87),Z1204,Z1204⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6727,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3037 107),(R (R Z7305 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4780,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1393,Z5756,Z1393,Z1393⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6892 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3325,(R (R Z7383 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z933 u90 90),Z4959,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1601 93),Z6058,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2605 113),Z6977,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z7479,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7526,(R u65 Z21 65)⟩,⟨Z994,(R (R Z5021 u38 38) u102 102),Z994,Z994⟩,⟨Z1656,Z6194,Z1656,Z1656⟩,⟨Z2667,(R (R Z7008 u30 30) u64 64),Z2667,Z2667⟩⟩,⟨⟨Z183,Z4192,Z7646,Z183⟩,⟨Z1126,(R Z5298 u106 106),Z1126,Z1126⟩,⟨Z2021,Z6496,Z2021,Z2021⟩,⟨(R Z2865 u64 64),Z7215,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z369,(R (R (R Z4628 u38 38) u102 102) u106 106),(R Z7776 u30 30),Z369⟩,⟨Z1238,(R Z5531 u87 87),Z1238,Z1238⟩,⟨(R u107 Z2230 107),Z6781,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3099 124),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4839,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1425 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u49 Z2490 49),(R (R Z6926 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z7410 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7562,(R u1 Z38 1)⟩,⟨Z1016,Z5053,Z1016,Z1016⟩,⟨Z1731,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2718 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4276,Z7673,(R u65 Z227 65)⟩,⟨Z1143,(R (R Z5355 u38 38) u102 102),Z1143,Z1143⟩,⟨Z2054,(R Z6570 u30 30),Z2054,Z2054⟩,⟨Z2882,(R Z7248 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z398,(R Z4679 u106 106),Z7812,Z398⟩,⟨Z1254,(R Z5567 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2249 43),Z6813,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z7349 u16 16) u80 80),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4877 u38 38) u102 102) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1497 93),(R (R Z5834 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),Z6943,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,Z7429,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7588 u30 30),Z88⟩,⟨Z1033,(R Z5225 u87 87),Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z6306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7110,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4400 u87 87) u106 106),Z7695,(R u78 Z287 78)⟩,⟨Z1163,(R (R Z5393 u38 38) u102 102),Z1163,Z1163⟩,⟨Z2085,(R Z6686 u64 64),Z2085,Z2085⟩,⟨Z2946,(R (R Z7293 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4743 u38 38) u102 102),Z7844,(R u78 Z486 78)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R Z5680 u38 38) u102 102),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 Z2314 109),(R Z6852 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4936,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,Z6010,Z1572,Z1572⟩,⟨(R u113 Z2554 113),Z6964,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3578,(R Z7452 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z4016,Z7612,Z158⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨Z1881,(R Z6348 u64 64),Z1881,Z1881⟩,⟨(R Z2837 u87 87),(R (R Z7178 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z344,(R (R Z4558 u38 38) u102 102),(R Z7738 u30 30),Z344⟩,⟨Z1208,Z5477,Z1208,Z1208⟩,⟨Z2175,(R (R Z6748 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u107 Z3045 107),(R (R Z7310 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,Z4789,Z559,Z559⟩,⟨Z1401,(R (R (R Z5762 u38 38) u102 102) u106 106),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6904,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3353,(R (R Z7388 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z954,(R Z4970 u87 87),Z954,Z954⟩,⟨Z1608,Z6070,Z1608,Z1608⟩,⟨(R u113 Z2617 113),Z6982,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3660,(R Z7485 u64 64),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7532 u30 30),(R u65 Z25 65)⟩,⟨Z998,Z5028,Z998,Z998⟩,⟨Z1664,Z6218,Z1664,Z1664⟩,⟨(R u124 Z2672 124),Z7018,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z187,Z4208,Z7650,Z187⟩,⟨Z1131,Z5309,Z1131,Z1131⟩,⟨Z2028,Z6514,Z2028,Z2028⟩,⟨Z2869,Z7225,Z2869,Z2869⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4635 u38 38) u102 102),(R Z7782 u30 30),(R Z377 u16 16)⟩,⟨Z1242,(R (R Z5545 u87 87) u106 106),Z1242,Z1242⟩,⟨(R u107 Z2235 107),Z6788,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3103 124),(R (R Z7335 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4844,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1446 124),(R Z5806 u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2508 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,(R Z7414 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,Z7568,(R u1 Z44 1)⟩,⟨Z1020,Z5199,Z1020,Z1020⟩,⟨Z1773,(R (R Z6270 u16 16) u80 80),Z1773,Z1773⟩,⟨(R u113 Z2726 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4296,(R Z7677 u64 64),(R Z244 u77 77)⟩,⟨Z1147,(R (R Z5374 u38 38) u102 102),Z1147,Z1147⟩,⟨Z2058,(R Z6594 u30 30),Z2058,Z2058⟩,⟨Z2887,(R Z7263 u30 30),Z2887,Z2887⟩⟩,⟨⟨(R Z403 u80 80),Z4694,Z7819,(R Z403 u80 80)⟩,⟨(R u93 Z1293 93),(R Z5577 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2275 107),Z6824,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3234 u64 64),(R (R Z7354 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4884,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1505 93),Z5954,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u49 Z2525 49),Z6947,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3525,Z7434,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,Z7592,(R u65 Z115 65)⟩,⟨Z1038,(R Z5230 u87 87),Z1038,Z1038⟩,⟨Z1850,(R Z6314 u30 30),Z1850,Z1850⟩,⟨Z2795,(R Z7141 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z308,(R Z4408 u87 87),(R Z7702 u30 30),Z308⟩,⟨Z1167,(R Z5404 u106 106),Z1167,Z1167⟩,⟨Z2095,(R (R Z6715 u16 16) u80 80),Z2095,Z2095⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z7297 u16 16) u80 80),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4768,(R Z7850 u64 64),(R u43 Z519 43)⟩,⟨Z1383,(R (R Z5686 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u109 Z2320 109),(R Z6873 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3298,(R (R Z7374 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨Z883,(R (R Z4944 u38 38) u102 102),Z883,Z883⟩,⟨Z1580,(R Z6028 u64 64),Z1580,Z1580⟩,⟨(R u113 Z2558 113),Z6968,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R Z7457 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z4033,Z7619,Z164⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨Z1886,Z6412,Z1886,Z1886⟩,⟨Z2841,(R (R Z7184 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z350 u87 87),Z4572,Z7745,(R Z350 u87 87)⟩,⟨Z1212,(R (R Z5484 u38 38) u102 102),Z1212,Z1212⟩,⟨(R u43 Z2212 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3083 124),(R (R Z7317 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4798,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1409,(R Z5768 u106 106),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6913,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3373,(R (R Z7392 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z971,(R Z4975 u87 87),Z971,Z971⟩,⟨Z1617,Z6082,Z1617,Z1617⟩,⟨(R Z2650 u60 60),Z6993,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3688,(R Z7492 u30 30),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7537 u30 30),(R u65 Z29 65)⟩,⟨Z1002,(R (R Z5035 u38 38) u102 102),Z1002,Z1002⟩,⟨Z1673,(R (R Z6242 u16 16) u80 80),Z1673,Z1673⟩,⟨Z2681,(R Z7026 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z191,(R Z4232 u106 106),(R Z7655 u30 30),Z191⟩,⟨Z1135,(R Z5331 u87 87),Z1135,Z1135⟩,⟨Z2038,Z6538,Z2038,Z2038⟩,⟨Z2874,Z7234,Z2874,Z2874⟩⟩,⟨⟨Z382,Z4654,(R Z7787 u30 30),Z382⟩,⟨Z1246,(R (R (R Z5551 u38 38) u87 87) u102 102),Z1246,Z1246⟩,⟨(R u107 Z2239 107),(R Z6797 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),(R (R Z7339 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z714 78),Z4861,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1456,(R (R Z5818 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2512 113),Z6934,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7419,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7573,(R u65 Z64 65)⟩,⟨Z1024,Z5207,Z1024,Z1024⟩,⟨(R Z1781 u106 106),(R (R Z6280 u16 16) u80 80),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u62 Z2745 62),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4341,Z7682,(R (R Z271 u14 14) u38 38)⟩,⟨Z1153,Z5378,Z1153,Z1153⟩,⟨Z2068,Z6614,Z2068,Z2068⟩,⟨Z2891,(R Z7277 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z434 65),Z4718,Z7828,(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),(R (R Z5664 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2299 45),(R Z6839 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3238,(R (R Z7358 u16 16) u80 80),Z3238,Z3238⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4923 u87 87),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (R Z5968 u16 16) u80 80),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u49 Z2529 49),Z6954,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z7442,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3989,(R Z7598 u30 30),(R u65 Z125 65)⟩,⟨Z1045,Z5249,Z1045,Z1045⟩,⟨Z1864,Z6326,Z1864,Z1864⟩,⟨Z2810,(R Z7166 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z321,(R (R Z4482 u38 38) u102 102),(R Z7711 u64 64),Z321⟩,⟨Z1173,Z5414,Z1173,Z1173⟩,⟨(R Z2099 u102 102),Z6721,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7301 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4774,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1389,Z5701,Z1389,Z1389⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6879,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u124 Z3309 124),(R (R Z7378 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z922,Z4951,Z922,Z922⟩,⟨Z1590,Z6042,Z1590,Z1590⟩,⟨(R u49 Z2588 49),Z6972,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3619,Z7464,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,Z4054,(R Z7632 u64 64),Z172⟩,⟨Z1108,Z5284,Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R Z6460 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2847,Z7190,Z2847,Z2847⟩⟩,⟨⟨Z354,(R (R Z4590 u38 38) u102 102),Z7759,Z354⟩,⟨Z1216,(R Z5498 u106 106),Z1216,Z1216⟩,⟨(R u43 Z2222 43),(R (R Z6769 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3090 124),(R (R Z7321 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4812,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1413,(R Z5774 u106 106),Z1413,Z1413⟩,⟨(R Z2457 u16 16),(R (R Z6918 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3384,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4994 u38 38) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6098 u64 64),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2654 u60 60),Z6999,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3710,Z7504,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7518,(R u1 Z18 1)⟩,⟨Z991,(R Z5015 u106 106),Z991,Z991⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6172 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2664,(R Z7004 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z178,Z4104,Z7641,Z178⟩,⟨Z1122,Z5293,Z1122,Z1122⟩,⟨Z2017,Z6482,Z2017,Z2017⟩,⟨Z2859,Z7200,Z2859,Z2859⟩⟩,⟨⟨Z363,Z4620,(R Z7769 u30 30),Z363⟩,⟨Z1221,(R (R (R Z5524 u38 38) u87 87) u102 102),Z1221,Z1221⟩,⟨(R u107 Z2227 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3096 124),(R (R Z7328 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z606,(R Z4821 u87 87),Z606,Z606⟩,⟨Z1419,Z5785,Z1419,Z1419⟩,⟨(R Z2484 u80 80),(R (R (R Z6923 u16 16) u30 30) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3395,Z7403,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z7553,Z35⟩,⟨Z1007,(R Z5046 u106 106),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6252 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2712 113),(R Z7033 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4250,Z7664,(R u1 Z206 1)⟩,⟨Z1140,(R Z5336 u87 87),Z1140,Z1140⟩,⟨Z2047,Z6554,Z2047,Z2047⟩,⟨Z2879,Z7244,Z2879,Z2879⟩⟩,⟨⟨Z391,(R Z4675 u106 106),(R (R Z7793 u30 30) u64 64),Z391⟩,⟨(R Z1251 u87 87),(R (R (R Z5561 u38 38) u87 87) u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2244 43),(R Z6809 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4872,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5827 u38 38) u102 102) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6940,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7424,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7579 u30 30),(R u65 Z69 65)⟩,⟨Z1030,Z5218,Z1030,Z1030⟩,⟨(R u107 Z1818 107),Z6296,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7097,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4384 u87 87),(R Z7688 u30 30),(R u78 Z281 78)⟩,⟨Z1160,(R (R Z5390 u38 38) u102 102),Z1160,Z1160⟩,⟨Z2082,(R Z6652 u64 64),Z2082,Z2082⟩,⟨(R u113 Z2934 113),Z7288,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z462 26),Z4739,Z7837,(R u26 Z462 26)⟩,⟨(R u26 Z1322 26),(R Z5674 u106 106),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2310 45),(R Z6849 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3252,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4931 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5984,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u113 Z2551 113),Z6961,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,Z7448,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z4003,(R (R Z7604 u30 30) u64 64),Z139⟩,⟨(R u93 Z1076 93),(R (R Z5269 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1875,Z6342,Z1875,Z1875⟩,⟨Z2834,(R (R Z7175 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z333,Z4510,(R Z7729 u64 64),Z333⟩,⟨Z1205,(R (R Z5446 u38 38) u102 102),Z1205,Z1205⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6728,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4783,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1394,Z5757,Z1394,Z1394⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6900 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3327,(R (R Z7384 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z934 u90 90),Z4962,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1602 93),Z6062,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2612 113),Z6978,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,(R Z7482 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7527,(R u65 Z22 65)⟩,⟨Z995,(R Z5023 u106 106),Z995,Z995⟩,⟨Z1658,(R Z6198 u30 30),Z1658,Z1658⟩,⟨(R u124 Z2669 124),Z7012,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z184,(R Z4198 u87 87),Z7647,Z184⟩,⟨Z1127,(R Z5299 u106 106),Z1127,Z1127⟩,⟨Z2022,(R Z6500 u30 30),Z2022,Z2022⟩,⟨(R Z2866 u64 64),Z7216,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z372,(R (R Z4631 u38 38) u102 102),(R Z7777 u30 30),Z372⟩,⟨Z1239,(R Z5542 u87 87),Z1239,Z1239⟩,⟨(R u107 Z2232 107),Z6783,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3100 124),(R (R Z7332 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4840,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1427 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u49 Z2505 49),(R (R Z6927 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,Z7411,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R Z7563 u64 64),(R u1 Z39 1)⟩,⟨Z1017,(R Z5194 u87 87),Z1017,Z1017⟩,⟨(R Z1754 u38 38),(R (R Z6262 u16 16) u80 80),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2719 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4280,Z7674,(R u65 Z232 65)⟩,⟨Z1144,(R Z5357 u106 106),Z1144,Z1144⟩,⟨Z2055,(R Z6574 u30 30),Z2055,Z2055⟩,⟨Z2884,Z7253,Z2884,Z2884⟩⟩,⟨⟨(R Z400 u80 80),(R Z4680 u106 106),Z7813,(R Z400 u80 80)⟩,⟨(R u26 Z1257 26),(R (R Z5572 u87 87) u106 106),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2251 43),Z6815,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R Z7351 u16 16) u80 80),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4878 u38 38) u102 102),Z724,Z724⟩,⟨(R u93 Z1499 93),(R Z5853 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6944,Z2522,Z2522⟩,⟨Z3519,Z7430,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,Z7589,(R u1 Z89 1)⟩,⟨Z1034,(R Z5226 u87 87),Z1034,Z1034⟩,⟨Z1833,Z6308,Z1833,Z1833⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7117 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4402 u87 87),(R Z7696 u64 64),(R u78 Z290 78)⟩,⟨Z1164,(R (R Z5396 u38 38) u102 102),Z1164,Z1164⟩,⟨Z2092,(R Z6688 u64 64),Z2092,Z2092⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u78 Z496 78),Z4746,(R Z7845 u64 64),(R u78 Z496 78)⟩,⟨Z1360,(R (R (R Z5681 u38 38) u102 102) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6853 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3295 124),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4938 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1577,Z6012,Z1577,Z1577⟩,⟨(R u113 Z2555 113),Z6965,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3579,(R Z7454 u30 30),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4020 u38 38) u102 102),Z7614,Z159⟩,⟨Z1096,Z5273,Z1096,Z1096⟩,⟨Z1882,Z6356,Z1882,Z1882⟩,⟨(R Z2838 u87 87),(R (R (R Z7179 u16 16) u30 30) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4560 u38 38) u102 102),(R Z7739 u30 30),(R Z347 u87 87)⟩,⟨Z1209,(R (R Z5481 u38 38) u102 102),Z1209,Z1209⟩,⟨Z2176,Z6760,Z2176,Z2176⟩,⟨(R u124 Z3079 124),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z565,(R (R Z4791 u38 38) u102 102),Z565,Z565⟩,⟨Z1404,(R (R Z5763 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6905,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3357,(R (R Z7389 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z959,(R (R (R Z4971 u38 38) u87 87) u102 102),Z959,Z959⟩,⟨(R u93 Z1610 93),Z6072,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2628,Z6988,Z2628,Z2628⟩,⟨Z3680,(R Z7488 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7533 u30 30),(R u65 Z26 65)⟩,⟨Z999,(R (R (R Z5030 u38 38) u102 102) u106 106),Z999,Z999⟩,⟨Z1666,(R (R Z6234 u16 16) u80 80),Z1666,Z1666⟩,⟨Z2673,Z7020,Z2673,Z2673⟩⟩,⟨⟨Z188,Z4216,(R Z7651 u64 64),Z188⟩,⟨Z1132,(R (R Z5319 u38 38) u102 102),Z1132,Z1132⟩,⟨Z2029,Z6518,Z2029,Z2029⟩,⟨Z2870,(R Z7226 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4636 u38 38) u102 102),(R Z7783 u30 30),(R Z378 u16 16)⟩,⟨Z1243,(R Z5546 u87 87),Z1243,Z1243⟩,⟨(R u107 Z2236 107),(R Z6792 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3104 124),(R (R Z7336 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4848,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,Z5810,Z1447,Z1447⟩,⟨(R u113 Z2509 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,Z7415,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7569 u30 30),(R u1 Z45 1)⟩,⟨Z1021,Z5201,Z1021,Z1021⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z6272 u16 16) u80 80),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2731,(R (R Z7062 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z247,Z4310,Z7678,Z247⟩,⟨Z1149,Z5375,Z1149,Z1149⟩,⟨Z2059,(R Z6596 u30 30),Z2059,Z2059⟩,⟨Z2888,Z7268,Z2888,Z2888⟩⟩,⟨⟨(R Z404 u80 80),Z4696,(R Z7822 u64 64),(R Z404 u80 80)⟩,⟨(R Z1304 u90 90),(R Z5580 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6825,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3235 u64 64),(R (R Z7355 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4897,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1507 93),Z5956,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2526 49),Z6949,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7435 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7593,(R u65 Z116 65)⟩,⟨Z1039,(R Z5231 u87 87),Z1039,Z1039⟩,⟨Z1853,(R Z6316 u30 30),Z1853,Z1853⟩,⟨Z2796,(R (R Z7144 u30 30) u64 64),Z2796,Z2796⟩⟩,⟨⟨Z309,(R Z4418 u87 87),(R Z7703 u30 30),Z309⟩,⟨Z1169,(R Z5407 u106 106),Z1169,Z1169⟩,⟨(R Z2096 u102 102),Z6717,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2999,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z522 43),Z4769,(R Z7851 u64 64),(R u43 Z522 43)⟩,⟨Z1385,(R Z5687 u106 106),Z1385,Z1385⟩,⟨(R u109 Z2322 109),Z6874,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3300,(R (R Z7375 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u26 Z894 26),Z4945,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1581,Z6034,Z1581,Z1581⟩,⟨Z2575,Z6969,Z2575,Z2575⟩,⟨Z3616,(R Z7458 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z165,Z4035,Z7627,Z165⟩,⟨Z1102,(R Z5279 u106 106),Z1102,Z1102⟩,⟨Z1887,(R Z6416 u30 30),Z1887,Z1887⟩,⟨Z2843,(R (R Z7186 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z351 u87 87),Z4574,Z7746,(R Z351 u87 87)⟩,⟨Z1213,(R (R Z5487 u38 38) u102 102),Z1213,Z1213⟩,⟨(R u43 Z2213 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3085 124),(R (R Z7318 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4801,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,Z5769,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6915,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3375,(R (R Z7393 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z982,(R Z4978 u87 87),Z982,Z982⟩,⟨(R Z1623 u87 87),Z6084,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2651,Z6994,Z2651,Z2651⟩,⟨Z3691,Z7495,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R (R Z7538 u30 30) u64 64),(R u65 Z30 65)⟩,⟨Z1003,Z5038,Z1003,Z1003⟩,⟨(R Z1674 u80 80),(R (R Z6244 u16 16) u80 80),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2682 49),Z7027,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z192,Z4234,(R Z7656 u30 30),Z192⟩,⟨Z1136,(R (R (R Z5332 u38 38) u87 87) u102 102),Z1136,Z1136⟩,⟨Z2041,Z6540,Z2041,Z2041⟩,⟨Z2875,Z7236,Z2875,Z2875⟩⟩,⟨⟨Z383,Z4657,(R Z7788 u30 30),Z383⟩,⟨Z1247,(R Z5552 u87 87),Z1247,Z1247⟩,⟨(R u107 Z2240 107),Z6801,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R (R Z7340 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z715 78),Z4863,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u124 Z1457 124),(R (R Z5819 u38 38) u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2513 113),Z6935,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,Z7420,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7574,(R u65 Z65 65)⟩,⟨Z1026,(R Z5208 u87 87),Z1026,Z1026⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z6286 u16 16) u80 80),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u62 Z2749 62),(R Z7073 u30 30),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4343,Z7683,(R (R Z272 u14 14) u38 38)⟩,⟨Z1154,Z5381,Z1154,Z1154⟩,⟨Z2069,Z6616,Z2069,Z2069⟩,⟨Z2893,(R Z7282 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z4720,(R Z7831 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1315 26),(R Z5666 u106 106),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2300 45),Z6843,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3239,(R (R Z7360 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4925,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5970,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u49 Z2530 49),Z6955,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,(R Z7443 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R Z7599 u30 30),(R u65 Z126 65)⟩,⟨Z1046,(R (R Z5250 u38 38) u102 102),Z1046,Z1046⟩,⟨Z1869,Z6328,Z1869,Z1869⟩,⟨Z2815,(R Z7169 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z323,(R (R Z4484 u38 38) u102 102),Z7714,Z323⟩,⟨Z1201,(R (R (R Z5423 u38 38) u87 87) u102 102),Z1201,Z1201⟩,⟨Z2100,(R Z6722 u30 30),Z2100,Z2100⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4775,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1390,(R (R Z5753 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2329,(R Z6880 u64 64),Z2329,Z2329⟩,⟨(R Z3314 u126 126),(R (R Z7379 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4952 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1591,Z6046,Z1591,Z1591⟩,⟨(R u113 Z2602 113),(R Z6973 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,(R Z7467 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,Z4074,Z7633,Z173⟩,⟨Z1111,(R (R (R Z5286 u38 38) u102 102) u106 106),Z1111,Z1111⟩,⟨(R u109 Z1931 109),Z6462,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2850,Z7191,Z2850,Z2850⟩⟩,⟨⟨Z356,(R (R Z4592 u38 38) u102 102),(R Z7762 u64 64),Z356⟩,⟨Z1217,Z5499,Z1217,Z1217⟩,⟨(R u43 Z2223 43),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3091 124),(R (R Z7322 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z593,(R Z4814 u87 87),Z593,Z593⟩,⟨(R u26 Z1414 26),(R Z5775 u106 106),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6919 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3388,Z7398,Z3388,Z3388⟩⟩,⟨⟨Z986,(R Z4996 u106 106),Z986,Z986⟩,⟨(R (R Z1647 u30 30) u64 64),Z6122,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u124 Z2659 124),(R Z7000 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3713,Z7507,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30093 ok30093)
