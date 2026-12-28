import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27896 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17065021599784) (lf 3589) (lf 3589)) (node (lf 91699) (lf 33317492766) (lf 91699) (lf 91699)) (node (lf 108231) (lf 28487231564) (lf 108231) (lf 108231)) (node (lf 64342741) (lf 8385584908751908) (lf 64342741) (lf 64342741))) (node (node (lf 39660179) (lf 27700010060) (lf 39660179) (lf 39660179)) (node (lf 33738815147) (lf 22581647400) (lf 33738815147) (lf 33738815147)) (node (lf 113365) (lf 28362962980) (lf 113365) (lf 113365)) (node (lf 209815) (lf 8315766725174314) (lf 209815) (lf 209815))) (node (node (lf 60117669) (lf 11977623100440) (lf 60117669) (lf 60117669)) (node (lf 28506688194) (lf 8739492632498230) (lf 28506688194) (lf 28506688194)) (node (lf 62770855) (lf 16246167885892) (lf 62770855) (lf 62770855)) (node (lf 209221) (lf 14319173532732) (lf 209221) (lf 209221))) (node (node (lf 28604965) (lf 20434188312) (lf 28604965) (lf 28604965)) (node (lf 14918913551) (lf 13769698218048) (lf 14918913551) (lf 14918913551)) (node (lf 32409243311) (lf 8177086256685064) (lf 32409243311) (lf 32409243311)) (lf 199555))) (node (node (node (lf 18632199) (lf 14594749278262) (lf 18632199) (lf 18632199)) (node (lf 84629) (lf 17074673999902) (lf 84629) (lf 84629)) (node (lf 25473561) (lf 17070112174158) (lf 25473561) (lf 25473561)) (node (lf 25854794059864) (lf 16377276037156) (lf 25854794059864) (lf 25854794059864))) (node (node (lf 14430743) (lf 15421668114516) (lf 14430743) (lf 14430743)) (node (lf 8740697631) (lf 16515255558184) (lf 8740697631) (lf 8740697631)) (node (lf 118501) (lf 16385209588774) (lf 118501) (lf 118501)) (node (lf 213273) (lf 8177090820087850) (lf 213273) (lf 213273))) (node (node (lf 86569) (lf 7471889128649752) (lf 86569) (lf 86569)) (node (lf 10890808901) (lf 15417622970422) (lf 10890808901) (lf 10890808901)) (node (lf 32407669449) (lf 7328125834763272) (lf 32407669449) (lf 32407669449)) (node (lf 201041) (lf 16799258171452) (lf 201041) (lf 201041))) (node (node (lf 14914706987) (lf 13217510218782) (lf 14914706987) (lf 14914706987)) (node (lf 15187877449) (lf 8740318608402496) (lf 15187877449) (lf 15187877449)) (node (lf 15195218481) (lf 17614234994702) (lf 15195218481) (lf 15195218481)) (lf 13423691717656))) (node (node (node (lf 9293627408781828) (lf 26221279290) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 33199842983) (lf 7471616398224424) (lf 33199842983) (lf 33199842983)) (node (lf 47691) (lf 30097864800) (lf 47691) (lf 47691)) (node (lf 33355371) (lf 8390120394250276) (lf 33355371) (lf 33355371))) (node (node (lf 56963721) (lf 30115953760) (lf 56963721) (lf 56963721)) (node (lf 17062194719) (lf 8457466824130606) (lf 17062194719) (lf 17062194719)) (node (lf 117349) (lf 28366108720) (lf 117349) (lf 117349)) (node (lf 200999) (lf 16378886649904) (lf 200999) (lf 200999))) (node (node (lf 31319216807) (lf 7261744967225368) (lf 31319216807) (lf 31319216807)) (node (lf 31325523653) (lf 13219137093690) (lf 31325523653) (lf 31325523653)) (node (lf 62773995) (lf 8174200038640648) (lf 62773995) (lf 62773995)) (node (lf 218459) (lf 17623375990852) (lf 218459) (lf 218459))) (node (node (lf 25681548943) (lf 24460160030) (lf 25681548943) (lf 25681548943)) (node (lf 63283913) (lf 16519547361352) (lf 63283913) (lf 63283913)) (node (lf 32408720081) (lf 8389842563551246) (lf 32408720081) (lf 32408720081)) (lf 20433618456))) (node (node (node (lf 9505146761122822) (lf 25812596800) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 127657) (lf 8738940997632040) (lf 127657) (lf 127657)) (node (lf 108235) (lf 14522663851022) (lf 108235) (lf 108235)) (node (lf 34559353569) (lf 6909215927991334) (lf 34559353569) (lf 34559353569))) (node (node (lf 5155429569463331854) (lf 20433615896) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50691761) (lf 6768205708162102) (lf 50691761) (lf 50691761)) (node (lf 64342725) (lf 31703737916) (lf 64342725) (lf 64342725)) (node (lf 210231) (lf 8319478382252080) (lf 210231) (lf 210231))) (node (node (lf 5372024291182003210) (lf 14176645848088) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20223499) (lf 8459667458015290) (lf 20223499) (lf 20223499)) (node (lf 32274502884) (lf 8315624722817032) (lf 32274502884) (lf 32274502884)) (node (lf 205711) (lf 8601373194116200) (lf 205711) (lf 205711))) (node (node (lf 15179472425) (lf 15418957791262) (lf 15179472425) (lf 15179472425)) (node (lf 8600134121530564) (lf 15420039413832) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64349875) (lf 8601224480872468) (lf 64349875) (lf 64349875)) (lf 27700010014)))) (node (node (node (node (lf 99975) (lf 13770113454126) (lf 99975) (lf 99975)) (node (lf 48064147) (lf 16520352668702) (lf 48064147) (lf 48064147)) (node (lf 114327) (lf 30097850444) (lf 114327) (lf 114327)) (node (lf 31780407) (lf 6697147352768548) (lf 31780407) (lf 31780407))) (node (node (lf 11415071251) (lf 32263430220) (lf 11415071251) (lf 11415071251)) (node (lf 17205419664554) (lf 14178793331752) (lf 17205419664554) (lf 17205419664554)) (node (lf 48671) (lf 15972892200996) (lf 48671) (lf 48671)) (node (lf 198921) (lf 14316489177130) (lf 198921) (lf 198921))) (node (node (lf 5299825134215644166) (lf 12527365811224) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 101959) (lf 15417615620150) (lf 101959) (lf 101959)) (node (lf 16270021193) (lf 16248993536104) (lf 16270021193) (lf 16270021193)) (node (lf 213321) (lf 14319978842172) (lf 213321) (lf 213321))) (node (node (lf 6589011495) (lf 13216704909342) (lf 6589011495) (lf 6589011495)) (node (lf 6020685853485730830) (lf 16518473619520) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16524813900974) (lf 8319473013542920) (lf 16524813900974) (lf 16524813900974)) (lf 213919))) (node (node (node (lf 52236935) (lf 26220230710) (lf 52236935) (lf 52236935)) (node (lf 93751) (lf 33319088158) (lf 93751) (lf 93751)) (node (lf 59093717) (lf 15421650026580) (lf 59093717) (lf 59093717)) (node (lf 67498741) (lf 17617730436132) (lf 67498741) (lf 67498741))) (node (node (lf 48050839) (lf 28505339988) (lf 48050839) (lf 48050839)) (node (lf 17062723127) (lf 6767929756511278) (lf 17062723127) (lf 17062723127)) (node (lf 117411) (lf 28364535850) (lf 117411) (lf 117411)) (node (lf 210207) (lf 8319477576945706) (lf 210207) (lf 210207))) (node (node (lf 6587436553) (lf 12802256303128) (lf 6587436553) (lf 6587436553)) (node (lf 10890808841) (lf 16517135130678) (lf 10890808841) (lf 10890808841)) (node (lf 33483510441) (lf 5851894024521736) (lf 33483510441) (lf 33483510441)) (node (lf 212309) (lf 7331843934292030) (lf 212309) (lf 212309))) (node (node (lf 23802500775) (lf 17065815596062) (lf 23802500775) (lf 23802500775)) (node (lf 15192072781) (lf 8741143242129472) (lf 15192072781) (lf 15192072781)) (node (lf 12955629021863984) (lf 12113702576142) (lf 12955629021863984) (lf 12955629021863984)) (lf 13425302336536))) (node (node (node (lf 27017941639) (lf 26222827584) (lf 27017941639) (lf 27017941639)) (node (lf 93849) (lf 6768203829113896) (lf 93849) (lf 93849)) (node (lf 63059) (lf 33319090296) (lf 63059) (lf 63059)) (node (lf 33752208570) (lf 17624978221092) (lf 33752208570) (lf 33752208570))) (node (node (lf 8140299) (lf 33337178232) (lf 8140299) (lf 8140299)) (node (lf 25954184879) (lf 7261747920015406) (lf 25954184879) (lf 25954184879)) (node (lf 27576869) (lf 15972895346736) (lf 27576869) (lf 27576869)) (node (lf 199979) (lf 7331429738380336) (lf 199979) (lf 199979))) (node (node (lf 46486181) (lf 13764328984600) (lf 46486181) (lf 46486181)) (node (lf 29178038921) (lf 13768892387386) (lf 29178038921) (lf 29178038921)) (node (lf 62772939) (lf 11700580406280) (lf 62772939) (lf 62772939)) (node (lf 215393) (lf 17624986609732) (lf 215393) (lf 215393))) (node (node (lf 32123997839) (lf 24984450078) (lf 32123997839) (lf 32123997839)) (node (lf 109267) (lf 7895482428857416) (lf 109267) (lf 109267)) (node (lf 32408707761) (lf 6204151675507732) (lf 32408707761) (lf 32408707761)) (lf 21917400088))) (node (node (node (lf 54337159) (lf 26222853184) (lf 54337159) (lf 54337159)) (node (lf 65360537) (lf 7261747114709032) (lf 65360537) (lf 65360537)) (node (lf 104091) (lf 29967808526) (lf 104091) (lf 104091)) (node (lf 34559090912) (lf 17620146888742) (lf 34559090912) (lf 34559090912))) (node (node (lf 25461273) (lf 6555858496933912) (lf 25461273) (lf 25461273)) (node (lf 34410429616) (lf 8738530559816758) (lf 34410429616) (lf 34410429616)) (node (lf 29151847) (lf 31999188028) (lf 29151847) (lf 29151847)) (node (lf 220471) (lf 8390122004863024) (lf 220471) (lf 220471))) (node (node (lf 31452649122) (lf 8740313239693336) (lf 31452649122) (lf 31452649122)) (node (lf 14649955909) (lf 8742241948459066) (lf 14649955909) (lf 14649955909)) (node (lf 62248164) (lf 14311925774344) (lf 62248164) (lf 62248164)) (node (lf 216433) (lf 17624191786092) (lf 216433) (lf 216433))) (node (node (lf 29655601) (lf 25802866718) (lf 29655601) (lf 29655601)) (node (lf 45651) (lf 17069306867784) (lf 45651) (lf 45651)) (node (lf 125557) (lf 11429460593700) (lf 125557) (lf 125557)) (lf 32255041566)))) (node (node (node (node (lf 9703941) (lf 16518892544046) (lf 9703941) (lf 9703941)) (node (lf 32664022707) (lf 15421642156062) (lf 32664022707) (lf 32664022707)) (node (lf 8670640303869078) (lf 33318563916) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17075645566134) (lf 8315628480913444) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 40184467) (lf 51181644) (lf 40184467) (lf 40184467)) (node (lf 8809174868251802) (lf 8740315387177000) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 12391577405141072) (lf 34415134756) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 208137) (lf 16790399776810) (lf 208137) (lf 208137))) (node (node (lf 24607805063) (lf 8456776676568088) (lf 24607805063) (lf 24607805063)) (node (lf 5876288089845695494) (lf 24460695606) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 6489413298765219880) (lf 34421659731) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 212301) (lf 15970863194172) (lf 212301) (lf 212301))) (node (node (lf 6589009423) (lf 14591099686942) (lf 6589009423) (lf 6589009423)) (node (lf 8389164252632206) (lf 7473268886903872) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195757161) (lf 17623897135112) (lf 15195757161) (lf 15195757161)) (lf 210303))) (node (node (node (lf 43855495) (lf 13770116599866) (lf 43855495) (lf 43855495)) (node (lf 10915272581729302) (lf 7048854174194728) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 59093705) (lf 17070916956244) (lf 59093705) (lf 59093705)) (node (lf 65393369) (lf 17618535745572) (lf 65393369) (lf 65393369))) (node (node (lf 78361) (lf 17072537792608) (lf 78361) (lf 78361)) (node (lf 8471211567) (lf 7471892081439790) (lf 8471211567) (lf 8471211567)) (node (lf 118435) (lf 15352405205034) (lf 118435) (lf 118435)) (node (lf 220447) (lf 17623906048042) (lf 220447) (lf 220447))) (node (node (lf 14105727525) (lf 7261195211407384) (lf 14105727525) (lf 14105727525)) (node (lf 14112033289) (lf 7050093540704314) (lf 14112033289) (lf 14112033289)) (node (lf 8742248285587624) (lf 6907425195051016) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 221525) (lf 8177093504442430) (lf 221525) (lf 221525))) (node (node (lf 25682075303) (lf 13218583964702) (lf 25682075303) (lf 25682075303)) (node (lf 30253883081) (lf 16518476783680) (lf 30253883081) (lf 30253883081)) (node (lf 34557255405) (lf 16374323247118) (lf 34557255405) (lf 34557255405)) (lf 26212341784))) (node (node (node (lf 52777609) (lf 15418957791267) (lf 52777609) (lf 52777609)) (node (lf 65372855) (lf 8738528680768552) (lf 65372855) (lf 65372855)) (node (lf 6237280849675981850) (lf 15348101308424) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 13378667733366844) (lf 6697147621204006) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 49100435) (lf 12802238987288) (lf 49100435) (lf 49100435)) (node (lf 25819966638) (lf 7895478939196462) (lf 25819966638) (lf 25819966638)) (node (lf 26511909) (lf 16797529073712) (lf 26511909) (lf 26511909)) (node (lf 219437) (lf 7331842055243824) (lf 219437) (lf 219437))) (node (node (lf 31317117577) (lf 15413589088280) (lf 31317117577) (lf 31317117577)) (node (lf 7614145052117128) (lf 17067426224186) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121453) (lf 8174474916549640) (lf 121453) (lf 121453)) (node (lf 200035) (lf 8390126299830352) (lf 200035) (lf 200035))) (node (node (lf 8386960926004366) (lf 16517668303902) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 109141) (lf 7895894745720904) (lf 109141) (lf 109141)) (node (lf 34557239985) (lf 8174888844025876) (lf 34557239985) (lf 34557239985)) (lf 24470383646))) (node (node (node (lf 90767) (lf 15420057501768) (lf 90767) (lf 90767)) (node (lf 8471737899) (lf 8739490753450024) (lf 8471737899) (lf 8471737899)) (node (lf 25475669) (lf 16247764342798) (lf 25475669) (lf 25475669)) (node (lf 17694254547136) (lf 12117460672554) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 22051) (lf 7470652178059288) (lf 22051) (lf 22051)) (node (lf 102083) (lf 7261199237939254) (lf 102083) (lf 102083)) (node (lf 29150759) (lf 67157564) (lf 29150759) (lf 29150759)) (node (lf 209815) (lf 17624981366832) (lf 209815) (lf 209815))) (node (node (lf 16015915) (lf 8741137873420312) (lf 16015915) (lf 16015915)) (node (lf 11688643994620996) (lf 24997591098) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 17075330639) (lf 6909211901459464) (lf 17075330639) (lf 17075330639)) (lf 203659)) (node (node (lf 46489257) (lf 15420031537182) (lf 46489257) (lf 46489257)) (node (lf 60999) (lf 16520352668748) (lf 60999) (lf 60999)) (node (lf 16808995429) (lf 8314941286140964) (lf 16808995429) (lf 16808995429)) (lf 42792990)))) (node (node (node (node (lf 69127) (lf 13218609922102) (lf 69127) (lf 69127)) (node (lf 91797) (lf 28487231518) (lf 91797) (lf 91797)) (node (lf 31765077) (lf 8459670142369870) (lf 31765077) (lf 31765077)) (node (lf 25854794590312) (lf 13491047004196) (lf 25854794590312) (lf 25854794590312))) (node (node (lf 55915157) (lf 16520374444110) (lf 55915157) (lf 55915157)) (node (lf 32801341) (lf 8741140020903976) (lf 32801341) (lf 32801341)) (node (lf 17622443342032) (lf 29974100006) (lf 17622443342032) (lf 17622443342032)) (node (lf 206095) (lf 7331841249937450) (lf 206095) (lf 206095))) (node (node (lf 8104935923207842) (lf 6768201681630232) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 60661447) (lf 8740317266225206) (lf 60661447) (lf 60661447)) (node (lf 32407670441) (lf 34423815796) (lf 32407670441) (lf 32407670441)) (node (lf 210255) (lf 16248963387452) (lf 210255) (lf 210255))) (node (node (lf 8468059687) (lf 22581104670) (lf 8468059687) (lf 8468059687)) (node (lf 10892384841) (lf 14182014557248) (lf 10892384841) (lf 10892384841)) (node (lf 15195755057) (lf 11289068849166) (lf 15195755057) (lf 15195755057)) (lf 217471))) (node (node (node (lf 9808654857) (lf 15419384053818) (lf 9808654857) (lf 9808654857)) (node (lf 50163367) (lf 11979770584104) (lf 50163367) (lf 50163367)) (node (lf 56988313) (lf 16522771751008) (lf 56988313) (lf 56988313)) (node (lf 32831091) (lf 17620146364452) (lf 32831091) (lf 32831091))) (node (node (lf 6564361) (lf 30097326147) (lf 6564361) (lf 6564361)) (node (lf 17062196783) (lf 13217513373742) (lf 17062196783) (lf 17062196783)) (node (lf 124611) (lf 16385210637354) (lf 124611) (lf 124611)) (node (lf 202021) (lf 13492657616944) (lf 202021) (lf 202021))) (node (node (lf 44388005) (lf 8738938850148376) (lf 44388005) (lf 44388005)) (node (lf 5911824443228325896) (lf 7894518477127738) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8742248285049000) (lf 17614233421832) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 218455) (lf 8177094309748804) (lf 218455) (lf 218455))) (node (node (lf 32128197295) (lf 14592978742302) (lf 32128197295) (lf 32128197295)) (node (lf 59089615) (lf 25802897472) (lf 59089615) (lf 59089615)) (node (lf 32409244337) (lf 8387368662370318) (lf 32409244337) (lf 32409244337)) (lf 15419375140888))) (node (node (node (lf 73231) (lf 16518487007296) (lf 73231) (lf 73231)) (node (lf 98985) (lf 7261197358891048) (lf 98985) (lf 98985)) (node (lf 128733) (lf 16247762769928) (lf 128733) (lf 128733)) (node (lf 13449173917023294) (lf 17615851905062) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 16530971) (lf 14588952198168) (lf 16530971) (lf 16530971)) (node (lf 17071677) (lf 8741140826210350) (lf 17071677) (lf 17071677)) (node (lf 61196965) (lf 28371355708) (lf 61196965) (lf 61196965)) (node (lf 208177) (lf 8177091625394224) (lf 208177) (lf 208177))) (node (node (lf 8174891678910600) (lf 20434163736) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8177645701662856) (lf 8458842824288314) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32825965) (lf 12112897269768) (lf 32825965) (lf 32825965)) (node (lf 207209) (lf 17624989755472) (lf 207209) (lf 207209))) (node (node (lf 12869161) (lf 13769684058142) (lf 12869161) (lf 12869161)) (node (lf 6128983214411523092) (lf 14595405686856) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 9023792654426288) (lf 34398566420) (lf 9023792654426288) (lf 9023792654426288)) (lf 26222821406))) (node (node (node (lf 107185) (lf 17069305270339) (lf 107185) (lf 107185)) (node (lf 5660817894048293914) (lf 15415736571944) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 32815701) (lf 14522669618212) (lf 32815701) (lf 32815701)) (node (lf 204035) (lf 8174891796815914) (lf 204035) (lf 204035))) (node (node (lf 87715) (lf 11565305712664) (lf 87715) (lf 87715)) (node (lf 13578312261) (lf 8738942876680246) (lf 13578312261) (lf 13578312261)) (node (lf 61198023) (lf 16247776925758) (lf 61198023) (lf 61198023)) (node (lf 220481) (lf 17617734106162) (lf 220481) (lf 220481))) (node (node (lf 28604971) (lf 16513108074520) (lf 28604971) (lf 28604971)) (node (lf 106063) (lf 7895069038252096) (lf 106063) (lf 106063)) (node (lf 17074789935) (lf 17617723096072) (lf 17074789935) (lf 17074789935)) (lf 215971)) (node (node (lf 50684585) (lf 26876612638) (lf 50684585) (lf 50684585)) (node (lf 114393) (lf 15421642156108) (lf 114393) (lf 114393)) (node (lf 65399539) (lf 6696735035905060) (lf 65399539) (lf 65399539)) (lf 51182622))))) (node (node (node (node (node (lf 5639) (lf 17068646789160) (lf 5639) (lf 5639)) (node (lf 10774259140674578) (lf 32544798) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108183) (lf 16522768597068) (lf 108183) (lf 108183)) (node (lf 17075377129684) (lf 17615046071332) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 47001235) (lf 28505319500) (lf 47001235) (lf 47001235)) (node (lf 25145726619) (lf 7895478133890088) (lf 25145726619) (lf 25145726619)) (node (lf 49759) (lf 29973575716) (lf 49759) (lf 49759)) (node (lf 218023) (lf 17616121390122) (lf 218023) (lf 218023))) (node (node (lf 30645766818) (lf 6556820569615384) (lf 30645766818) (lf 30645766818)) (node (lf 30654171842) (lf 13768355516470) (lf 30654171842) (lf 30654171842)) (node (lf 64868007) (lf 16247781644368) (lf 64868007) (lf 64868007)) (node (lf 201031) (lf 16243326221372) (lf 201031) (lf 201031))) (node (node (lf 20630351139876) (lf 11979749609502) (lf 20630351139876) (lf 20630351139876)) (node (lf 6020685853485732934) (lf 14182002497600) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409231023) (lf 8317823746088968) (lf 32409231023) (lf 32409231023)) (lf 201607))) (node (node (node (lf 37556871) (lf 15419383005238) (lf 37556871) (lf 37556871)) (node (lf 125605) (lf 32244817950) (lf 125605) (lf 125605)) (node (lf 31765065) (lf 8459670947676244) (lf 31765065) (lf 31765065)) (node (lf 67498743) (lf 34402760740) (lf 67498743) (lf 67498743))) (node (node (lf 14433815) (lf 16521179750484) (lf 14433815) (lf 14433815)) (node (lf 17062723131) (lf 17065011376168) (lf 17062723131) (lf 17062723131)) (node (lf 120549) (lf 34418281510) (lf 120549) (lf 120549)) (node (lf 214297) (lf 8317828309491754) (lf 214297) (lf 214297))) (node (node (lf 6587436581) (lf 7894101596861464) (lf 6587436581) (lf 6587436581)) (node (lf 14112034373) (lf 15417623494710) (lf 14112034373) (lf 14112034373)) (node (lf 32407669417) (lf 8172550771186696) (lf 32407669417) (lf 32407669417)) (node (lf 203089) (lf 34421659708) (lf 203089) (lf 203089))) (node (node (lf 14910510607) (lf 14179586563102) (lf 14910510607) (lf 14910510607)) (node (lf 15192072783) (lf 14594331420736) (lf 15192072783) (lf 15192072783)) (node (lf 15194169905) (lf 11426507803662) (lf 15194169905) (lf 15194169905)) (lf 12528862129176))) (node (node (node (lf 40178311) (lf 26221280314) (lf 40178311) (lf 40178311)) (node (lf 8668436843023510) (lf 7893828866436136) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 63069) (lf 17074675052656) (lf 63069) (lf 63069)) (node (lf 33355323) (lf 8601226628356132) (lf 33355323) (lf 33355323))) (node (node (lf 14863981684872) (lf 17074693664880) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062190623) (lf 8738941802938414) (lf 17062190623) (lf 17062190623)) (node (lf 28627557) (lf 29976721456) (lf 28627557) (lf 28627557)) (node (lf 204071) (lf 16791205083184) (lf 204071) (lf 204071))) (node (node (lf 44387977) (lf 7472851201331224) (lf 44387977) (lf 44387977)) (node (lf 27030030985) (lf 7472855764734010) (lf 27030030985) (lf 27030030985)) (node (lf 65919723) (lf 8314937528044552) (lf 65919723) (lf 65919723)) (node (lf 207763) (lf 8390124689217604) (lf 207763) (lf 207763))) (node (node (lf 32128196267) (lf 24460684318) (lf 32128196267) (lf 32128196267)) (node (lf 63292113) (lf 17069305272392) (lf 63292113) (lf 63292113)) (node (lf 32408720049) (lf 8601223675566094) (lf 32408720049) (lf 32408720049)) (lf 21917399064))) (node (node (node (lf 9505146765057546) (lf 25802344000) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 127641) (lf 13216720650280) (lf 127641) (lf 127641)) (node (lf 128723) (lf 15347297571854) (lf 128723) (lf 128723)) (node (lf 34559353537) (lf 17617730960422) (lf 34559353537) (lf 34559353537))) (node (node (lf 17055257) (lf 20434140184) (lf 17055257) (lf 17055257)) (node (lf 67470015) (lf 12806270252086) (lf 67470015) (lf 67470015)) (node (lf 64342693) (lf 31730751548) (lf 64342693) (lf 64342693)) (node (lf 213303) (lf 8389847126954032) (lf 213303) (lf 213303))) (node (node (lf 31590276779) (lf 14176646372376) (lf 31590276779) (lf 31590276779)) (node (lf 31461054146) (lf 8741142436823098) (lf 31461054146) (lf 31461054146)) (node (lf 32274502884) (lf 17615844040712) (lf 32274502884) (lf 32274502884)) (node (lf 207215) (lf 17624190737512) (lf 207215) (lf 207215))) (node (node (lf 15183667759) (lf 16518473613342) (lf 15183667759) (lf 15183667759)) (node (lf 7755433910044820) (lf 8742243827507272) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64874163) (lf 17623900280852) (lf 64874163) (lf 64874163)) (lf 28496930846)))) (node (node (node (node (lf 99987) (lf 26218108974) (lf 99987) (lf 99987)) (node (lf 49112723) (lf 17070110579742) (lf 49112723) (lf 49112723)) (node (lf 126663) (lf 17074673999948) (lf 126663) (lf 126663)) (node (lf 33353271) (lf 6908253586874404) (lf 33353271) (lf 33353271))) (node (node (lf 11415071237) (lf 33328787532) (lf 11415071237) (lf 11415071237)) (node (lf 17205419664538) (lf 14178793856040) (lf 17205419664538) (lf 17205419664538)) (node (lf 115423) (lf 16246159497252) (lf 115423) (lf 115423)) (node (lf 200969) (lf 15965762910250) (lf 200969) (lf 200969))) (node (node (lf 5299825684776764422) (lf 7260508016634904) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 20746823) (lf 16517131442230) (lf 20746823) (lf 20746823)) (node (lf 16270021161) (lf 16386432490600) (lf 16270021161) (lf 16270021161)) (node (lf 214345) (lf 15969252575292) (lf 214345) (lf 214345))) (node (node (lf 6589011471) (lf 13766462820382) (lf 6589011471) (lf 6589011471)) (node (lf 6020685853350202382) (lf 17068231530560) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16524812852398) (lf 8389841758244872) (lf 16524812852398) (lf 16524812852398)) (lf 215421))) (node (node (node (lf 39657095) (lf 26220231734) (lf 39657095) (lf 39657095)) (node (lf 8470160935) (lf 33093662) (lf 8470160935) (lf 8470160935)) (node (lf 56994505) (lf 8742245438120020) (lf 56994505) (lf 56994505)) (node (lf 65399529) (lf 7331840444631076) (lf 65399529) (lf 65399529))) (node (node (lf 48049811) (lf 28496952404) (lf 48049811) (lf 48049811)) (node (lf 8740691487) (lf 8738254608165934) (lf 8740691487) (lf 8740691487)) (node (lf 120551) (lf 29975148586) (lf 120551) (lf 120551)) (node (lf 213279) (lf 17623369175082) (lf 213279) (lf 213279))) (node (node (lf 14105727527) (lf 12802256827416) (lf 14105727527) (lf 14105727527)) (node (lf 14112034313) (lf 17066890424374) (lf 14112034313) (lf 14112034313)) (node (lf 32407655081) (lf 5992631513925640) (lf 32407655081) (lf 32407655081)) (node (lf 214357) (lf 8176268870715454) (lf 214357) (lf 214357))) (node (node (lf 25682075307) (lf 23386414110) (lf 25682075307) (lf 25682075307)) (node (lf 15192072777) (lf 15418965147712) (lf 15192072777) (lf 15192072777)) (node (lf 12955629020815408) (lf 8315625528123406) (lf 12955629020815408) (lf 12955629020815408)) (lf 13426107645976))) (node (node (node (lf 27022135943) (lf 14182435036224) (lf 27022135943) (lf 27022135943)) (node (lf 127671) (lf 7049678807921704) (lf 127671) (lf 127671)) (node (lf 63051) (lf 15346490689544) (lf 63051) (lf 63051)) (node (lf 16807942717) (lf 6204154091426854) (lf 16807942717) (lf 16807942717))) (node (node (lf 15482395) (lf 33337179256) (lf 15482395) (lf 15482395)) (node (lf 25684700847) (lf 8739491558756398) (lf 25684700847) (lf 25684700847)) (node (lf 28625477) (lf 16246162642992) (lf 28625477) (lf 28625477)) (node (lf 207147) (lf 8175854674803760) (lf 207147) (lf 207147))) (node (node (lf 31319216805) (lf 13764329508888) (lf 31319216805) (lf 31319216805)) (node (lf 31325522569) (lf 13768892911674) (lf 31325522569) (lf 31325522569)) (node (lf 62772907) (lf 6696731277808648) (lf 62772907) (lf 62772907)) (node (lf 217441) (lf 8319482677219408) (lf 217441) (lf 217441))) (node (node (lf 6697148857535630) (lf 14181197181982) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 108227) (lf 8458432386473032) (lf 108227) (lf 108227)) (node (lf 34557252305) (lf 11702191019028) (lf 34557252305) (lf 34557252305)) (lf 26212367384))) (node (node (node (lf 54353551) (lf 26894702664) (lf 54353551) (lf 54353551)) (node (lf 17068247830680) (lf 7472853348814888) (lf 17068247830680) (lf 17068247830680)) (node (lf 128667) (lf 15349981936654) (lf 128667) (lf 128667)) (node (lf 34559090880) (lf 8319477040074790) (lf 34559090880) (lf 34559090880))) (node (node (lf 38679904286) (lf 6766964731039768) (lf 38679904286) (lf 38679904286)) (node (lf 35395) (lf 12806282834998) (lf 35395) (lf 35395)) (node (lf 27577927) (lf 32002333756) (lf 27577927) (lf 27577927)) (node (lf 210235) (lf 8601228238968880) (lf 210235) (lf 210235))) (node (node (lf 31455794850) (lf 14588962711576) (lf 31455794850) (lf 31455794850)) (node (lf 14651005509) (lf 16517671477306) (lf 14651005509) (lf 14651005509)) (node (lf 63036132) (lf 15961199507464) (lf 63036132) (lf 63036132)) (node (lf 218023) (lf 17624997095532) (lf 218023) (lf 218023))) (node (node (lf 15183667753) (lf 26863505438) (lf 15183667753) (lf 15183667753)) (node (lf 48729) (lf 26876639304) (lf 48729) (lf 48729)) (node (lf 16808995443) (lf 6696460157996068) (lf 16808995443) (lf 16808995443)) (lf 32263430174)))) (node (node (node (node (lf 18092549) (lf 17068648362030) (lf 18092549) (lf 18092549)) (node (lf 32664020627) (lf 16521157978142) (lf 32664020627) (lf 32664020627)) (node (lf 111193) (lf 33319088204) (lf 111193) (lf 111193)) (node (lf 127609) (lf 8385997225615396) (lf 127609) (lf 127609))) (node (node (lf 76435) (lf 51182668) (lf 76435) (lf 76435)) (node (lf 17070651) (lf 14591110195240) (lf 17070651) (lf 17070651)) (node (lf 9022690991124688) (lf 34418280484) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 216331) (lf 34404333610) (lf 216331) (lf 216331))) (node (node (lf 31052357287) (lf 8738251655375896) (lf 31052357287) (lf 31052357287)) (node (lf 54366919) (lf 8739904949361718) (lf 54366919) (lf 54366919)) (node (lf 6489131342348980264) (lf 34421712492) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 215373) (lf 16245742149692) (lf 215373) (lf 215373))) (node (node (lf 14911036967) (lf 15415736553502) (lf 14911036967) (lf 14911036967)) (node (lf 8389164252630158) (lf 7895481355115584) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195757137) (lf 17624970881032) (lf 15195757137) (lf 15195757137)) (lf 211867))) (node (node (node (lf 52252295) (lf 26221254714) (lf 52252295) (lf 52252295)) (node (lf 5588619561848556566) (lf 7893279110618152) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 65389273) (lf 17070917480532) (lf 65389273) (lf 65389273)) (node (lf 9024343486091480) (lf 8177090014781476) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 6565397) (lf 17072546181216) (lf 6565397) (lf 6565397)) (node (lf 8471211551) (lf 7894104549651502) (lf 8471211551) (lf 8471211551)) (node (lf 124651) (lf 15971283161130) (lf 124651) (lf 124651)) (node (lf 205089) (lf 17624979793962) (lf 205089) (lf 205089))) (node (node (lf 14103628297) (lf 7472301445513240) (lf 14103628297) (lf 14103628297)) (node (lf 14114132489) (lf 13219123986490) (lf 14114132489) (lf 14114132489)) (node (lf 8460291869348008) (lf 7329637663262728) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 210263) (lf 17620153180222) (lf 210263) (lf 210263))) (node (node (lf 23802498703) (lf 13768341875742) (lf 23802498703) (lf 23802498703)) (node (lf 32401366729) (lf 16518477307968) (lf 32401366729) (lf 32401366729)) (node (lf 32409246417) (lf 34396993550) (lf 32409246417) (lf 32409246417)) (lf 14182424550424))) (node (node (node (lf 13766483841670) (lf 15418975371328) (lf 13766483841670) (lf 13766483841670)) (node (lf 48059033) (lf 12804404311080) (lf 48059033) (lf 48059033)) (node (lf 114397) (lf 29966235656) (lf 114397) (lf 114397)) (node (lf 13378667731269692) (lf 7330466323521574) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 79509) (lf 13214557420568) (lf 79509) (lf 79509)) (node (lf 25684438190) (lf 14179599162414) (lf 25684438190) (lf 25684438190)) (node (lf 62247653) (lf 34418286640) (lf 62247653) (lf 62247653)) (node (lf 198961) (lf 8176266991667248) (lf 198961) (lf 198961))) (node (node (lf 46486153) (lf 16513104910360) (lf 46486153) (lf 46486153)) (node (lf 8177095005538440) (lf 24997042234) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 15195231821) (lf 8315212405953544) (lf 15195231821) (lf 15195231821)) (node (lf 204131) (lf 8601232533936208) (lf 204131) (lf 204131))) (node (node (lf 8386960926002318) (lf 17067426214942) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 15725791765) (lf 8458844703336520) (lf 15725791765) (lf 15725791765)) (node (lf 9023792654438608) (lf 8315626333429780) (lf 9023792654438608) (lf 9023792654438608)) (lf 26220194846))) (node (node (node (lf 107151) (lf 16519569137736) (lf 107151) (lf 107151)) (node (lf 8202774059) (lf 13766476468264) (lf 8202774059) (lf 8202774059)) (node (lf 25475661) (lf 34418269198) (lf 25475661) (lf 25475661)) (node (lf 17694254547136) (lf 6697148158074922) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 26147) (lf 7892864646271000) (lf 26147) (lf 26147)) (node (lf 104131) (lf 7472305472045110) (lf 104131) (lf 104131)) (node (lf 27037223) (lf 67223100) (lf 27037223) (lf 27037223)) (node (lf 211265) (lf 16241715607602) (lf 211265) (lf 211265))) (node (node (lf 28598827) (lf 15413596438552) (lf 28598827) (lf 28598827)) (node (lf 11688645606021706) (lf 13769685110848) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 17075330607) (lf 7331424369671176) (lf 17075330607) (lf 17075330607)) (lf 211321)) (node (node (lf 50684591) (lf 16519547359262) (lf 50684591) (lf 50684591)) (node (lf 36375) (lf 17070110579788) (lf 36375) (lf 36375)) (node (lf 16808995413) (lf 17614509198372) (lf 16808995413) (lf 16808995413)) (lf 32540190)))) (node (node (node (node (lf 3936775) (lf 13426115510326) (lf 3936775) (lf 3936775)) (node (lf 125619) (lf 17072526508062) (lf 125619) (lf 125619)) (node (lf 23374361) (lf 8741145121177678) (lf 23374361) (lf 23374361)) (node (lf 25854794590296) (lf 14315683870756) (lf 25854794590296) (lf 25854794590296))) (node (node (lf 55915157) (lf 17070130262094) (lf 55915157) (lf 55915157)) (node (lf 97855) (lf 15415743922216) (lf 97855) (lf 97855)) (node (lf 17622443339984) (lf 15349988228134) (lf 17622443339984) (lf 17622443339984)) (node (lf 198933) (lf 8176266186360874) (lf 198933) (lf 198933))) (node (node (lf 8104385361822854) (lf 7049676660438040) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 54365831) (lf 14592989767734) (lf 54365831) (lf 54365831)) (node (lf 33481412297) (lf 5991119685426184) (lf 33481412297) (lf 33481412297)) (node (lf 213327) (lf 16386402865212) (lf 213327) (lf 213327))) (node (node (lf 6319525391) (lf 22581628958) (lf 6319525391) (lf 6319525391)) (node (lf 13040393805) (lf 14182015081536) (lf 13040393805) (lf 13040393805)) (node (lf 15195742769) (lf 6696319766251534) (lf 15195742769) (lf 15195742769)) (lf 219519))) (node (node (node (lf 9291426234108932) (lf 16518895689786) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 64847543) (lf 6556822717099048) (lf 64847543) (lf 64847543)) (node (lf 65385113) (lf 16522772275296) (lf 65385113) (lf 65385113)) (node (lf 32831083) (lf 8319476771639332) (lf 32831083) (lf 32831083))) (node (node (lf 9857674860046344) (lf 30115952736) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17062196767) (lf 7261198164197422) (lf 17062196767) (lf 17062196767)) (node (lf 124579) (lf 16795916888106) (lf 124579) (lf 124579)) (node (lf 207141) (lf 14317294483504) (lf 207141) (lf 207141))) (node (node (lf 22726658697) (lf 13214573166616) (lf 22726658697) (lf 22726658697)) (node (lf 5912387943877872648) (lf 8457468434743354) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 120427) (lf 5992768952880136) (lf 120427) (lf 120427)) (node (lf 210267) (lf 8317831799152708) (lf 210267) (lf 210267))) (node (node (lf 25681548967) (lf 15417615608862) (lf 25681548967) (lf 25681548967)) (node (lf 63283919) (lf 14183076239432) (lf 63283919) (lf 63283919)) (node (lf 34557255377) (lf 8177087061991438) (lf 34557255377) (lf 34557255377)) (lf 16518886776856))) (node (node (node (lf 6316367367) (lf 16518897262656) (lf 6316367367) (lf 6316367367)) (node (lf 98969) (lf 7472303592996904) (lf 98969) (lf 98969)) (node (lf 113307) (lf 34418266120) (lf 113307) (lf 113307)) (node (lf 13449173914926142) (lf 15965226039334) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 8138255) (lf 15413589064728) (lf 8138255) (lf 8138255)) (node (lf 17071665) (lf 15416549228590) (lf 17071665) (lf 17071665)) (node (lf 64346853) (lf 29985120316) (lf 64346853) (lf 64346853)) (node (lf 197939) (lf 8317829114798128) (lf 197939) (lf 197939))) (node (node (lf 87595) (lf 7473263518194712) (lf 87595) (lf 87595)) (node (lf 104011) (lf 8740317803096122) (lf 104011) (lf 104011)) (node (lf 29678157) (lf 6908249828777992) (lf 29678157) (lf 29678157)) (node (lf 209257) (lf 8390129521055848) (lf 209257) (lf 209257))) (node (node (lf 17064495) (lf 25789759518) (lf 17064495) (lf 17064495)) (node (lf 6128982939130169364) (lf 8459669337063496) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 9023792653377712) (lf 8176263233570836) (lf 9023792653377712) (lf 9023792653377712)) (lf 26886311966))) (node (node (node (lf 54878857) (lf 17069324955720) (lf 54878857) (lf 54878857)) (node (lf 5660817894048289818) (lf 16515252394024) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 32815693) (lf 15347303339044) (lf 32815693) (lf 32815693)) (node (lf 205711) (lf 8315629286219818) (lf 205711) (lf 205711))) (node (node (lf 91811) (lf 6767377047903256) (lf 91811) (lf 91811)) (node (lf 11428727301) (lf 13218599698486) (lf 11428727301) (lf 11428727301)) (node (lf 61197991) (lf 16385215880254) (lf 61197991) (lf 61197991)) (node (lf 222127) (lf 8317004749506610) (lf 222127) (lf 222127))) (node (node (lf 16015909) (lf 16513108598808) (lf 16015909) (lf 16015909)) (node (lf 14919441991) (lf 8458018995867712) (lf 14919441991) (lf 14919441991)) (node (lf 6597218146260130862) (lf 7331836686534664) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 217465)) (node (node (lf 63267497) (lf 28476217374) (lf 63267497) (lf 63267497)) (node (lf 111303) (lf 16521157978188) (lf 111303) (lf 111303)) (node (lf 33484557013) (lf 7330053738222628) (lf 33484557013) (lf 33484557013)) (lf 14178803555368))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13424771230766) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10774259677545490) (lf 33069086) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 114375) (lf 17072526508108) (lf 114375) (lf 114375)) (node (lf 126583) (lf 6274934884556836) (lf 126583) (lf 126583))) (node (node (lf 7400970914441363) (lf 30107549772) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33737762475) (lf 8458428091505704) (lf 33737762475) (lf 33737762475)) (node (lf 48719) (lf 15349987703844) (lf 48719) (lf 48719)) (node (lf 220075) (lf 13079533877290) (lf 220075) (lf 220075))) (node (node (lf 85543) (lf 6767926803721240) (lf 85543) (lf 85543)) (node (lf 15696547384002) (lf 13768356040758) (lf 15696547384002) (lf 15696547384002)) (node (lf 60657319) (lf 34415157328) (lf 60657319) (lf 60657319)) (node (lf 206151) (lf 16380765699132) (lf 206151) (lf 206151))) (node (node (lf 20630354288676) (lf 12529507520542) (lf 20630354288676) (lf 20630354288676)) (node (lf 6020121941324106766) (lf 14594320930880) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16524813913294) (lf 8599298724896776) (lf 16524813913294) (lf 16524813913294)) (lf 211325))) (node (node (node (lf 39654023) (lf 16517144830006) (lf 39654023) (lf 39654023)) (node (lf 125589) (lf 32245342238) (lf 125589) (lf 125589)) (node (lf 23368217) (lf 8741145926484052) (lf 23368217) (lf 23368217)) (node (lf 65400553) (lf 8316590553594916) (lf 65400553) (lf 65400553))) (node (node (lf 40185491) (lf 17070927179860) (lf 40185491) (lf 40185491)) (node (lf 8740695599) (lf 17065011900456) (lf 8740695599) (lf 8740695599)) (node (lf 124645) (lf 14523476500522) (lf 124645) (lf 124645)) (node (lf 218393) (lf 8388197054193706) (lf 218393) (lf 218393))) (node (node (lf 5513169417) (lf 8457051554477080) (lf 5513169417) (lf 5513169417)) (node (lf 9816541705) (lf 8742241411588150) (lf 9816541705) (lf 9816541705)) (node (lf 31332864681) (lf 8383657005292552) (lf 31332864681) (lf 31332864681)) (node (lf 209233) (lf 34422185020) (lf 209233) (lf 209233))) (node (node (lf 14910508559) (lf 14591904996382) (lf 14910508559) (lf 14910508559)) (node (lf 13040392777) (lf 14594331945024) (lf 13040392777) (lf 13040392777)) (node (lf 12955629021876304) (lf 11701385712654) (lf 12955629021876304) (lf 12955629021876304)) (lf 13424765463576))) (node (node (node (lf 44372615) (lf 13770118172736) (lf 44372615) (lf 44372615)) (node (lf 98999) (lf 8738253802859560) (lf 98999) (lf 98999)) (node (lf 47643) (lf 17074675576944) (lf 47643) (lf 47643)) (node (lf 65922747) (lf 17623904475172) (lf 65922747) (lf 65922747))) (node (node (lf 79387) (lf 32263436400) (lf 79387) (lf 79387)) (node (lf 25954186935) (lf 13217525956654) (lf 25954186935) (lf 25954186935)) (node (lf 30724709) (lf 15349990849584) (lf 30724709) (lf 30724709)) (node (lf 207143) (lf 34405906480) (lf 207143) (lf 207143))) (node (node (lf 61166247) (lf 7895063669542936) (lf 61166247) (lf 61166247)) (node (lf 31327621829) (lf 7895068232945722) (lf 31327621829) (lf 31327621829)) (node (lf 62248651) (lf 17614501858312) (lf 62248651) (lf 62248651)) (node (lf 211297) (lf 8601230923323460) (lf 211297) (lf 211297))) (node (node (lf 32123999887) (lf 13219120837662) (lf 32123999887) (lf 32123999887)) (node (lf 16522794081480) (lf 26876090440) (lf 16522794081480) (lf 16522794081480)) (node (lf 34557254353) (lf 17623898707982) (lf 34557254353) (lf 34557254353)) (lf 20433634840))) (node (node (node (lf 9505146765057542) (lf 26222852160) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 65372841) (lf 13216721174568) (lf 65372841) (lf 65372841)) (node (lf 108187) (lf 15348102881294) (lf 108187) (lf 108187)) (node (lf 34559345345) (lf 8177090283216934) (lf 34559345345) (lf 34559345345))) (node (node (lf 25443865) (lf 6133646028722200) (lf 25443865) (lf 25443865)) (node (lf 34544647857) (lf 7471893155181622) (lf 34544647857) (lf 34544647857)) (node (lf 60132005) (lf 31703744060) (lf 60132005) (lf 60132005)) (node (lf 214327) (lf 8600953361059888) (lf 214327) (lf 214327))) (node (node (lf 25010198178) (lf 7895888303269912) (lf 25010198178) (lf 25010198178)) (node (lf 10891859525) (lf 15418159841338) (lf 10891859525) (lf 10891859525)) (node (lf 32274502884) (lf 7330599735944200) (lf 32274502884) (lf 32274502884)) (node (lf 209263) (lf 17624996046952) (lf 209263) (lf 209263))) (node (node (lf 17064489) (lf 17068231524382) (lf 17064489) (lf 17064489)) (node (lf 8600134121530516) (lf 16519550525512) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65922739) (lf 5992772710976548) (lf 65922739) (lf 65922739)) (lf 28505319454)))) (node (node (node (node (lf 26080781446) (lf 14594747181102) (lf 26080781446) (lf 26080781446)) (node (lf 63796915) (lf 27681397790) (lf 63796915) (lf 63796915)) (node (lf 102039) (lf 32244817996) (lf 102039) (lf 102039)) (node (lf 65400551) (lf 7330466055086116) (lf 65400551) (lf 65400551))) (node (node (lf 18969802318852) (lf 33337176140) (lf 18969802318852) (lf 18969802318852)) (node (lf 17205419660442) (lf 7895890450753576) (lf 17205419660442) (lf 17205419660442)) (node (lf 114383) (lf 16247770109988) (lf 114383) (lf 114383)) (node (lf 201993) (lf 16240641865770) (lf 201993) (lf 201993))) (node (node (lf 23532490375) (lf 7471614250740760) (lf 23532490375) (lf 23532490375)) (node (lf 27038279) (lf 17066889353270) (lf 27038279) (lf 27038279)) (node (lf 15194165801) (lf 34420670056) (lf 15194165801) (lf 15194165801)) (node (lf 216393) (lf 16244131530812) (lf 216393) (lf 216393))) (node (node (lf 14911036971) (lf 22568521758) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632262) (lf 25802348608) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16455422287022) (lf 17623360262152) (lf 16455422287022) (lf 16455422287022)) (lf 219517))) (node (node (node (lf 43851399) (lf 13219146793018) (lf 43851399) (lf 43851399)) (node (lf 10915272581735446) (lf 6415535471877160) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 65385173) (lf 16521161138260) (lf 65385173) (lf 65385173)) (node (lf 67498729) (lf 8176265381054500) (lf 67498729) (lf 67498729))) (node (node (lf 48049799) (lf 28505341012) (lf 48049799) (lf 48049799)) (node (lf 17062723119) (lf 12530331708462) (lf 17062723119) (lf 17062723119)) (node (lf 124647) (lf 15349989276714) (lf 124647) (lf 124647)) (node (lf 215327) (lf 8390121199556650) (lf 215327) (lf 215327))) (node (node (lf 14103629321) (lf 7050088977301528) (lf 14103629321) (lf 14103629321)) (node (lf 14114132549) (lf 17066890948662) (lf 14114132549) (lf 14114132549)) (node (lf 33481396905) (lf 6203737748031496) (lf 33481396905) (lf 33481396905)) (node (lf 217429) (lf 8598481338927166) (lf 217429) (lf 217429))) (node (node (lf 23802500751) (lf 23386938398) (lf 23802500751) (lf 23802500751)) (node (lf 11829656495364168) (lf 15418965672000) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 12955628752379952) (lf 17615845613582) (lf 12955628752379952) (lf 12955628752379952)) (lf 13770107686936))) (node (node (node (lf 44380809) (lf 14594341644352) (lf 44380809) (lf 44380809)) (node (lf 50687657) (lf 7471891276133416) (lf 50687657) (lf 50687657)) (node (lf 38427) (lf 15346759126024) (lf 38427) (lf 38427)) (node (lf 13378667733375068) (lf 11704606938150) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 79507) (lf 51182716) (lf 79507) (lf 79507)) (node (lf 25819968694) (lf 13767281774638) (lf 25819968694) (lf 25819968694)) (node (lf 28625445) (lf 16247773255728) (lf 28625445) (lf 28625445)) (node (lf 212269) (lf 8316592164207664) (lf 212269) (lf 212269))) (node (node (lf 44386953) (lf 14176633788440) (lf 44386953) (lf 44386953)) (node (lf 31329723081) (lf 15418152491066) (lf 31329723081) (lf 31329723081)) (node (lf 65918635) (lf 6907837511914504) (lf 65918635) (lf 65918635)) (node (lf 218465) (lf 8389851421921360) (lf 218465) (lf 218465))) (node (node (lf 8386960926004390) (lf 14593515615262) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 124627) (lf 8739907365280840) (lf 124627) (lf 124627)) (node (lf 34557252273) (lf 8315214016566292) (lf 34557252273) (lf 34557252273)) (lf 22591328286))) (node (node (node (lf 27694538374) (lf 14183106911304) (lf 27694538374) (lf 27694538374)) (node (lf 95803) (lf 7895065817026600) (lf 95803) (lf 95803)) (node (lf 8811378329097370) (lf 15352397864974) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34559082688) (lf 8601226896791590) (lf 34559082688) (lf 34559082688))) (node (node (lf 18979) (lf 7048439709847576) (lf 18979) (lf 18979)) (node (lf 36419) (lf 12806283359286) (lf 36419) (lf 36419)) (node (lf 27577895) (lf 67151420) (lf 27577895) (lf 27577895)) (node (lf 212283) (lf 17623907620912) (lf 212283) (lf 212283))) (node (node (lf 16105367754402) (lf 14588963235864) (lf 16105367754402) (lf 16105367754402)) (node (lf 5984586550283113540) (lf 16517672001594) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 122479) (lf 16236078462984) (lf 122479) (lf 122479)) (node (lf 219505) (lf 17624997619822) (lf 219505) (lf 219505))) (node (node (lf 10703754299202600) (lf 14183076237342) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 45639) (lf 14596199980108) (lf 45639) (lf 45639)) (node (lf 16271074901) (lf 7329778860313636) (lf 16271074901) (lf 16271074901)) (lf 33328787486)))) (node (node (node (node (lf 18098693) (lf 26218133550) (lf 18098693) (lf 18098693)) (node (lf 8527424342803602) (lf 17070915889182) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25473621) (lf 33093708) (lf 25473621) (lf 25473621)) (node (lf 16271600233) (lf 17615851380772) (lf 16271600233) (lf 16271600233))) (node (node (lf 55913107) (lf 14596229081166) (lf 55913107) (lf 55913107)) (node (lf 16794286651) (lf 14591110719528) (lf 16794286651) (lf 16794286651)) (node (lf 15491736383696) (lf 15348109172774) (lf 15491736383696) (lf 15491736383696)) (node (lf 197903) (lf 8316591358901290) (lf 197903) (lf 197903))) (node (node (lf 31050256007) (lf 12527378394136) (lf 31050256007) (lf 31050256007)) (node (lf 60658375) (lf 7895892329801782) (lf 60658375) (lf 60658375)) (node (lf 33483510503) (lf 34421718636) (lf 33483510503) (lf 33483510503)) (node (lf 216397) (lf 16383181627452) (lf 216397) (lf 216397))) (node (node (lf 8468585999) (lf 16515252375582) (lf 8468585999) (lf 8468585999)) (node (lf 8389164117101710) (lf 8458431312731200) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195757105) (lf 5992632319232014) (lf 15195757105) (lf 15195757105)) (lf 213375))) (node (node (node (lf 6977933276680327) (lf 14594750326842) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 50163379) (lf 8456229068233768) (lf 50163379) (lf 50163379)) (node (lf 59093657) (lf 28487252052) (lf 59093657) (lf 59093657)) (node (lf 128635) (lf 8317827504185380) (lf 128635) (lf 128635))) (node (node (lf 3361483273) (lf 30097326115) (lf 3361483273) (lf 3361483273)) (node (lf 17062196791) (lf 8738529486074926) (lf 17062196791) (lf 17062196791)) (node (lf 120515) (lf 16246161070122) (lf 120515) (lf 120515)) (node (lf 198949) (lf 8315767530480688) (lf 198949) (lf 198949))) (node (node (lf 14105727497) (lf 7894513913724952) (lf 14105727497) (lf 14105727497)) (node (lf 14116229641) (lf 7261199774810170) (lf 14116229641) (lf 14116229641)) (node (lf 8741766846058664) (lf 8174062599686152) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 213335) (lf 8601230118017086) (lf 213335) (lf 213335))) (node (node (lf 32124526247) (lf 24447577118) (lf 32124526247) (lf 32124526247)) (node (lf 54894281) (lf 17068232601664) (lf 54894281) (lf 54894281)) (node (lf 32409246385) (lf 7331837491841038) (lf 32409246385) (lf 32409246385)) (lf 14590446446616))) (node (node (node (lf 11279883) (lf 15418957792832) (lf 11279883) (lf 11279883)) (node (lf 65367721) (lf 7050091124785192) (lf 65367721) (lf 65367721)) (node (lf 113363) (lf 15349980363784) (lf 113363) (lf 113363)) (node (lf 13378666925963324) (lf 8174891259944998) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 113301) (lf 13764315331608) (lf 113301) (lf 113301)) (node (lf 98881) (lf 7895891256059950) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 34418287666) (lf 64344805) (lf 64344805)) (node (lf 203057) (lf 8317004481071152) (lf 203057) (lf 203057))) (node (node (lf 61170345) (lf 17062862821400) (lf 61170345) (lf 61170345)) (node (lf 8177644761352328) (lf 7895480549809210) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28628557) (lf 8385581150655496) (lf 28628557) (lf 28628557)) (node (lf 207203) (lf 17623916009552) (lf 207203) (lf 207203))) (node (node (lf 8386960790473870) (lf 24997032990) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6128983214411523140) (lf 8740319682144328) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 9023792654438576) (lf 17615847186452) (lf 9023792654438576) (lf 9023792654438576)) (lf 25007256606))) (node (node (node (lf 90761) (lf 17069305270307) (lf 90761) (lf 90761)) (node (lf 8471209515) (lf 13766476992552) (lf 8471209515) (lf 8471209515)) (node (lf 32817757) (lf 34418272276) (lf 32817757) (lf 32817757)) (node (lf 199555) (lf 6908254392180778) (lf 199555) (lf 199555))) (node (node (lf 84643) (lf 8455814603886616) (lf 84643) (lf 84643)) (node (lf 100933) (lf 7894517940256822) (lf 100933) (lf 100933)) (node (lf 62771943) (lf 15352410447934) (lf 62771943) (lf 62771943)) (node (lf 215361) (lf 34406430770) (lf 215361) (lf 215361))) (node (node (lf 16012837) (lf 15413596962840) (lf 16012837) (lf 16012837)) (node (lf 11688645605233732) (lf 7261750335934528) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 15195741743) (lf 8175849306094600) (lf 15195741743) (lf 15195741743)) (lf 213369)) (node (node (lf 32397157039) (lf 17069305270302) (lf 32397157039) (lf 32397157039)) (node (lf 6165082517612825622) (lf 27681397836) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271067733) (lf 6204153822991396) (lf 16271067733) (lf 16271067733)) (lf 51181598)))) (node (node (node (node (lf 10228231) (lf 26220206134) (lf 10228231) (lf 10228231)) (node (lf 47008405) (lf 30097326110) (lf 47008405) (lf 47008405)) (node (lf 25473609) (lf 15420844195918) (lf 25473609) (lf 25473609)) (node (lf 13237654830239832) (lf 15964957603876) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 109205) (lf 27700033614) (lf 109205) (lf 109205)) (node (lf 8740697655) (lf 15415744446504) (lf 8740697655) (lf 8740697655)) (node (lf 52837) (lf 15972892725286) (lf 52837) (lf 52837)) (node (lf 199957) (lf 8317003675764778) (lf 199957) (lf 199957))) (node (node (lf 8104935117636742) (lf 12802243720216) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8106588688450694) (lf 8459666921144374) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31333388969) (lf 6694807132445704) (lf 31333388969) (lf 31333388969)) (node (lf 215375) (lf 34420609084) (lf 215375) (lf 215375))) (node (node (lf 14910510631) (lf 12530312829982) (lf 14910510631) (lf 14910510631)) (node (lf 15187877453) (lf 7895893671979072) (lf 15187877453) (lf 15187877453)) (node (lf 15195230801) (lf 8174063404992526) (lf 15195230801) (lf 15195230801)) (lf 221567))) (node (node (node (lf 9293627404848132) (lf 17067437518906) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 48058007) (lf 6767928951204904) (lf 48058007) (lf 48058007)) (node (lf 8741146621743256) (lf 17072527568992) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 32831035) (lf 8389845516341284) (lf 32831035) (lf 32831035))) (node (node (lf 20574972553) (lf 30097850403) (lf 20574972553) (lf 20574972553)) (node (lf 8470158879) (lf 7472304398303278) (lf 8470158879) (lf 8470158879)) (node (lf 100003) (lf 34415137834) (lf 100003) (lf 100003)) (node (lf 208165) (lf 15966568216624) (lf 208165) (lf 208165))) (node (node (lf 31317118629) (lf 13214573690904) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877871624) (lf 8738943413551162) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 6203875186985992) (lf 29152811) (lf 29152811)) (node (lf 212315) (lf 8319481066606660) (lf 212315) (lf 212315))) (node (node (lf 23533014671) (lf 16517131430942) (lf 23533014671) (lf 23533014671)) (node (lf 32405562057) (lf 14595394672712) (lf 32405562057) (lf 32405562057)) (node (lf 34557255345) (lf 8317824551395342) (lf 34557255345) (lf 34557255345)) (lf 17064347627544))) (node (node (node (lf 10615537167) (lf 17068653080640) (lf 10615537167) (lf 10615537167)) (node (lf 127681) (lf 7894516061208616) (lf 127681) (lf 127681)) (node (lf 128735) (lf 15346492262414) (lf 128735) (lf 128735)) (node (lf 13449173378055230) (lf 16240104994854) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 16530967) (lf 16513104886808) (lf 16530967) (lf 16530967)) (node (lf 17070641) (lf 15416549752878) (lf 17070641) (lf 17070641)) (node (lf 62245573) (lf 31193878588) (lf 62245573) (lf 62245573)) (node (lf 199987) (lf 8388197859500080) (lf 199987) (lf 199987))) (node (node (lf 15490603) (lf 8458425944022040) (lf 15490603) (lf 15490603)) (node (lf 20748875) (lf 14593526114362) (lf 20748875) (lf 20748875)) (node (lf 32823909) (lf 7330462296989704) (lf 32823909) (lf 32823909)) (node (lf 212331) (lf 8601235755161704) (lf 212331) (lf 212331))) (node (node (lf 29647407) (lf 14182002491422) (lf 29647407) (lf 29647407)) (node (lf 29181184661) (lf 8741144315871304) (lf 29181184661) (lf 29181184661)) (node (lf 9023792384942256) (lf 8317000722974740) (lf 9023792384942256) (lf 9023792384942256)) (lf 26894700574))) (node (node (node (lf 27963497608) (lf 26894727240) (lf 27963497608) (lf 27963497608)) (node (lf 25684698795) (lf 17065010305064) (lf 25684698795) (lf 25684698795)) (node (lf 59095765) (lf 14523474927652) (lf 59095765) (lf 59095765)) (node (lf 206083) (lf 8597104265027626) (lf 206083) (lf 206083))) (node (node (lf 84517) (lf 7259958260816920) (lf 84517) (lf 84517)) (node (lf 5840188786643076100) (lf 13218600222774) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64872167) (lf 34418293822) (lf 64872167) (lf 64872167)) (node (lf 200005) (lf 8601228507404338) (lf 200005) (lf 200005))) (node (node (lf 28598821) (lf 17062863892504) (lf 28598821) (lf 28598821)) (node (lf 14919441935) (lf 8739493974675520) (lf 14919441935) (lf 14919441935)) (node (lf 32409245359) (lf 8316999112361992) (lf 32409245359) (lf 32409245359)) (lf 219513)) (node (node (lf 63275697) (lf 30089975838) (lf 63275697) (lf 63275697)) (node (lf 126681) (lf 17070915889228) (lf 126681) (lf 126681)) (node (lf 65399525) (lf 8174478674646052) (lf 65399525) (lf 65399525)) (lf 15415754145832))))) (node (node (node (node (node (lf 75399) (lf 13426113413166) (lf 75399) (lf 75399)) (node (lf 49114803) (lf 14596199980062) (lf 49114803) (lf 49114803)) (node (lf 126687) (lf 30097326156) (lf 126687) (lf 126687)) (node (lf 33354359) (lf 12116655366180) (lf 33354359) (lf 33354359))) (node (node (lf 76309) (lf 30115938380) (lf 76309) (lf 76309)) (node (lf 13081846043802) (lf 8739903070313512) (lf 13081846043802) (lf 13081846043802)) (node (lf 65119) (lf 15352403632164) (lf 65119) (lf 65119)) (node (lf 222127) (lf 13491852310570) (lf 222127) (lf 222127))) (node (node (lf 7394316839) (lf 7049401782529048) (lf 7394316839) (lf 7394316839)) (node (lf 30657317570) (lf 14592978753590) (lf 30657317570) (lf 30657317570)) (node (lf 119401) (lf 34418303056) (lf 119401) (lf 119401)) (node (lf 211273) (lf 34409577532) (lf 211273) (lf 211273))) (node (node (lf 89647) (lf 12804386476062) (lf 89647) (lf 89647)) (node (lf 6020685853485732878) (lf 15418957797440) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16524813913262) (lf 17620139024392) (lf 16524813913262) (lf 16524813913262)) (lf 212349))) (node (node (node (lf 43848327) (lf 16518894641206) (lf 43848327) (lf 43848327)) (node (lf 32795871380) (lf 33318563870) (lf 32795871380) (lf 32795871380)) (node (lf 31765017) (lf 15421649502292) (lf 31765017) (lf 31765017)) (node (lf 34559355625) (lf 8386959298296868) (lf 34559355625) (lf 34559355625))) (node (node (lf 40185479) (lf 17070935568468) (lf 40185479) (lf 40185479)) (node (lf 8740695583) (lf 6556823522405422) (lf 8740695583) (lf 8740695583)) (node (lf 117443) (lf 15348110221354) (lf 117443) (lf 117443)) (node (lf 220441) (lf 17620147937322) (lf 220441) (lf 220441))) (node (node (lf 14103629349) (lf 8738526533284888) (lf 14103629349) (lf 14103629349)) (node (lf 14114132551) (lf 16517134606390) (lf 14114132551) (lf 14114132551)) (node (lf 33483510473) (lf 7328538151626760) (lf 33483510473) (lf 33483510473)) (node (lf 211285) (lf 34423760956) (lf 211285) (lf 211285))) (node (node (lf 14914706959) (lf 15416541862942) (lf 14914706959) (lf 14914706959)) (node (lf 15187876425) (lf 8459668263321664) (lf 15187876425) (lf 15187876425)) (node (lf 12955629021876272) (lf 8315213211259918) (lf 12955629021876272) (lf 12955629021876272)) (lf 12803740038168))) (node (node (node (lf 52761223) (lf 25812572224) (lf 52761223) (lf 52761223)) (node (lf 93865) (lf 12529526402088) (lf 93865) (lf 93865)) (node (lf 42571) (lf 32245348464) (lf 42571) (lf 42571)) (node (lf 65918651) (lf 17624172911652) (lf 65918651) (lf 65918651))) (node (node (lf 8140307) (lf 32263437424) (lf 8140307) (lf 8140307)) (node (lf 25954186927) (lf 13217526480942) (lf 25954186927) (lf 25954186927)) (node (lf 27576901) (lf 15352406777904) (lf 27576901) (lf 27576901)) (node (lf 208167) (lf 6909217270168624) (lf 208167) (lf 208167))) (node (node (lf 31317118601) (lf 8739488605966360) (lf 31317118601) (lf 31317118601)) (node (lf 31329718981) (lf 8739493169369146) (lf 31329718981) (lf 31329718981)) (node (lf 62248619) (lf 6204150064894984) (lf 62248619) (lf 62248619)) (node (lf 213345) (lf 17623912863812) (lf 213345) (lf 213345))) (node (node (lf 32128196263) (lf 13768878748702) (lf 32128196263) (lf 32128196263)) (node (lf 43603) (lf 26876614728) (lf 43603) (lf 43603)) (node (lf 34557254321) (lf 6203739358644244) (lf 34557254321) (lf 34557254321)) (lf 26212366360))) (node (node (node (lf 45948551) (lf 25812597824) (lf 45948551) (lf 45948551)) (node (lf 65372825) (lf 13766463885352) (lf 65372825) (lf 65372825)) (node (lf 128715) (lf 28357195790) (lf 128715) (lf 128715)) (node (lf 34557248193) (lf 8317827772620838) (lf 34557248193) (lf 34557248193))) (node (node (lf 25461279) (lf 6415121007530008) (lf 25461279) (lf 25461279)) (node (lf 67470001) (lf 7894105623393334) (lf 67470001) (lf 67470001)) (node (lf 8601235784829092) (lf 31733897276) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 219447) (lf 17623370747952) (lf 219447) (lf 219447))) (node (node (lf 16105367754402) (lf 8458838260885528) (lf 16105367754402) (lf 16105367754402)) (node (lf 14651005515) (lf 15418160365626) (lf 14651005515) (lf 14651005515)) (node (lf 63036138) (lf 13487288907784) (lf 63036138) (lf 63036138)) (node (lf 211313) (lf 8601373730987116) (lf 211313) (lf 211313))) (node (node (lf 29647401) (lf 25802342430) (lf 29647401) (lf 29647401)) (node (lf 8600133718083732) (lf 17069306343496) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 8813030826419378) (lf 6203878945082404) (lf 8813030826419378) (lf 8813030826419378)) (lf 30115938334)))) (node (node (node (node (lf 5509637) (lf 15419380908078) (lf 5509637) (lf 5509637)) (node (lf 25146779283) (lf 27681922078) (lf 25146779283) (lf 25146779283)) (node (lf 126615) (lf 32245342284) (lf 126615) (lf 126615)) (node (lf 65400503) (lf 8174890991509540) (lf 65400503) (lf 65400503))) (node (node (lf 40184467) (lf 42793036) (lf 40184467) (lf 40184467)) (node (lf 17205014647962) (lf 8458840408369192) (lf 17205014647962) (lf 17205014647962)) (node (lf 115297) (lf 16385209064484) (lf 115297) (lf 115297)) (node (lf 206089) (lf 16378081343530) (lf 206089) (lf 206089))) (node (node (lf 24606232199) (lf 7893826718952472) (lf 24606232199) (lf 24606232199)) (node (lf 19172871) (lf 24460171318) (lf 19172871) (lf 19172871)) (node (lf 16267907625) (lf 16386969361516) (lf 16267907625) (lf 16267907625)) (node (lf 211277) (lf 34411153468) (lf 211277) (lf 211277))) (node (node (lf 8468586023) (lf 14178781253662) (lf 8468586023) (lf 8468586023)) (node (lf 7825252091006094) (lf 25802872896) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 123505) (lf 8601222870259720) (lf 123505) (lf 123505)) (lf 221565))) (node (node (node (lf 52240007) (lf 13426116558906) (lf 52240007) (lf 52240007)) (node (lf 10915271640894486) (lf 6767379195386920) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 56994457) (lf 16521161662548) (lf 56994457) (lf 56994457)) (node (lf 67498713) (lf 8317002870458404) (lf 67498713) (lf 67498713))) (node (node (lf 12527385519238) (lf 16522790363232) (lf 12527385519238) (lf 12527385519238)) (node (lf 17062723103) (lf 6768204634420270) (lf 17062723103) (lf 17062723103)) (node (lf 118467) (lf 14527771484202) (lf 118467) (lf 118467)) (node (lf 218399) (lf 8601227433662506) (lf 218399) (lf 218399))) (node (node (lf 6587435529) (lf 13214560583704) (lf 6587435529) (lf 6587435529)) (node (lf 10890807817) (lf 24460720182) (lf 10890807817) (lf 10890807817)) (node (lf 8742248285587656) (lf 11288263542792) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 218453) (lf 17618542561342) (lf 218453) (lf 218453))) (node (node (lf 32124526251) (lf 12806265531422) (lf 32124526251) (lf 32124526251)) (node (lf 11829658509417544) (lf 8742242753765440) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 32409246441) (lf 16236883769358) (lf 32409246441) (lf 32409246441)) (lf 21917374488))) (node (node (node (lf 52769417) (lf 14594751899712) (lf 52769417) (lf 52769417)) (node (lf 50687641) (lf 7894103744345128) (lf 50687641) (lf 50687641)) (node (lf 63003) (lf 14522662278152) (lf 63003) (lf 63003)) (node (lf 13378667733375036) (lf 12116923801638) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 95899) (lf 11565283687448) (lf 95899) (lf 95899)) (node (lf 25819968686) (lf 17065815611438) (lf 25819968686) (lf 25819968686)) (node (lf 30722597) (lf 16385212210224) (lf 30722597) (lf 30722597)) (node (lf 216365) (lf 17617733581872) (lf 216365) (lf 216365))) (node (node (lf 61166245) (lf 14588952221720) (lf 61166245) (lf 61166245)) (node (lf 8177645701663940) (lf 16517668313146) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 7330049980126216) (lf 61707947) (lf 61707947)) (node (lf 220075) (lf 17623379136592) (lf 220075) (lf 220075))) (node (node (lf 8385998717799566) (lf 15418152481822) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 108179) (lf 14183088299080) (lf 108179) (lf 108179)) (node (lf 32407659185) (lf 12114507882516) (lf 32407659185) (lf 32407659185)) (lf 26218093598))) (node (node (node (lf 73353) (lf 14595423774792) (lf 73353) (lf 73353)) (node (lf 8471737907) (lf 8458015774642216) (lf 8471737907) (lf 8471737907)) (node (lf 113245) (lf 15972886433806) (lf 113245) (lf 113245)) (node (lf 34556985536) (lf 17623904999462) (lf 34556985536) (lf 34556985536))) (node (node (lf 20003) (lf 11565293129752) (lf 20003) (lf 20003)) (node (lf 101059) (lf 13218587115574) (lf 101059) (lf 101059)) (node (lf 29150791) (lf 67216956) (lf 29150791) (lf 29150791)) (node (lf 220475) (lf 17624176057392) (lf 220475) (lf 220475))) (node (node (lf 12867109) (lf 8459662894612504) (lf 12867109) (lf 12867109)) (node (lf 11687544482993220) (lf 17067427819578) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 17075330667) (lf 34395420680) (lf 17075330667) (lf 17075330667)) (lf 199029)) (node (node (lf 25950510761) (lf 14595394670622) (lf 25950510761) (lf 25950510761)) (node (lf 61017) (lf 15420836846668) (lf 61017) (lf 61017)) (node (lf 16807945813) (lf 8174203796737060) (lf 16807945813) (lf 16807945813)) (lf 33337176094)))) (node (node (node (node (lf 18106885) (lf 26218134574) (lf 18106885) (lf 18106885)) (node (lf 91813) (lf 28486707230) (lf 91813) (lf 91813)) (node (lf 23374409) (lf 8740320487450702) (lf 23374409) (lf 23374409)) (node (lf 13237654830239832) (lf 13078728570916) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 78485) (lf 15420862808142) (lf 78485) (lf 78485)) (node (lf 32799291) (lf 8459665042096168) (lf 32799291) (lf 32799291)) (node (lf 17622443342040) (lf 28363487270) (lf 17622443342040) (lf 17622443342040)) (node (lf 203023) (lf 17617732009002) (lf 203023) (lf 203023))) (node (node (lf 6415535501558918) (lf 12527378918424) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 52792967) (lf 8458842287417398) (lf 52792967) (lf 52792967)) (node (lf 32407670473) (lf 34422242926) (lf 32407670473) (lf 32407670473)) (node (lf 218445) (lf 34414305340) (lf 218445) (lf 218445))) (node (node (lf 14911036943) (lf 17065010286622) (lf 14911036943) (lf 14911036943)) (node (lf 107089) (lf 8739906291539008) (lf 107089) (lf 107089)) (node (lf 15195755089) (lf 6203738553337870) (lf 15195755089) (lf 15195755089)) (lf 215423))) (node (node (node (lf 70153) (lf 15418170064954) (lf 70153) (lf 70153)) (node (lf 48064167) (lf 11979770059816) (lf 48064167) (lf 48064167)) (node (lf 65385161) (lf 8742247048732768) (lf 65385161) (lf 65385161)) (node (lf 33356411) (lf 8388196248887332) (lf 33356411) (lf 33356411))) (node (node (lf 6565385) (lf 30107564128) (lf 6565385) (lf 6565385)) (node (lf 8471207455) (lf 12805209617454) (lf 8471207455) (lf 8471207455)) (node (lf 120483) (lf 16247771682858) (lf 120483) (lf 120483)) (node (lf 199973) (lf 13080339183664) (lf 199973) (lf 199973))) (node (node (lf 23800925861) (lf 8457463871340568) (lf 23800925861) (lf 23800925861)) (node (lf 5912387943877872708) (lf 7472306008916026) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8742248285573288) (lf 8314800089090056) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 214359) (lf 17623911290942) (lf 214359) (lf 214359))) (node (node (lf 25682075279) (lf 14180660309022) (lf 25682075279) (lf 25682075279)) (node (lf 32405562063) (lf 17068233125952) (lf 32405562063) (lf 32405562063)) (node (lf 34557255401) (lf 8176262428264462) (lf 34557255401) (lf 34557255401)) (lf 14594741413912))) (node (node (node (lf 9364133860875275) (lf 15419385626688) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 65367705) (lf 13216708067368) (lf 65367705) (lf 65367705)) (node (lf 113355) (lf 15972884860936) (lf 113355) (lf 113355)) (node (lf 13449173917031518) (lf 8315628749348902) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 57750676) (lf 20421032984) (lf 57750676) (lf 57750676)) (node (lf 8740698673) (lf 8459665847402542) (lf 8740698673) (lf 8740698673)) (node (lf 61196997) (lf 29980392508) (lf 61196997) (lf 61196997)) (node (lf 207153) (lf 17618538891312) (lf 207153) (lf 207153))) (node (node (lf 61166217) (lf 20433639448) (lf 61166217) (lf 61166217)) (node (lf 8177645701663880) (lf 7895892866672698) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16806894157) (lf 17615038731272) (lf 16806894157) (lf 16806894157)) (node (lf 209251) (lf 17624184446032) (lf 209251) (lf 209251))) (node (node (lf 90673) (lf 24997557278) (lf 90673) (lf 90673)) (node (lf 6128138514200037396) (lf 14595405162568) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8495820645179568) (lf 16237689075732) (lf 8495820645179568) (lf 8495820645179568)) (lf 26221245470))) (node (node (node (lf 107145) (lf 17069316567112) (lf 107145) (lf 107145)) (node (lf 7932237339) (lf 14591099705384) (lf 7932237339) (lf 7932237339)) (node (lf 24422989) (lf 15346766466084) (lf 24422989) (lf 24422989)) (node (lf 199939) (lf 7330466860392490) (lf 199939) (lf 199939))) (node (node (lf 85667) (lf 8737289582694424) (lf 85667) (lf 85667)) (node (lf 11428729413) (lf 8457467897872438) (lf 11428729413) (lf 11428729413)) (node (lf 64869095) (lf 15972899016766) (lf 64869095) (lf 64869095)) (node (lf 217409) (lf 8316592432643122) (lf 217409) (lf 217409))) (node (node (lf 28595749) (lf 8742237385056280) (lf 28595749) (lf 28595749)) (node (lf 11688645606021700) (lf 7472856570040384) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 17074802223) (lf 8386955540200456) (lf 17074802223) (lf 17074802223)) (lf 214393)) (node (node (lf 63267503) (lf 26876088350) (lf 63267503) (lf 63267503)) (node (lf 111315) (lf 27681922124) (lf 111315) (lf 111315)) (node (lf 13097123365570644) (lf 11704338502692) (lf 13097123365570644) (lf 13097123365570644)) (lf 42794014)))) (node (node (node (node (lf 10231303) (lf 14182432414774) (lf 10231303) (lf 10231303)) (node (lf 64317093) (lf 30097850398) (lf 64317093) (lf 64317093)) (node (lf 31769177) (lf 17070111649870) (lf 31769177) (lf 31769177)) (node (lf 25854794584152) (lf 16239836559396) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 8139287) (lf 27700034638) (lf 8139287) (lf 8139287)) (node (lf 8740697647) (lf 8742239532539944) (lf 8740697647) (lf 8740697647)) (node (lf 6381115388755739682) (lf 16247770634278) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 211225) (lf 17618537318442) (lf 211225) (lf 211225))) (node (node (lf 8104935922943110) (lf 7260782894543896) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 102985) (lf 8741141899952182) (lf 102985) (lf 102985)) (node (lf 33483510501) (lf 6905913366551560) (lf 33483510501) (lf 33483510501)) (node (lf 216399) (lf 16386939738172) (lf 216399) (lf 216399))) (node (node (lf 8468059663) (lf 12805191785502) (lf 8468059663) (lf 8468059663)) (node (lf 13040393801) (lf 8458843629594688) (lf 13040393801) (lf 13040393801)) (node (lf 15195230769) (lf 8314800894396430) (lf 15195230769) (lf 15195230769)) (lf 26212318232))) (node (node (node (lf 9293627408781830) (lf 25007290426) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 64843431) (lf 7260510164118568) (lf 64843431) (lf 64843431)) (node (lf 48733) (lf 17072528093280) (lf 48733) (lf 48733)) (node (lf 33355379) (lf 17623367602212) (lf 33355379) (lf 33355379))) (node (node (lf 40185481) (lf 30097850435) (lf 40185481) (lf 40185481)) (node (lf 17062194735) (lf 7894516866514990) (lf 17062194735) (lf 17062194735)) (node (lf 8530729332999330) (lf 34418283562) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197927) (lf 16241447172144) (lf 197927) (lf 197927))) (node (node (lf 46486183) (lf 13764316401688) (lf 46486183) (lf 46486183)) (node (lf 28104298181) (lf 13219136569402) (lf 28104298181) (lf 28104298181)) (node (lf 6525512327493358634) (lf 11425702497288) (lf 6525512327493358634) (lf 6525512327493358634)) (node (lf 215387) (lf 8389849811308612) (lf 215387) (lf 215387))) (node (node (lf 32123999911) (lf 17066889341982) (lf 32123999911) (lf 32123999911)) (node (lf 59089609) (lf 15420031539272) (lf 59089609) (lf 59089609)) (node (lf 34557254377) (lf 8388193296097294) (lf 34557254377) (lf 34557254377)) (lf 17068642594840))) (node (node (node (lf 9502945590383622) (lf 25802342435) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 86681) (lf 8457466018824232) (lf 86681) (lf 86681)) (node (lf 114331) (lf 15346760698894) (lf 114331) (lf 114331)) (node (lf 6885977045520137278) (lf 34403285030) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 16530959) (lf 17062862797848) (lf 16530959) (lf 16530959)) (node (lf 21998972991536) (lf 17065817206830) (lf 21998972991536) (lf 21998972991536)) (node (lf 62245541) (lf 31197024316) (lf 62245541) (lf 62245541)) (node (lf 205107) (lf 17620149510192) (lf 205107) (lf 205107))) (node (node (lf 28079659) (lf 8739900922829848) (lf 28079659) (lf 28079659)) (node (lf 28088907) (lf 14593526638650) (lf 28088907) (lf 28088907)) (node (lf 32823885) (lf 8174887233413128) (lf 32823885) (lf 32823885)) (node (lf 201071) (lf 17623922301032) (lf 201071) (lf 201071))) (node (node (lf 8737021481) (lf 14594320924702) (lf 8737021481) (lf 8737021481)) (node (lf 29718055573) (lf 15420038889544) (lf 29718055573) (lf 29718055573)) (node (lf 30729779) (lf 8317825356701716) (lf 30729779) (lf 30729779)) (lf 51157022))) (node (node (node (lf 13380115) (lf 26894728264) (lf 13380115) (lf 13380115)) (node (lf 25684694683) (lf 22581123112) (lf 25684694683) (lf 25684694683)) (node (lf 115421) (lf 15348108648484) (lf 115421) (lf 115421)) (node (lf 208131) (lf 17615852953642) (lf 208131) (lf 208131))) (node (node (lf 10280713976038404) (lf 11977622576152) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5840189336398889988) (lf 7472855227863094) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770887) (lf 16244131538500) (lf 62770887) (lf 62770887)) (node (lf 202053) (lf 13494536666172) (lf 202053) (lf 202053))) (node (node (lf 28604977) (lf 17062864416792) (lf 28604977) (lf 28604977)) (node (lf 14918915655) (lf 13769697693760) (lf 14918915655) (lf 14918915655)) (node (lf 32409243343) (lf 17618528405512) (lf 32409243343) (lf 32409243343)) (lf 221561)) (node (node (lf 16518490709160) (lf 32241653790) (lf 16518490709160) (lf 16518490709160)) (node (lf 111255) (lf 28486707276) (lf 111255) (lf 111255)) (node (lf 65399509) (lf 8315216164049956) (lf 65399509) (lf 65399509)) (lf 15419379335208))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f347c71e487c51b1c5e61b146031778601181c5de181471f246871d24dc91624d463b17886390b4c1f20b4472324687211c6c91a1c6472724687251cac91a1ca5a670b39a6510ac1f610a5acb07c9ac96bbc1f26bb60cb006811e0528185801c8fe80160c723f892f245886224b60c3245886624b60bf23f8916218877a24a47cb21689021e4813a1f260bb1d48aae7aa60b7189876a1ab47cb2ff87c982ce01a30d495b26a8c062568a6182bc8ea31b8c0e82260ab2409fea06b60a70969bd1828cf1a38bce9e38b609f3978f197e6c6167bd86727e68e217e7df9e19b609b1e0809e061881a1ab608b20fa089825cc1230d60933c38ca1823c916335892d822e03e32860873ba8c2d341cd0616f60832878c3d385cef2385607f30f8ee63c8cf262438f2232c607b321890e15a8c1632c6007245a00581dcc1230f47af1e387ad81cc91624b606f3b38b5581ac5ee7a046771858675819c5ee19b4cfb0028e8633e6063269897d817deca1a9605b0fb878203e60572068185397ce9e3974e333c98e317d4c1f27d4605315fa049813dfc63b34ed33b58ed1812c20e11860471d99ef180fcc363c3e03e3c3604380a8c35803c792240813a8034e5323c8e5180fcf123ba4e5331b8c0e1e388322f98e5180ec8b222d851580dc78e2f987b180cc0ce03e602f2458cce8014e531ec8e523978f123a78eea3ca8f1a30b8cae2c88c9980adefe3ba4edf0218019376cc0e7e54dc71e48edd13cc45a13c8dc63c48dd9809c78e17b87a9808cc6e7ed4dc33c98dc17eec9027ee601f0498019806dfc63b960171858e673c98e661fa6013100845937fc79237f600f21787c937ccdf637c600b3cc8e3f3b58e3d801c78624c60032118a1230f5fb31ac9fb17f4c90e1619fd17ffc83a1d589217fec79a2365fb3165851614684227ec5faf24588667eb5ff71dd87257d9c7927d94d6337d8d617fcc45a372cef23724d473bc8d457fbcaae7b55feb04a80197f9c4021455fe30d19d817f7c7921f247c31e487c13a6ce9e3a65f6f2a08b5e7db4bfb18b88212fccbf22fe897d7f6c40e1435fd710385157f4cae632d5fcf23f81ad374cdf63745f8f7e38e517e8c9162199fa17f2ce8a7f1cf263c85fc32438c161548cb17efc12e06b5fbb04c81ad7edc90e305858232c5fb30b1897d047c11e0065faf23f892d7eac6261ab5fa73c48f0d7e8c8fe332892d7e7ce527e6cf123844e573bc8e557e5c90e31b9f8632c9f933c39f8f3c48f297bedefa3c34d5f3a78d5d7e2ce9a3a78ef97e1cc6e3284ad72458ad57e0c85624087c57dfc37e6aa5f7b01e8d7f35f8f023444a0b2828a062085f772a58b0d7d0c1ee2829f417dcc9a62b44d4b3a78d490b5c9a629841ff07c82d5076c1da07f5f6f2698ac17d4ca8e0b44bc72e18acd120c1f62f184827d482397dacb8626989f60a08a617d9c8fa1f25f4f0b39a667d39b060c09ad17d8ceae35a5f5b170827e0d883fd7d3df4e7d68acd7d7c43206b5f5b2e39b0d7d5c62e00645ff17587a617f5f5300384297d3daba0b39a660bd9ad17d2cb1e2985f4721588217d0c06608e5f3f2a08ac57cec1a20065f370de805a0b4895608f4d4f068851533bccee00242cf0b39aba3539ad20b39aba0bf9b060b89a9e36dca8e2b44da736983d9353c9be6c182fe6b44d3734d8f0236d4d0f3438d4d081c1ea26f8205183c5de1835f3301988217cbc05a08d4ec307a82053abcf0235f4d0324f8d023ab4d673b08d657caca862a288d9369cd7e3c08da5364cf063645f2709b81ea0d4820625182d136fc1ea271820533dccf636f5edb06785156c2c5de27286056bdc5de272860d6b2ca8e0b55a4f07a89b20814dbb3608f0636e4edf2158dff24087c933acee237f4bef0d582c90b3c2927b29af607a8206110842e111894626089be6939aca6c29ad26c180fe1e981e62ef8c962fb8ede33a8db610284da13984de6a79ae60d582cd7b2c1ea272820535ccee235c5aef2a782d56aaca960b44ad723e885224a4acf2b389462b55a97078803e0cd8211354cf263545a3b27a8a5d342cd0a7b25a371d38a127a5551f00e89da0844e1b550953e2f9951d342ded62c89ed90b6ca8e0b643433428342692833e6aa43430d3834268d4d0b6a59a3a0d19aed341ceee3bc8de929cca724c593ea28593e51f9cef63be8d063428e1a35286761f981757c8cef67c7ced63865f1b24588621df892929cca724cb8a124ca4a732868a1e5104a6f29c894229b5f17095824669a5f132458866330892d7bcc91a7bc5f0f2a682d17c2c51e1accc8e322897d1a9c6b21fd86a57c1c19a0065f033a39eff3c48e517becf123a35ef71ae86dd7bcc6261c94b172a582d92c4cb162558b117bbcd5e3a78f35390c2ca0b4819e2a68dfb2a788d9144cdfa3c18e41143c512235850d7bac9d229e8af57b9c39208f5ee32138c357b7cb2e2c99e3121fc87e4f29752072927121fdede50d81c64b847d71e387d621f87b17b7c1d207391bd) (ReplayFast.packedGroup 6 0x1ab62d30b48a962a38bb18b3c95629762cb26982b182adf0682a62c7033801935ec1da2898e7a35e60f717b88e27bd8e2283d62c33218f218afc08a7c162bb03e878218062b71ff881a1aa62b318d80d21c762af495856648b6283028a2818aacc363c38ca98a9ca2601ea2a33478eb13c4c74e1ae86163c4629f1dc89318a6c8322119285867e19e30f6297242a0158a4cc7a2ab8ca58a3cc6e104628b06781ad8a1cabe3296283295a27f1e086a589bcc12303965d596d3aa49481ca5b255d30b782fa0bd9d1955ac2ea0bb9d7d555d55655a858615c935d55ad33a15d954d555cd0e15a85824cf4e6339895d259685725554e63343956a1599351343c57a158857e4eb4c3b20fa26d1edc78e1ed8e4e3989efe3998d0e3ba81761958c39876c0d603e5227489963d3bfccba1f5e01a30f47b71e387d61eda27e05d8d3e3438e663bfa1d989fc64a1988e663b98c3989eccba89ddfca24862731c08cbd89bc83221392c989ac8ee1ec626723887b1898d2d22109849897c1ca510625b4bd81ca51252274df81ca48962570ba82f673f61e387881753c8cf222486253238a165893d892160944d892c5ee1eb62477e3a021890c8f223d97f988fcc6e88ee0b232c623748681ca4dc62333038c1258d622f3a6892188acc36889df8a24862233038c1248b621f3038c12591621b2f9a165885c5162f3850d884c9460b45fe71719fe5374cdd23ce620f20ca20b2f988f28596207806a079002cd020108009880dfc681e5ff33059ff23cb61ff18987661ab49271fd892587ec60e1a74f233c88e8987dcbe630d61f321b8a4e1a7610720ba10587bce0200261eb26c827a3b061e717988d9878c06e1a961df31b8be610461db1918c39875c5ee78461d30b18519873c86a87061cb26e8605871c9c218188fa7c6463b18e8821870c8fe81c61bf3c28c993b2ceca1b961bb1b9a1b738b8f3586cc7aa80ae02a30b61af31e8e6986acaae869ce1e1b961a339f8c3d867ce063be4f1f051a02230587ea3cb4ddf3778f1d358cd623bf60d704c885e835619b20586ad865c6261c661931ae8e69863c61654760fb238882a1d285ee83e618b034801937dc05a37d6187287a075860cc16838617f22a81ad85ece3e3a5617726b860d85cc18685bc14e832616b38f8f3232e616781087b1858c13a1f1615f8278c99856ce221bb615724381423058e063cd8cad802c7068028cad854c6e62258c99853c44a06b614731b8c0e8514bfb0158bf9852cc6e32b61472b88cad850c89632b61173038c6e1fa8e063cb8f163bea11584fcc6e84ecc0e32b613714288d9104dfb68069f7d055c1561046133321a12f3038cb184ac6261c761271858709848c8663308935847c8fe7c6611b2a08ad13bbc15a3bb611732b8c2e3268ada2838aa22eb61132198cc2249610f31b8c997c0df021ea610b028886e296a0b5841c5ee1eb86da840ce2a39660ff1c4a00a32d60fb1eb9efe83dce8e2485f9f23b85ee7e787ad83cce6e3cd60ef04e8c0583ace227bd60e7303a0e331b8cb1837c08a00660db3358935104c41204260d724087c67f7a0d32708605833e02a1ea609b219a08b23f8929814c3e203e5fff2388be62489f021ec4cfb33e8e757fdc62239d5ee726b86056aace7e6aa9ee617a8bd21f35f372a581fd7c5cbe67df5ee72848c416aace1639f8a1219b87e230f551f1ae87053c9c57e32e4f132b887053c1cc6e7f4460b26b86093c0c6261a7405301488213bcc9b626e8c66205869d3bbc1560064ee31ce8aae3b5c6da1c18ecb38c8e1d3aec8ea82247e721287e5390c1f23904eb721ca0993aacc168144ea72469ff53a8c1f27cd4e9f07c9aa93a1c2527c54e83096951d37dc1ee7b944070798405102c1e610242130778211085c1de08542c307882c117ec5d617e47b71e387b51c2c90a1c247b31e387b11eac78e1ea4923241892132cc90e32c41c324481c132dc90e32d4caf2438cad32fc90e32f471724287151c4c90a1c4470724287051c3c90a1c34ddf37d8ddd39bce9e39b4e073a78e05346cee23464e733c18e7133bcf0633b4d3b3c18d3935bcf0635b40af3b580ad38aced638a4d9f3b58d9d1facef21fa4e7f3bc8eed29fcf1229f4e0b3c48e09388cf123884d9b3c48d9939acf2639a4dd73c98dd5378cde23b24e7b3788eb5392cde23924e033788e01188ce861884d333a18d31347ce863474d2b3c08d2929fceba29f493f3a9893d39dceaa24f4e733a8893d228ce7e2284e6f3a088a139ace762284e0b39e88a11face6e1fa4e0739c87e9349ce6a1fa4623382862133fce0618840af34980ad002ccfe0024cf333c80097e0c9067ff4cbb2438cb97dfcc127b84a071e49f81120ca061205f2f07b9f2d7c3c1f27df42db07c82d92f3c1f27c34b1707c8b15182c5de182479b1e68bcd042c79e042423b07b823908fc1ee08f42cb07c82c924cc91624c492b2458929249c916249423707b823508cc1ee08c422f07b822d1f3c792)) (q (ReplayFast.packedGroup 6 0x62d9a0e68699e619985325395a2b2e68b866499a2a0c099e5651d89a2e69946649824a62d58af63a88be22e842e3b0a212147589b62698ee644825a625589b91c989a09398ad91cc24a099993991bc40e168641f10ca41d51bd46e91ad8ea16a88be2299f5e90a63ab8eaa405919c23225582d190ac8be22e8516147847290a598f66382f666d645b66999260bd99e551be45251ba45a22f88a6316945a918c44206b645b13189169169326917c1c6479645b073a44b074919d51bd8ea912a43a66999e60ed85320bf82e20bd946e68a997e64982c6915c9be2b4644b16a8916336a3b365199a60918252095992662da42668659ab07ca44a07f58eb16a98ea16684962458cda66a5a2f0b7990566ad9aa16a98ea16783ee91459ab16a98ea1668492125846a1678916338a4568ec83560dc80f224699aa67998e6683997e68b84e61be923e0719395915c5aa63a859a2458496338a45367985ba669644f67399860be99052efc80a2048bbd912c96a0066447679997e0ba9925907c8be22981ad8dad9e665f82f268a58eb63aa36a090a41e67ce44667c9aca65682ea0819909911c2f20c0995a642a44307fa43f2518ec1907c5b263ac5aa66b98ea8ee636b16aa36a7da99ad8dac5aa2459f6a67e8cda13084c6149a369101c2fe0b884057dae3ba123a3bd68ce41e07658eb124891663a9a32073855e4ba5a33468854647158eb24581d2071939e151943d36ec2aa7da8b5e2e183fe03883a92efc06a006440767c9aca656421763a99aa68c99466399a2e03f8bbe00f89e21018dba085643b16a8916336643711c85a190cc47227d823190bcbbe1024fff3ff8ffa3b760f7211a0f5909c9b2909642b0dd85a1909c2a23b063f30a3a3f1908c0760468d3a345641f3478d75906c9562b264178ea85d22e580f95b8d9865b8a41666963ab8ea98ae09799118eac2628ea641727da40d904ca0208e63cf8fca3cd668c242649824609899468fc9a195b8d98a668999a32596e1903cb7e0b556e390395d65b885824ea640f903965e1599455903c57615a9381902c1ca3d5422b257822a006640763f98a20999991900c9f608e63ff22f88a685363fb4ef85ee4ec63bb8f0a3fa8eea3ae4f463fb8f0936257ea3f715d95c18fcc9f68fbc04e08e63b756d935607291fd8eac26a62563a38e3a3a28eaa3b58faca0208c63e7016822d8e8e3e68e3e3a28e363e78ed938a8f8c5865a063df8f7992a628824a63f63df8f7824609498958f7d89a09798ed8edd58e8ed9fd68f7934215493398f7c55e16095518e3e38e55b855e4cf638f15085464d6555b555935a8e395597f5c8be22e9fd58f6d906661824664c63d7013823551cc9f608d545b516947263b826264e54730958246644545b63f999209399294cdc03601e530b4cd930a4c1858251653374cd947215e948d4c2c58615f930951dd30651981ca472530f122930e51d930a15d948d8f4c63e1e263cf2d783a58f2df628e463c720e96ed8f0e3c21578552151935d8f0e3c257685424e163c314e854e4eb63bf524a3be4c4857653263bf15085464cd63bb160856a4e263b7557934215d958d8ecc36e167638300ea3818ebc5665a063ab15b85724f463a728082358e8c55a155853e4eb639f2cca39b2748a258e5c4fa166639300f834a8e0637f8df85a18e3c56655b547715a856614e933612c93d14c3d30e51d94a5524d4924c3855e5294b5f27a891a2a08b5e2c2638b33899258e1cb7e338638327882118dfe37e167547716094758dfc8be22e840e147637b52e94b28ddc73652b4dab3468da98dcc212289a36f39e8d8d8dac916527930e07291d18d9ca027cb63630de82d18d7c066016871d8d6c38a0b4635701e8e0234863532bc8cb58d3c6161cf87095f8c1ca07392655e5d7965e0873e5f857771d497755dfc73a1d0977d5ddc7461d597755e5c7361d2979505ec04a05e80a58d2c09e3ad8186290881a18386a18d1c83a1cf89218d0c83a8cfc8ea248633b1d18ae21f68cae1f787e2248a17a1c147db3cc8f3638f8e9a1c187da248616b2b88f12305a16985cc132240885e1f19fde2708606027a1711a5c9ae1a58605896ca1628494d961de25a61d63370d782d18c2c1321f160f71d2a0f569ec65a5e05a5369e8262095826a6945a7b8c282660939a798c2e30a69663338cc9d1670e82de75e63338cc82e20bd9bf98ccdc1e0ba9cf18cbc0e203c871d8cac83e1d4a2298c9c3fa1745d5775582ea71f63230938256703631f0728f7547ad1ea07293298c6dce670482ea75b63178c5a31a71282fe70b631b0bd82fa78163177049d9a0c09d6d8c4c24e0959c118c3e22630f630b0969bcd37dca0237d630723e885281c61ff295a1fd8c0c8e624862ff239875224862fb239874a24862f707b81ea0ac62f324087c1079c1de079845d8bbc9028a262eb225870586dc6ba2b886e686d8cad8b9c8b222d85198b8c78229586ad8b7cc6e30da01a32b62db2a286c58b5c856) (ReplayFast.packedGroup 6 0x913826e0bd8302666426f63f82fe646422b47e822a0778d6a0d78bbe2da98ea09b88be22e88a606b812e049835a0069316037804e03ba3da51683de10c84d60bd82fe147851664e98ba6468386101991d4c5d1fa077835e2ef8b6a8f7843290a51fb0778d6a0d78bbe09b891652e891a52c91fa8dd83dd47ecd6a2ef826e24594ba4c488121fc80ee07291d604b818508ac1de35a835e2ef826e246998663f82ea0c0994e6669f520c3822a0dd83820e1992a632999e278803e47e98a28f7802253294b20848ae21be8d8252f83de35b8b82076899266451fb0778d6a0d798fe66182ea65383026669f5208a838666783826328bbe09b891a4c594b21be91f94c5c1de0d798fe66182ea65383026669f5208a838666783826328376516840647ec0ee0f7440735a891a24586fa4ee972607292628ec84c68e1422b0778d6a0d798fe66182ea65383026669f522ef8b6a0b198ea09b88be22e85162038416106840647e801a033822a8f3804e516422b8f7a40608aa06147ed4ca4c4858251e4dbb26e860d2efc1de0d78dba66198fe0ba83026538bbe6664dbb0d78dba64182e20bf98f62ef991936ec1de0d782f60b7a44e6558bbf7d49aca1659fd52dac59a8ee880d101d0d23ec858240d426f0908d6a22f88a612f835a06b8432049826e07788be22e85167da840509bc8be22e859a16898ea14782c6006808a09b440722f88ba66b998a1458405203d90a66b82f666243df663990d0dbcb022be897d0d7c8be229a4610d6c91642ba40a3ec426f22f88ba202881200681fe0b4851690a838201a421753094b62f994c5077c91609b830e07783620db83720d683ee0f9931610b8442111859a114849633882150d6c26e0f9835e09b81de0dc836e0d5836235a835a0f78b6a203a44636e80f22ef4dbb24686fa52c98ae03a9899203c26e07783560f7880e5184bbf65882ea66d4b6b2ef98c50f7c26e077835663d99060bc991a0f7880f2e3a4450f7cd6a09b81de0d5836e62e83720d6835e0d8891a24580f203a99266438ce21be94b231698990d7c3e209b435b67599720ba991d077c3de09b830e0d6824209f82920aa82a664d990a67b98aa0778022264946d0d6c26e0fb8d6a2468b6a245835a5c993ba0f799fa33884c607292610d6c3de09b880e0d698d60d799f61be80f267a480f66b88be22e851a67c43df038880e35a8b6a24683de5cd89165d6826e0fb97661d180f2636480f35a8b6a55683df2da83de14d826e35a891a22f88ba203836a0d9835214698c665c91fa4d1857665f93ba2e886fa658480f2da853622f88ba203a3ba9078515203c536203881290784850f7c3de2dac3e609b43df09b88be22e85360ad851a0f7880e204a3ba8ef95a2121849610b8b6a0ea8dba03798a536ec2b60ba82f26468dba03798992dac2b624595da0ba82f26468b6a8e255db64c9906518824e2d799bd568cd6a09b88be22e85360ad851a0f7836a0d98bbe47e84e267583ee4d1955b06f93d14d1c91a15d93ba2b893c547ec1be4e24bbf63482ea0bc98ba08198e10f7c2420f79f6909bc26e22f88ba2ef8536146a3a21228d0f555955a6848d0e15b95d909bc26e47e934603898e547ec0e2635426f2ef91fa568826e68a994109bd1fa2ef891a2c49946518826e65683fa8df426f0cd993e0bc993209b990564fd94664f991a09bc26e686594365c99d60cd82ea0bc99426479a1e09b8205568cbbe4d1995a685891a2de8b114d1cbbe172a37d47ecbbe90e9f627d791fa1be93462b895a22e38ba268199620bc99b54d1cbbe35a88be22e934656355a32ef8d6a22f88ba56093470fc85ca14699f266b51fb24688be24588a64d195a20729fbe47e5f5f2ef99fa679997e8daa37e0ba9f5e649643b2468b126518b7a8da5f632ef99f665c99d68df82ea0bc991e6879f5f26f83f23b05a2b0d1997d686c91a280a43e2c65a170d199f5684d55a34395564e14bbf2ef88be22e88a662c82c9683d7564f381ca49d596f5db8af25cb59472468b6a2c459134c494ba07291d52efcbbe64484729194bbf0388bbd64ec4961684bbf0b4896a07c8bee13e88be20480ea2ef812604259130fc848e16858ef7d4851963ac8be22e98df07d81f2147546351899560bb99cd518c2ea0c0996d35ad4629148d6a130a4393a0c1de3a058bf1058109518cd6a12398ea16a88be22e88a606b946210c85a214558b37d78515629d8a6641824a64c546f3a09f620764d6b51b80ea51b98ea5188d6962bc916625cc5a338531722f88ba10b9315518c8be22e88a606b84324c5c5160d5851d35ae46a51b85aa20287f20ff80f203898ae6519a2a1ab9a0e2e38b7a62c8d6a63b9912625990e62e9a1a6474d6b20287f21ab899a0c099b662980220768d6a35d8eae3479316199993a637a3926855317246931651894d201e80ba00e98bd62cc80a1fc86ae64f9a126879a0662c98e2686c6660d29461683d46e16a80f220287f20ff98ae91a994668a86ae))) (q (q (ReplayFast.packedGroup 6 0x20f8be661da0b28085fff5119ffe12d92f17ffc1ca61c5fdf6c287cd7f5c09e21c9fc3024a0c97a1c87202780927a1818533ec08e1a946c318b893d101c19e1638405187c08e1ab461b1eb811604480821fa87aa1af86c2187861a2fa8bda33e5fab21887627ea5f9f2f48be666f95c96efdea66ef87a679d56d72ad8abe5b55f972138c3d77bcabe2ad9445779cc2e3c3cf0e3264e0f1ae86163835cf71db8b0624a87f61c95b4f708956a73d5b3f6d79b3e0ba9b4d740dd0274a9dee1399e05740dde674684de7405de713a84e27795f6b17887962085a072ad8b513fec83268142d70b589a69064f9b3e681ce3fe5f637d89dce2e09dd97d8cb962e29dc17d7c7fe85b5f47033822262a414b10581497c8d1420738fc97b3c9462558a69052c14a0425c1775c9c160c09da97a6c14e01a5e873108872027a0ca25489621838a628ad5e830fb87768765e0317b8a1e7a05d9375c9d861e99b9d763dd8e16d85b275c9d761b59d7d763de0216e9d9276686d67635e037819dfe1b59e01646c7f681558ab18b8069310c09e64698a924fc6ae85d86a11dee07224a877a33540831e388ee382407f33d893d000c07e000808130ccc321f78c41796cb068655cab23b883228485ee681e0ce31058d7065a1ad3e8c8326354d833e88fa60064adf3f88fea006409305380920614aa70679fbd29fc13237f44ef303883230d8bda079846213b8459176c54614a9a0513bcc0e243878e20c88ee3818c3e30d85da27580422628c862438a160848d8239c8aa62b786be29f84ee382467b1d386796f7cc0e1579f956a0cbe620c8c0e157a23d68bc8f620f89223a39a2b7e98e222f99909687c9020679a1b04e81ad685c0d6684c76a84a4e0f3038c862b8a00919bc9121ae861619b8e0e38c8e6606d870919ec8ee17b884e8008a123ba8ef67bf9f1e1eb817219e5a0730388ee2f99f9567ec8621d8892967dc8f617b994d67ccbd266fc8fe66f59ef82787a967ac7f624a59d77f78c9e2f485ea3109f2219b59bf214813a7f759b72439fc6399889284b59af23ba249476ca1628491d9669cc0e8b759a323da291667c82e7e74ef32698ef1666c9ba2b457975dd97955dfc7465df556b0b79569664cc3a898598f213a07533fc5da33f46231768621662c8fe8a74f032388f01661cc6e7f0597f2a5a33565cc84e8a64bef07c8bed394c90e3944c9f2148c9d658cc86151a12d656cae28ba8cb5655c7927d1594f2f9994781087a91c1c73e1858705650cc0e80f9f853b5c6ba3b54ee31ae88f63b8593f1778902858593b1aea34d64dc52a8a459337519db60b89e2564ad8f64488ab6462591f2859eb9646c95e2538a6a5568a61643e22e3c6590b23da15163fc85a8bc58f72af8ab244458e33ca9fa6326589b1cea1b5439c90262647d715da0e51e8c5920e941bb7e898b21778972253891263998c61e891324619112439918a46387321ae861630388f62118c6e8028af240898ee30191461e38be617b8f1e1ea904e393859239981ba79647a363198e663887a244690d644991022848c0e21187d685147a3257896a2c2894e29785de2ab87a263f990645390de456912a28498f5641c85223e87c163fc94e177897263a8c0563dcae27ad47a325c894e1e88c0663d58c7179896a178895e1dc98c61c758f72ab894e2578a5e177896a2c298f617b9e7a7a18a124658ae244d58f743d90fe4368be62b89ecd638d8e663b9122638915163bc5de63ac85223ea161639c5de178895e25388621df869e1a880a229858e34669192177896a257894e29790fa1d385ee2849e721dc913a2c28ae279f58db1779899635cbe635a58d37a59db22ca9e99632cc0e8b058c70358b0e1c658bb2c3872962dc49241158b325a894e2b258af239a329556c7825b84e87694955a3a19bde0979a8162ac5de17888721aa58a78c7915d13fc4fe23658a362887361d290d9628d1021cf90d5626c85e8c256e317785e202788721a855db1cca1d5568c8728d2555b6949abe707824a72a54cb17785e287c42970a59a4d51ec1ca3e3487721d87961788c1e054882151bc1ca3df54630728fb1516c1c63f3534716385d14c5c3ba73d530f42485ee42751fb44990fe17b91593c0c82a2484d6b23ca15e1ec4cab1d98f01327c8fa1f14bbf327888632a4b6b2ac8b512d7c83e7ff48bb2a5a359203c84e881a0750f7c3de20399560bd98f5203c2e268b43df66198fe0ba994d0d7df521639ac9077c1de916835e08a84b207788be22e88a6171880e62c930d0d7c22a077835e8f7945a12283de17188be22e826e20380de2d783a663b8d0d0f7c1de8ec835f0f781de0d782428ea89f608a848a08e805a12e88be22e891622985c6334a3fe06b8432145a4165b8440710c85150f7c1de0d7992662d825e669435f08a81de122835e17183dd0d7c242013822a122823a280895e255822e07b835d0f7d9a2669435f07788be22e80de0e8801a07f8416145435b25089562b4426f) (ReplayFast.packedGroup 6 0x3c9de5a5b3a02231b84123cb8bd22f98e7e5ab998e37184b23c95bab0ec820e6ea9cb205c822e0139ac5796c8f633e8566051884e23d8c122af852e86da2aa3c28bd22f98dc2614845a594c90237187ce1009b0a1134bfb0798bfa1229375483c9022364bfb0798bfa122921d3f9dfa684a4f4f2c180d61c84f275a28a1e5274bfb0798bfa39dc48a5904bfb21381e612288f62fe95ce86d8f0a7f187d65914bfb23da2ee58a9646887a03d241dfa686d41e72fe8c1220f88e6079890639d91aa1d289223a48e7e12ca08139dc83e39d8f268c0874a4fb4f2739d8e9239f998e4fb8a1e12c933139dcc1220f8e768c0872e1d287363ed8fba4fc93da82c93de240a0aa06b863603488d21c74e771148e9239f998e7df9f162f48d3a240a2ee1f381ae6c286060668d9b113894a10a4d3b4f78a1e12c9321241c83e072890634e8d9a8c0874a4a44d9b88b8e8934ec8e63d3a3021d2929648d8cfb8088aab7e4a1b5241cc1220f88e68bb89064c092924b585821d285ee2488f223a3889638886dd241cc1220f88e624185828088c6e3c88f2a1d29fa67ff9285241d29685b92d9188c9021f341e72fe90b234e81e647191c230488e61888abe82c8c6e46c8c9a8bb8f0a88091a1188cbd22f98dc646c41e718f8c1220f89060508cfa3c9920e8c087363e48f2a3cb8d9a39f8dca6639f7e079898a2f48dc650b8fe64ea94561e38bda15a87ea116846201089e610086221138eb239d81fa2898aaa0af82560c1520f3a29fc63e4d3aa81e94553c9c7820508c1220f819e8a2a1de22b88b25158f92483a3021cd941a594a1963c993563a78f2e15f851e372a011483c142304883e2398e8a3a38e927f18e2239f8d466638a0e3c9941a3fb87367bd4fef17a87a68784f27594a1964d58ada3c94f93050883e2399f7e3b98eea3be8dc27bf8e9a1eaa30217a87368a0941a4cc96523aa935533ec8e633e8f922f48be6371939a86d8f0a7f1a07a50c4f932399f7e3b98eea7f19fa63e4a07a4834f9386d93ad33ec7820fe883e067a28a8bb88ae22c8f922f98fca3f1943233ea3021cda2065034cfb31b87823048e8a3a49fc639fa18232b998e14d8ada283a03a2eb841636e8cfa0064f9320f88e67df8eea3be9fa63a6a3021cd9f021e08ff23fba2065074d3b304883e239890605181ca34e8f9288d8bd237192524c0a1f24b585660658c863ca8f363c8808235787361ad81c279692c188dcc1220fa2363b98c3588dc1ca34e8f9288bdfc687cd25281e93013e4cd3a1e081ca20f819e8a288ae22c8f8e3e193023e48e8a8c0873688192c13e4c5820518c123549fc666d9fb632e889e2b681c286587024b04d3b07288e63e48d3a2f48be637192424b68f0a7f1a02134ec8e60728f9288b8146495856634e4f4f3a28e8e7f19fa6808a1b64954d3b18f8c1220f88e62418c363b98eea3be8dc27bf9fa63a6845a118a3021cd8d3a4908902215993e06b88d286d8f4d490e1b64904d3b1e3a26a1ea8e6603f85f601089e60468d3a33f4f931e081ca304883e239819e8a2a2ee22b88b23e48be63db92da3da858231b8f221cda2064ad4f9320f88e687ca3021cd8f9288be02231b8f2a7e98abe3264f931e08f963e492c6881da12594a1960348e9e006841614761f33a48e7e8256083820919d877e2ee50b60cf1b28e5e1ea4f4714da0e52fecf4642ca0ce240883e2fea28a12288e64d9935e64393812fee0ce24087922158dc62f483fa8a2878206b88be066848a2fe520f7c093a9377e1b614b82ba3774bfb20f88e64e0935e3608bfa86d4f4742ca0ce240883e8a28f46072848a481c8e6483920648a990f1d2990e86dcc7a84a4f4724081ae22fa28a0fe8dc61e08bd2072848a3d14f4f3d3923e82a80d26844f47215993e1e4883e23992063d1922a31ea0aa84a8bfb023862e3c580fa1ab8e7e2fe8a0e3028c2d055c19a05561af122938585bc74a77b61632f992dd833c48a833615f8398c6e7e4a129377cdde13d614715da13184ac52e8a1610f78b9d4e0bc9ea9833e23683381ca4e18c0e82c9381833d22e888922a82cc83e818c8e680fcbe680f9fff2f99f032afa10d796c0b26845def2af9a2d611cabe1b956531d99e59492c7365ca504f3039651412d04a413801942cd24a5d8924a6119dee5d390b27c05def2f99dee217973d7c0c83e23996f64b7a0d65cf5def2f48be629f973d42cd84649290b642ca17204b987730984be7a15847492974e4f181ca49b524b12d92495b0c0d60e946d37e99efe23d88322f987aa1b480814e8cabe64c52df1d285ee7c08921492d24a4b7848a4de52df46e9ffe30998763348c6e4b7942668793a22b39dee5b052df23d8be67c58eea7e99dee326524b492848a4b756c314b9e454b7d2de7ff963a81896c268798768779845818c5662b38abe14ba05779185c678160437f1a0e5492c48a49246d31b48c99492c1ca48881ca7ff8c262b38abe81092ce687924a14b8cd279160437ff8c12)) (q (ReplayFast.packedGroup 6 0x24b85ce1718f6924bc93224b9ebe6f191da05c80ee6c84dcf3e18dce56a883221391e13e1cc12303948d3dac8fe8a2a11e07f8f6a285a3313e0c9462598c053dadd028cc8a125254c7f39d891231f8e7230d8eea1b4962e4b384126174e7720c884e4b34e73304904d373cc7a31b94a5358c0f224c4d3b30399f5275c6ce22885aa0108aae34e84b22b389d66f19ed62f992ca54681720f38d6134ec4b23098aaa256844634e9bc67919ebe7228a1647981720bd8d636c88d5b03a9dd9351ca160f39dc1270c9c21834aab2aa845d34ecc263344c83213813e30d8d620704c7f31e8c6e5b64beb240844645e4bdb31e840686f4aef638a0e51fcc7f22364aab25289662b048a32288a0766fa1c663a48a31b38ace240a28a16a8c260108aae2759bc67918a0605c88a26c84a0714b9245275cc261b38cd1228c0ea03b9dda7aa8b467af82ae1a58a0629b46cf16a8b1e002c00a1afc8fe80b440724498d5079cabe56a400b42c800a01081e610191c210186ce2288c12239810e0fe945604e942e83e81264fb8782275853616393561af941a277c6ba1cd8af21f68cb9275c78204983fa0678432145850e32382d248b8add228c13a0508c1220f88e6043942e83ea2524fb87823e48f2a3cb9efe39f8d461eb998e2838fed1f9c62e1ab46cf12293811afc8a22b7440704386be304840604ea20e46c44072758c1220f88e6043814288387e631b813a04983fa1b389223c88e9214d857e39f8d464d2998e05d843211084b21018d3a01b850e4c88c8e1e080fa8d89a511b3cfca3f1872e1d287364f786ce50349d71f98c12043a20e239813a4e68aaa81e47e7304810e883813a50c46bf1afa1ad1b2c85687f46bf303810e122813a8839371079d43a043943e31b813a39d942102dca1e1f9404300290b207980421af86ca04381ca20f88e60518c120fe8f8a3e09302160813a04992d683e89d62488f223a28e922278c6a3208c7e3549fc666d8e7e10181c232ea09647f80b62778af22fa9ff5275cf863e3921e00646cb42c800a07980421af810e072883e3049302275878e16088e6244925287c81963218f2a3cd8f2239b9efe1b249d704e92d51c0c7368c046bf049813a04381ca20f88e630483fa1af85828088c6e3ca8f227bf872e1d2873680d92864ad8f6a3db86cf22880191afcc12043a20e4b64043079800a1b392e642c800a07986ce1af884e0518c120439882275813a61388ee2f68bea0108f2a3cb9efe39f8d4689287ae66381765ef85ea283806e89f404304e984e23b878e620858245a91720678146244810e7ed8cba2278c6a32084061c095b60708aee2bc8d563568e727bf8dca1faa24a118804233f47032b680b27c08dce38186121c05f031168462100834a145858e56d49d7160884e0518c127df84123b9889e3549fc666d81c232e861202c8ada1c0c7023a998391afc1e600286ce043813a620984e30488ee213a1662fa8bda1e38582051891245c916a5b28196321a07a3ca8f2e7bf808239f8dca1faa24a1ae86be663846201089d67fd5bab663817609684611b3c10e23d86ce4baa0223ca9efe04e8c3a80d92c91b3cc12043a20e213814604e9852160a0223cb8e7e3518dca6638176118825a12c9519079c00a07981ca12286ce48a522f023a0311b3c1ca20f88e6244810e48b8c6e04e921a80d86ce39381b281046cf20f88e61b3521f1cb874a1cd921d684c0d203e55ab3c38c351b2c6ca1eb521f4a492c2228c0d202380f91b3c78e2d7a0363e886ce39588a1079c00a079921e4ba810e56a9246067858a04e840e4b285164b98c6a39d55ab244819615d8c8684b8f2a04e92ca1b492e5079c1e60024f2731b8e772af8fa1079c1e639d4cfb12296452fec6b668441e7043884e23d813a122a21e886962902bc0ae15d858655940af5b3856e56e400b0798bfa002943a46d943e23d80ae8bb94222f99f7e3ba9fa67ff40af50e939e50fa07a3cb8e7e6639f7e12c8bd22f993265088a1e37193e1002cbfa07990b233e800a4ba92e68088f2a7e988f68bb9ffe4b2400b002819e11483fa8a2917645b988216084b254d80ae8c9858e6ea95b502bc8b20fe85c6145a2e6105842e006a3162e28b627d480ce0e9804e03e400b05180ae002a02231b8f2e1048dca2f984b23c9517f240917b3719fdd3c9e3268bb858e5468eaa56a400b8a2a2ee22c8009117c9b630140af0678146304a28a8bb88b200285828088f2e3729fe6116400b23d884e06784da0518912304917e45e98522af878e2f9994e8599f7e00a85f20448ee63ba8ef63708e667e98c9a227889631c8c76002807f116846210289e601f400b051853606f851614684020ad845e02b89e60024cfb33e92e65b28f266205e5b7499cfe0bd9c053c9c1961598146304a07a32184123cb8f360fe8bd239f8dca357998e11684620708a0e100820a02c844e12c95363b08eaa287894626f95b65ef81fe1e083961718bb933ecf2649192ea23d8cf9) (ReplayFast.packedGroup 6 0x2b58bfb1e18cd501fc07e4b9800a01f926a2fe9a1e4b29a824ba4c732f496512fec07e491800a49a92ea6588f2a7e98bd64b94be31ae80812f5c8f686d45f3157854e59143c70f195ae0f594650f1c3be0f1952d01fc1c601f42bf157855656e41e708682b1044c51e91b851901fc00a5d581e657a8bd600282be59c8c1223d90aa428813e2138912687973a1e38be6883994e0449f7e17c8ee63708e662af95aa31c8c7601f4bd700281e657a85825d644f73008dfd0afcc1223d800a42a90a204f884e0658c7a159852e2afa1b68aa8f0a3c58bd22f98be22f58d523708dd639f973a070846213d998e04e89da0af8dc634096f23638a1e6a541e7002975623d884e2fe840e5d68c0e31b81e62f48be65ce813a373d17e1134bfb002975659c8cfa3ca8c7a2fea12e5d64bfb0028bf9357cc7a23d8ddd33ecc7a23d8fe532cc76a7bc4c9f321a0f26584bfb2fe967215796cd2fec54215d9759298c1c649149632ab990919eca0a08e466f253895e297411f179811d186c95e178896a17998b9172c9522588a61002c4b6002445b591857a56e420b244819631e86d102dca6e2fe400b082a11e00285ca08280b64c08c0e4b588321e3845a2c78c264a48a121d385ee18084b229b9e7219b87724b040b702d88fe1738d6102dc45a8478b1e23f8c2612c8a6e180867a174853602d8bfa5398a1677383c2566858e5a4861a5f54bfb284a06919ee11e2c784b221388fe17180b619e94e65f58a160ae9692122a28a5818ace11085828c5467b19e848a89b40b721395265eb986a28580721d38c0e0ae8c3e02d96ba043a289186cc0e1e3813e21389120658c8684b8f2a3cb8f3602087ea35786b61ae8612070979e02c87721c744ef0208f29116cc2612c88fe80ba11e29b985a55097ca17b8a1e12286025939e02171988e1609e550b5cc8615da12e3ca8f2e7bf8619082c00a08292e50aecc0e321857681f420b08285c217385aa010800a327420b04f84b216a8042002820a0679536285848a5908c126638ee63709fc60ae85823aa845a32c95b61008c6a16385150aec00a620420b04f85ca12c8c3a16a8042244820a30382ba0c382d65ab949e1e38a168678c3e12286123b986ce3549fc632c8cba19e889e2b68ae25a281c25aa80b21da87250b5cc0e04f84b2321857684b8f2a3cb8f3639f8dca30f8a1654684ee12294850aecc0e02b82ba559949e2b98a163bf42bb30389120658c8684b8f2a3cb8f3639f8d5e30f81c2285a25a02c946654680ba0208bfa541420b1728c3a16a80420ae82d608296cd0b5c4b230985c654e8a1654e8b1e2ad83ce0b5420b33e819604f84b254e8a16122a21e5918c3e3b98d5237081c211880b20828d470e59f360e94cfb1598cf90aed6ce16a804212c80ae0ae85c62c78c2654e95ba28583c22ad82d777382d677642bb309953a56e8a160f082ba7654d43251895629842bb56e8b1e0b582ca0ae4b5b2ad8b5931fc19a10a42bb0ae8ab64c545cb1728bd266f8c7d327cb1e0f98ace56d8ab679b85866204c7f687800a45b91761728bd2240a0aa003813a2fa848a11387ce371842a2528605172ca06172422f08b82320188a091c2c1be1c249d779089d6775488304e8881275c2f6721492f06988d9220c8527d9a0d232745cb04e85c905dc84e04f81751bbc2f672245cb240a28a17246e31b888821bb45cb00285c91b3c6ce15d856659146cf5b3858257345cb4b996ca620884e3038c8615da239002c6ce275892e35088fe31f819e2f9800a043a11e12c844210c848a2c78ace65c8aae373a2321458c8e172a3163518582520921a57f874e01c8e71351d2da54a96365ec8a16663874e01c80b531fcc7e12c8be60028aae2c78c268478a6e110848a35185c61738f91351de463519ebd373cc262c78a6e14d85c63739ebe28497b1351ca123514e7302da001373cc0e8398f2e39fa00230f8a165354d4714b9685350c92e2758be61b3800a30e84b25468a16122962a81d8ee67f1a022614468b1a29ee5275c6ce0028aae27584b21128c262aa9ed617385c67759e6a06f9b862c7a11e0398a6e7a98b467ae4d3f20ca035275c9d61b3800a2ab8b1e3098d3e3349ed534fc6ce31fc00a2aacb1e2b349d711286cd24bc13a1b348a326e8a8a2b0400b04388f6309813a12c800a39d892e2f98e1a12292ce58b8c1204f985e80885823cb88a239f8dca6ea492f04e800a043848a39ca20e4b3985e8a3962d172c0f20f989320b485ca14348a334f8d427f19efe839a036617400b16a80091b3c8a22758aaa31f86ce23d8aae2b3848a12c88fe8a28c268478a6e24b85ce1718dce2f98f9210b8ec225181fe7408d465264f932f98f928c5858215d9f9d3e4d6365af85668c54dcf6478dcd3e2dbc205c9b1d2bbcc6e2bb4f6b4b685ee4a54c7f27588fe8a288a206b818a12286ce23d8c7e2f996b261785768574aab27588fe8a288a21b38c262f48aaa06b818a12c848a11184362568c7e2ab8f82)))) (q (q (q (ReplayFast.packedGroup 6 0x373d2324998be60828eea30d8c0e49e4c73341870a1228e5d1c2c1ca02444f32099a1e04e89022158dea1c28dce06b818a4a8923a4848c7a14b8c1205185663ae8c7213c4dcf209885604e8dea1c28902687813e06b818a072969a5848c7a14b8c1215984f210098121048bd23734fc72b398062aca0551c2c90204e9a1e34188f602481ca4818c123f180421d48aae62b89222f48e8e1f38e221c24fc723d925a643923137ac8562098d0637a8ef6122925d3bdc48a3418e5d37ada1e23d80920728dea1229259397c1ca5c34deb1d289223a39fa61228bd648c49632f48961341cd0617c81ce24488fe002a11e37a886a12484be24a94fe447978a217961e1dc8a1e21197fe30481463f197e937ac1ce00285f207192ad341c5f2073800a6034c7720ca1f517cc1ce17c8d0630985aa37a8c760718e5d341c4923414e5f002904e14c8ef64a745f307390be45a81ce0028dea3978f3a37c855e42f84a653c853217c509b2f99ca938bc84667d4deb38b916e43181ce341c86a23f892a002906e84784be1e1a0d63e6909a153853234194f653b83d245e4d070f285be3418dea2f98e7e45c9779426d616426960e0f4854214a917b2f98d0545cc846861516f38b90c6073916b12f800a53c9612442854e14c83ca16f8dea39f885e5fc88322f9a095431c49238b504f2f48be666f904d38bd0be07185aa38b92b142fc1c607390ab00292a1068c3460b0414b0688149429e43e0b450a3155954d426c00a5714ffb17a8a0e3fe506f23f8aa5413c00a4a74fef23fa289354c6da3548c993f9c7328634d3f23c8d3d3bdc8f26f74c332f98c3223c88463ba8ef67bf9f1e34f8676043806e0614fc7185878e8674d073418c313e6cf9a5e08a1e53d4f9b2858a125334f9323a8f2720fa22939dc3d22da4bfb1e08bb901fc5828fd400b024807e00288fe21a892a8738c262fe4e5b17b883223b87a929fc9c28ad485f43985de85c45f30f285bd04ccc128aa40b7189876a24f409301f80b639680923e6812e04c9875024ce5a309800a336807e24098da835885e29f890204b8492687809285385f21669f06783906e14a916d02dce5a04c8c260028cda01f863e8358e76613987218084be02d4e5b002807e42990ae3968f9104cc00a01f8f263f181323e6812e1e095a13e6d7be5f09a825e84133002807e3098cda3c98fc624098da835885e29f8132240809e3ad84be1249a1e0248a2e2faa14e17c859a08e9f067149af2731824a3e64fc742990ae3e4d6f202788723dac12e7f04f27309800a336807e18f8e5a8358e76620984e12f855e17b860254d9e5e0f29dae0fb84921684e7739d855e8398c6e3ca9fa63bfc8f614ca28539dc63e61485ee18085327874e5b18f97565d688f6303a0d612f973a52e8be617b8a1e20ca1b138ac3d26814c9f1d3a06501fc00a01f8e2e0b58c2684792923bf8bd232792f266f92d617b8ace33586022ad9e8d327ce2e0b58dde309930231d855e4b58e2a327925138ae11e4a48c2631d92d617b88ee23f878624a87ee4c0884606781ae04387ae3938e5a7f18e2a84b889631a86de39d873230092c1327c8ee1e3930215788fe24481966588c9e3ce86ba37c92c230091fe14983b616f4eff38b82d684792922118c264c08c7630392d623b85ee651451b1468eab2a786c538be11e38b4e5f157a0e538bcdde0b588822af88f638b855e31ba0e63ca9fa614c8ca538bd97223d8f6a4b685322f98bbf67b8bbd37bcf1a38b86e5377c2d6847925a211927623d8c2649e8c7649985ee2f987aa3958f167ff4d9f3678ded34ec86218987621a848c31789f550b5c1c60b548873889fa6854470b17a86e10b5e11e1c28b1e0b5819e23f8c2606b8ab63358ace791893203c9dda0bd8442722470b0b5819e23f81ae0439a1e1c296fe5c08f265bb470b68788fe06781ae0438126397813e21389121c297725d8974630387861e388ee892892a39387ee3998e761858c02377470b244813e68788fe06781ae04388860498e5e637884e34e8be61c2878642788c20068e760fb8c0203380fa1b1804e2be8a9e0e74e7706788fe2458e733908111221c84e39d8e7222588862af8c6e5d285ee34fa1021ba4e5f2138c6a3aa96fe5bb8be63974eab2338c6a04f884e2448e761c290ca43097725d1801a303878e23ba24a1f58e4e8058ddd1c2c13e21388f62af8be6427909a5d2801a30387d637786ba18587321b98e1e38c870a66d4e772138e5e39cd7725d18c0e1ed4e5f23d8abe56a8d6a3039749377d7325c88f265cd4dd71d88626218a1f90b5c1c60b54c030359cf51decb062eb42d71de967e43190be84796fe28197465dc85ee23b878e065813e213891230382d51f5c7728ac477b1de884e84787d63004d3b5d9973e34e96f5300d66e5a08d3a59847d72f5852e3c28f1a7f18e5e3008be61f59749300c8f6650974a80997011ded8ea66f8c0221488fe309877a1814d5317a8bd26414d030b79c4531de306) (ReplayFast.packedGroup 6 0x53f94f653e94ee3949501546c83e8c355071da9a11539c83e2849f827e28c2d1b7c5ee1b741c3065814615981c1535c90268654a72a681fd1c3ce327f1870d525c03e0c88211523c04e09d80a518eca0a18e446330584611c4c90a239a1911c3c7121c387e285054871e1a121520ca9e0b454675a08ae259d4ef321b8ef14dcc82a899517320a91714c5c82e66b4847211a1a14bac90e84552db23ba1591edc84a1ed52d72119aa93ffc09a3ff4f1f2438f1d4b3c7327e6528723d9935492c5161478382168524731b8ca532eccba1f89959490cc6e32d522f29386a5089c5960899fb1487c2f671c49fb27e8c21486c7fe121520715b95c1479c58683947971e5a1e5478de4274882e6761517b23a9f8545cc8e21ea44f331e8ab213c422708983a5055c126055516f2f98c2d45ac97e1ac9ff9447c6323a950c71898c3128bca2e1a94b5b2858b5942fe17a8d150a36c09c660929cc9413c3e280c47b380a87b140cdeee07049df23989dd3fec7524924fc7285a0753dac58655f4f1707292593bdd0b25c44ebb06798dd05dc10e05d4b5b0f38b5901fc07e8eb95f93adc5ee4b2421f0878069397c54e4284deb1fd871d378cde23634ddf00294f1373cc0e81f414b00292b1048c1220524dc3002927d320ca563384c73094a38130ddfea3714bdb028a0511c2c08e0569f4506cc1f607c850d04dc1c64a2409306c8d06024927631c886a30d97622f696fe284870a57d8c1205181365d188321e38c26244a19e18597321dca0d931ccd060248c365d88bda5bf870a57d81365d181b249d97562389f823a48e7e45c8c7130dcd06024870a57d81365d188321e381b249d8bda5bf8c3631cc4be5314c37304814624491722878ee68678dc218486161bf97325628c330358b063a94bdb06c8d06024927621c809e43090ca3da470b06c8d06024849249d41537c78e9504dc1b2341809249d90c2217409306c8d06244809204d870a497970a21a878e2f9883284796e62219712284815257781463048c2e3b98e661859706258c77282241535c48a1221a8152822886a1cb877230c9705221c86a1e1a0891f1c6161cc867104dc09206c8d061c2925e2b5877e5b987725c1861621187865c48a121cb88fa2148136675470b024891e00246ff051857a81241b334181b207297560588dde5c641b334181ca1c287c62f988f206c86fe024884e002a11e5b98a122ac971e31b8c0e779470b0248ad61dc877e1cb88fa2148d0607281b21bf884e00296e65c18a12185813a67546ff00297111b4c84e304a19d06ccd0607280921e18ad61f18be6213813e244870a31b8c0e221a0e632b81b230d8ada23c878e3b98eea3998e6a1b486121ad86fe1c69705221c84e3cb8e7e87d47c700297091c2c2d65c7420b15b958d02cc1ca497409302c8d0608280925c3420b08280b312d80b1187cf2e39f8c2d082c0b20829a1e06788ea20f8d06244812e12fa28a05288ae22c98de18784921c295de424970a30481468258ede7d7878e3c9994e3b98186399887219096e51c2c8ea20f8c261c292de77b872e1cd87c65689e851f1d6ea422801a3b780d218da35e7a6470b42795e63b79f5e30481863c988721d296ed187c12e067a28a22c98de05284be23a883e2f984925c2909e52d95e63b79f5e06188725bb874a8899171082c0b2341861e23a883e1c28be6082966631e852e3288f1639fa09612495dd082cbe604b88ea20f8abe4b7820a68b96621cb8872027991a1a88ffa1ab470b04b88ea20f966e5c2a1b63c68f163a68e7e24887521d290b25bb8eb6283849281d95e5187e00e2f4885e124905a40c8c7a3ae404323a883e0108aae1d489222218e8d13de0e67e38d3d13cc52e329420b20f88f61e38be60828e8e3c08abe86d8bda8338f1902ccd0602c84f26878c3a13d925e4a7848a2f9921230491e113dc4f26878c3a02c8d0623d809213d804212287522ab9a2e45b44f723d9a1e30e92662f9927a3038c6e42f44f302c84f64a884f202c84f6413813a37f8bd248e8dea4a844f702c84f234188f6024883e13d80421d48aae2489a2e3a38e227e9924204e896237f44f7024883e3739232024813a37f8bd214ba0ae49e40b334180b2687870a39781ca5fc8be6122911e58440b313c870a3bd81ca02c90c5062c8c218740b33bd8d0604e890264f8dfe13d87c62f4970e06b860606296125a6910a30485667c1852e320808e3f180b21e083fa03e44f320984f231c916a45e92124a78c122f991e330d8ee67f1a0224ac517b34184f231c916a20988f6024916e45e80421d48aae68b517b2f988f64828c126538f261b595aa31b927945bc0923419266486804230487522488e9239f8c3e28584b24784ebb304852e3ae516b31c84f21c281ca58497f22f9911f7df8ee67f1a02260450c7584969a5fc8c7a23c8be614ba0927df4c7313c88263418c72122927a49a925e4998c0e81850bf6538f261b595a9413d29e48e8be637ac52e82b92b1)) (q (ReplayFast.packedGroup 6 0x7e9a085101c82a4b74083020854213b8f9646081ca3fc408310180823ec854210180823d584ee07290ad020c01600480821f484a236047d302087d234988423d9856a3058c863ef87362398f21349c08213b8fcd020c7d213b8f661288f4a0728081070c8f645d408344391321ae8c1604f85760658c86242878e20d80823558f2a349a2720704f4b13b81ca41147d315084a23d28f3e15084ee3dc8c863d981963e388ea8088f2a3cd8e9a3d8890a1ae87021f48e09150c4ee1018f6613390ca42490ae17790e6427882a1e38c7a1c481963ec44ef10184ee7e88fb113bc4063d984ee7e886ba065890a432854238d948642da11e4228f12434454331e85de020853b63a909d13bc4065cf9091101d12a1018f8e13b840644d891621d905113bc40644d853a065854244a8f661148f8e44886ba24285de87390e6330915244f919a13b9095101d13644a8f661018f6214a88f65218f765a18f95101d1363d9840614a891621d85de87390e63309042488905623c968640e440744d891621d853a16a84da3d9840616695fe8738cc214a854225a894e2ac8ac6781440731e819624286ba23d91461e380821018f2a3c299864a1a1ce330918d451c52a177a1ce33090e623d915a5a1914544dc53a44d912a3d98f725e791821ae819624285de32190e645080823ca917666198b55e7d13644355ff521911144fcc8631e919914ed1363f3912a3cf95fe00580122458876360853a1368ade14a8fd616a8f6625a895e3fc8b0a1668ae27825137131913544ec54640f513744a81ce3cf51331f2914144acf66436852a44a81c60748fce5218fd63ef912f23d968544ac1c63fc51031e094c9436c1c63fa509781e922240fcc862b88cb53f0c1d2516479724588fe06787953d9d03e3d9979e42581c63f0503f44f8fc25eb912e177913640f95a2439872e44aa11e1e190da440913217b913a8088aae4b68f295ecc19e16651375e78fc25eb912e245887602491355ebd79e42581ce3f0579f3f084b63d9979e072912d5e8c4b23b0579f12e9136247800a440573f52181b95bbca8e8d84aeb5cd8aea56343670d99f2d00ac98a19880295b6c8362ab88f61ae873a185867317ba1061b68e26385817219c4ee318585ee3b84e6b24286ba39aa1a545bc82e284916d5b3c90a5afc732185878e23b85ee83a8d255aecae257156b33cc8e3e3f956af18587422b8a2ea84e52cf23b92cd5aac7862b55693568878658e56871ce8aae31b92462b895c63c2413320c8be604c463b7cc863937ecc1e208452337e8521057c012005815e7da43377279b520cd9ce15a0c4728fa53470fa934559dc76686552cf17b92cd365c8fe24c45ff0cd803e6a580be34c8d890b0c0aa0d186fa36582c100ac02a17f566309389da00fa371594c0fe90b48172058c65593c9662b4564b60a85f25024e4f3939315591caf283f56172f98c0e88f55ef02380191fac13e1fa4e4f3938e323f94ca78288ca5141c50684d537b332a0c1488d2225934dff04e8dfd2a4c86633546c72a486c5488d646592961657b937a07184c6488564758595ee17c937958eccd6873561759192224de96160729639585dfa2592891e4de800a58556474de9616133964658e9fa20029649591d64a24781ce42c9615428c5722bc8c8632f4a232889bda09690a1288c1fa09990a1084c2128db8a2158dd6366dd56436e09b721989a4958dda421989b6958bdd321989a9d58ac6627154ddb23c8be6376561f17b86e14ced18a3f585f24614e5f23d9845152ce5e152935e14f9339152c53a152933d3e6cf9a12798162869785397c54239756078358601554c1ee07c839d553d55e4d0856655444eb13a8332115954d57fccc287355fb57e9ede7888b2278955fb78a9e362ce9e3d55ad5fa574956a73855fb7039c3e0b99bed571ce327f1951e1f88cad570cabe6eb55bb0a0947156dc83a1d28bd656bdefa8c055ab0198235568c86a822559b7919c460bb9d251c4c7368c087123a2554b0b4858e07f55470de89f67cb553b1b5865e17e550f2c986fa1d654fb1ff847a52854e32558a65528df4208e8062208548b8f281d94cbcb9a338469b318869a29b4d970308d32365500326481d9127c49e47b900253081c64cb5007160a169400d32e551948a54c88fe80b953e84794e2401900253e874e2ab953a2349f061f5950e1ae94a2220952154ec1ae043813a54885ee4c5a1021b8548b12791ee072932d127d59a54c932e07394c254e849e522553b56695324cb9546552953a548882a1e388ea31b8c161608f1e3c886121cb953a53e874a538809e21c893d32edfc638c8ae21c381be32e54a317b88f21e3a1061b6810e387a28a10194a1566c8fe4cb886a24a872e5519f1a1dc878653e94e2543953e23d86ba2ab953a548878e17b86da38784062a994a1559c7863338935550cb062ec46df38886dd54ed002401a171046c0fe046552b092825e72c55276b7866278754ff2cc8b3e7b44e53) (ReplayFast.packedGroup 6 0x20890641c81b614e8c26177897225381ca62c8f52439992a41a8c067b59e8e1e99bc5241c1ba14e48932f999a51e5ce3a3cb96ad050cc120508e65150cc42437453b3fc80823eb81b614e854200580121e58d8212d8fb23fa85523f3883e5859a1e7c84797124854306d853a0208fae3d980160048fce3cf8fea1508d824448796441a2891e5c8ea20f89223a29fc6103a03a3d18ff1150c8ea20f91122488e9239f85de7c59f7e3f28bd2188453b0208fae06d98ee23f8fca8a28fea20c810e3fc8c0e88241b715081b67e8808214e8fae15081b62198f663ec94863f58ff22b8879631a8fea822872e3ef95c63c28efd14ec89214e90d206d9fa2150453b06d88fe22481b61508f662418cae33090ca42d891614e88767c690364229006424453b177853a3d5a11e42296da4244caf150a0c206d4907150937a06d489332b854206d889224588762414cb70718f5132bccae15081b6245889221d81c65218f7532bc1b61508892245887632b81b615088663d9855e822872e2b88c6e32d8f323b48e75224c54206d8f660058012224948641290561578ae24148c6e32d8f2a7e98efe40e489306d85420208f662249086153886623f892a7c4877e41d906285a9065224c89232b81b646685423d9879687395a231a8cc21cb9fb64628f322b88ed238a912132bc1c63e3489306d889241b89070718f95224c1b641b99863cc8ed215081b62198f6623f81c67c4892a3dd872e1f8cae239d41b715081b61f884ba42b47e306d85423f381c61318f711c1cf42408955a40446771cd88e61f787e2248a17a54741b715081b619d870607281ce224470715081b619d870607390b607284ce3dd47073d9873619d85de1c181ca0738f5643490e632e909e3a28f011c3c1ca3db470719d8706072870d1c1cf661c081ca33e46773f58f663ef8ff21c08fe906dc5420208f6644098a21c181b63ef8fae3fc8af23e791023ee86763ec8cc64d1467723986ba17781d23cfa3464398e8e1b78fc906dcf66020854244098a21c181ca073867606d84a212b8f5506dc1ce07281b61c390d106dd10207281ce24188922bc81b5241cfde422489342484ce3d841b720e861624289063318f7e3a28e3264e81b6224934640248937f18c167ed8892399490720e81ce072890a1778f5640d90e60518c165af909d1c1d10232b85de07281ce1c1908a4248f561ae88e62414707072870e1c18fdf1338f591c3c4ce3e547073df8e8a38c9fc61c3870606f889632d4f7f20ea3028d0912133ec4ce3e34caf4408fbe3ee88e642f8fe5241cfe64398e361b7909d19dc6763d4484323986ba1f695c632b8e8a1f789211c4d01617b90111c0c8e61ae8c6e8ce4677133905d19cca1a19d454315086724598fde568878606e963919cc5423f781ce12d90b9150cf6615091663df81ca3f745433df911a1aea11e46498ee43da2424538abe18587322128671020c7020208fde1c0808215091664648f6651b819631e85de439914e1e3882a1c49119150c0821c089062108541241c6be150484306e8fdd1c0c54244a86be1c09136241470320f88422418f660728f8e3d8870233e8e8d44ad13244a8082334513344a890644c9137002910d44cd12a3d9890621098a6065883e62c81ca3e38c7a3d88aae688871144ac90606e85413d2d15a2f99199310cbe643e49071508f661778c423d290e63f2883224151131cd8fbd441c10e04e8b5e3f24f4b3108f3e21385423d989073fa8fbe23d86be3f387022418e8d349dd1273b82f66fd4c430208c4263b8f6625a8972257894e3f58fca3fa8c062f998e63ee866e2848b0a3fc8ae27b04c433d98fce3f5883e3fc8c862b8a13a3cd8e9a1c08fbd210c4b6150c0821508d262108f4a3108f666399106443873a46099622b88f323b48e29441d8e64574c43210883e1508f4a34980823d98c42441912a1c08746444512b20fa30244c4c4312f8c413d2c84234985423d98f4a556883e44d4f4b34985423d2a11e5168f71425c8568bc4f4b5568d2513bcbe613b484302085423d291663d98d2644a884245390965569185425d1661d190953d2e11e349c5420208f4a3495137441870244cc1d23d851073a29fc66589105425cf023a29fc644e91951e2c78a7a746d305086d13d2c91e3d280824258fd6461800a444509715080823d9909643d919644e8f3238f8f1244650973d980923ee8ff21d08e0e3ef4f4b15080823d2878642595a22b591323df81c63f751330248fca3fa85da3fc509744680923ef4f4b1508082349cf6634990f6438883e43f99623cd8e9a1c090d5349cd263d28f6615080824258ca144ac1d23df51070748f95425c1d20738f3e83d85de43980923f24f4b3d98d2615080823d250437499d8a0b99e453d2c73e177911a3d28e8a3c081d244190e63d84f4b7f199625924d570738fbd188c13a1884d2702091660248fcd328c1ce3f74543020854242e4843215993d1f4cbe642745430248fb113bcca2))) (q (q (ReplayFast.packedGroup 6 0x437c6161cc999d42fdb527f89ce119cc74219c509727f8c5e2084b4f2ab8b4d421ceae3a040b721c809e02d500b1d4874a5e94f4f1dd8f4d373cabe2ad985933ec0d66bb83a1332c8ce234851521ad15a4558019211c3b633e44a77d48d010f5c72a01040f712993f612d80f60f597f1129d70a12993f50f5c1ca4a740f74fd83d65c280f64a7886a55998025fd8cca5fe80f64a78c0e84795a25de877228488465f64ccb0f59fa25c240f70f5970a03d9fa25fe40f740294ee0f5970a332a0c65de80723098a1e1af88fe29b8dce24c80f66c64dcf332a0c65de900a53b8a1e30997f629b83ce7734ccb40294ee0f5970a5ff8cca33398025fe97f631b884e2858dce160848a583500b0f584b25c247e30279009129c3d607397f10f5c3d65fd8d0652197f90f5d8020f5960e071929e5ff95a2661872e1dc8f325f68ed21f843d75ff90864a793f607385f25fc97fa52195a2129a11e5fd872e1dc94ee5de97da0f58a1a2b88cba81b508707193f513fceaa13f463b18e8a0a30848472118795420c00a4ca507716180ba591488f802888e8554d532b88c6e23d8aae1ae95c63878f0a354503f15d903d19cc84a01c8671241c9065064aff2bf911d41ce0a6697505f6b79c460999e39415c8b61474d27349905e0ba9055417d05e70d46c30278872832885e1b0506f12c820535bc2560c8c3223698d6d41ac03a276a2a5419dab20ba9a8d418dd1e0cb9b492f8c5e62f8505f34982e2706505774482de75d4d0379690563409d89415e2560b89c29414c5e2179871a010504f55a904e41482e20bf9bfd414dc220bc9be9413d56a57483026d3504b0a79a4d353c416353503b17885e6010877640b46cf1b393764e7856a50f502f40b8719205c7f6205502f22e8b06520871d40ac02e2689489409cbb227a8bb9407dbca6f382e26f4501b4069c9a0b79c9d406c2f60ba9c950b0ca7a0b04be3178901e010436f2c180420db40af40680ae4d3857250f490b2428be1408c322726501f1dd871d406c0ae4e750171d3961d404c83e248500f1ae87451e6c41a1e64a9324a8a9224c500b21ca0b5400cbd245e4feb852a04e2d24cfb0f483ca51a456323c8c6e3038be68248c75152c54a33e8fea158857a4e24feb48193610efc3be16f4d7f1dba121329c07635fa381216c85a208489f21b86a1226c89a2278ca61b94c3b6648c3a20a88364b84c671d495ae668421327689920844bf721687c22fd8c651f0c9ae26a87c13f7c83e20a98613f5c77218e4f9f00f89da0c882113e5c9be8b24f7f1dca1d93ddcbae3374f6f51f9516160931d3d9d90209899b93d0c25635b4de32a089b62b14d7709da3d522ac8aa63c88cb11088c935bc9da5254c73264824e2768a25232c8ca85f4af70c98c71278cd6e40048ab2788af622a87ee03c8929278d97a3d98f7662780223d08de22678af60768d763478f6e65980e2630803603c89e201e4f7703a8af53d9caf63dd8f666594f7765e8f422bd8f6f316932d3d9c26603a989d3d1c24a5224f432bd85ce65e4de365d88ca22aa14d2bdd94a0bd9951278c66665747f31fc99160bc98f11fcc3020ba99691d6c7ee1fc45fb09289e1144c5fa14487591c4c6d61c449e3278a3923788af539dc6fa8e48d8a34c80c1391ccea5c74e2b1e4920d360c10e4c54ceb5929825140c63e87244ff14084fd1c4c9961978cea391950d1c1c04236087761c4901e1c18e29396c8ea39d470740b804217885e61c68ada1c4901e1c1902a23a8e5a4098e7720fa27684f4e5b360902e40a871240787063e794ca404a3423a29fc680884a240247071c4901e3608f9e2c781ca1c1874a4054c2f2f98e591c4c04217885e6360876e1c68ada40b894e8488ad6409902a4068c0e84f88322f988f23ca8f2e7bf8e7e1ea8c2e2838dd61c44d832fa901e3608e2b40381ce3e74e0f1989b05360d01e3e781ca12d8f41207c81e53e4cfb152954d1e2c8f21e24997265953932dc08e54144072398405070c8e60704caf0e39681310c28a90c461b18680412fad8c6010437b0de9f2e255a361089d5520894b5f1d592d51ecc8321ec4b1723d9ffd241c73a383478b20c994d1d1c8ee841470f028a2e119bc08a413453b04e8be90e4c902183438b36ea2d687241bb0e4a36506dc1b606e9c1a0959c6506ec24e0919db106ddcca72982626f640830e28b15010c7460209a1e06d853a19b84b606e804251e8be61c3404351e85aa01081ca3d8466f06e853a44d81b506ec53a1af81b9020c53a06d808219b8746309878a333907207284b63d4478b06e8cd11d1c53a02481b519bc0821d1866e14e9072417a1ce32d4747020866e41781ce14e466f19b80821d1907214e878a418955a0728f511e2c1b6020874641c883e14e85de0728f5242090e623a906685890691d1c6be19bc53a06e81b602090761d190622848f661d08c2619b87891d1c906043808241d81b63098f661778972253a0c641c8746420a0ee2d7909641a4907) (ReplayFast.packedGroup 6 0x78789427c9842e11085d600983667499dea6ec9b6607880aa03f802a00da1ed0efc29607a9ade79183be03c86a61779af621587e682a43bf03c80e278b9b6600d846101fc69a6b7807e76283be090826a6939e390efdd8a6b79e46410904a78e8b3e261899a18f8bfa0ef86a614ec53a6bd43bf76280e66d98bd67928e9e0e19e0e17485b60ef4bd78e7832e3ac8e7a3478db200081d20f6499b7919e3a2619d8a2cf90426b79b0a7879526009906a72f9f0e2ea97822af97c9118db0a1189e1e009a356265480f00e9f7a2bd469b1a686ff7119d8a0be9e451a6dc466b79e4667799e60bb9d261a68242417824a72f89f60d48c420b28e4208c846e80e469b7919c460bb9d266b7880e1bf863e0bb9d2665f9e4a26680221cb80e26d99ef200d86fa01e8d123488eae3928e7a8e4950e1a69cbe2af9e3a0a09511203c6fe65f9e4a07c9e461cb8b2611890522039e1e18186027b989462e982d2537866e82a480f1189e4a7918b261b594ce0fd97811bfc0f278b469b2c8a399162ce7a8e79e49118c6661979e3a7b99e1d02bcc4a528407f01f99de67980ae23fa1ce801a11e662893203c8ace762869a51e85b678384fe41043eb1b59e1d0efcace4b79e450afcdc246a40af01f946a16284620ef82be1bf84c61f283ee0fa80ad1bfc3ee76283ca1309325118c3be4f084965d6970e57a9756461a0210efc2be0fb9d8a0ef846216585b678344630af83ee0ef86fe067880e3ce8e0a0518c1644a80927ee809a459980a458984a7a0846260d97ba20b96cd203d43e50d911e687942237694391bfdd8a2f58d0620343bf37793c10afd15612582bd02bc1c602b42bf45582be12491290afc2be4d393c245583be12594350efc3be4c983f60ed9d890efd43e30385360ef8de67f1a0e250e458b01f946a8c9858a4a284ba8c9858a4d18f3a12c8e0a14d85a668786fe00280f6481980d1bfcc1656c987a1bf8dd2808528b14d93fa50f943a4dda182461cf2a7e98abe491515716882bd0f1cabe04c43c30f194ba5d383c255f4f6b5c3973a17b96f10afde0e45582be3da9759455c2be4f04f9b5499e393adc15600649075df97921d397dd02bc6023ad9e1d01fc90602b807d370cdc24a34eb74a88eb64a24f3b604800a61f4e0b584800a58f4ddf5c3800a5d4407f8018dde125915601f93c137cc04e0294ddf377809221f9162459a17211893961809e1d377d3c250f94364e7915615199623039e0e3cb8f3a39f8df23779d8a11c9cbe12491b67e582561239325377c3ae16f4bd75d483ca127480f4f083ca4c944631e086c102bc4ba02b43eb29387822fe8bb63bca11902bc906801890602b8bd646183ea67699e21748592377981212c980a8518f2e3728592584853676284b63e6813e53c880e0958461377c196002987e58f987a321a07a23d8f2a38286b61ae8f4e60d4bd750d943e4fe939e24180ae0fa85d214da1323ca9fa62f59439169cdde12740af02b9e0e12285a54e5d80a61285ee5ee407f166807e7835107500910650a5113444939949cd25e0029271461d69a00296c544ac09221f4f9b4a8800a4b84907241a1ce51a4d634fb85ee50b490751a8d628c1a0c651f9496870998a2198f9a44a89065099442158944544ad12a50c4907241939646149074fb93aa241944d461c8f644b9186376940d3e6d40a3e694025018dda03d549702481c6831a30687086022199e1e4a392aa17b92d151fe0c651ee306180947a787809240f547b831a30687086022199e1e5be971617b9741491c8f6491539744b85464e54f9b3918f9a4e485464ed546f15d855e59f4f9b15785765994d6351a869b3589d8a12ca0c623fa1c27e889321a69e3a29c8f9a002849e09a82620959ade711948e72f4d6323f8d6151acace791937b4de98722ad980d13add5e77e9e6a13a9cd9519cab22af981d44ad12a5144c932a68c9113bcc0e31b84ed516d76a02493cd40fe3fa4ed490b321890a3ca903d4fdd66e59e8be659f537b2ac8abe60153630949be54cbc94a593532b4ca92f22af92a54cacab22ad92ad2c5cb168278c2d4b7d2de2ac8ab65c652df5d88abe5c452d75bd85ee5c4529f22b87214a1d2862b98ae255d52875ca8af2560488f51996691d0c7422128c16223514715c8f45354c73a354488f2b8861622347df1f791463c2512b515944a502909a4fc42bf0af912a50f520f28797b5210c73621047130098711481c832585481f201881d1e6cc8a1e64de32d88de1265c02626546df23b86dd04cc8f204c4143213814117fc0aa17f51972649661288c06e288518f23086ad461d4525009686505515b1ae91590f5c5e217983d5457c0421dd9051456c7328495157166a3c2783514f153965d227c62622744d3134953527fc9fe2084f472bc96b28d4499f2678f45451dfc6838513f010a2c544ec54615793a544cc74a819512b156855e4d3511f154855e4dd4cab293886e32a51134e385ee4e44a0b2088a0a56a510717b93e9)) (q (ReplayFast.packedGroup 4 0x81447f0789ade711802211f9e2e1629e3a417866626480e26d98036175da3201e458b2f181e111fc0f2078c1e211f904a16286a66668ace2a08bb5162c47e78b9ade4129e3a1999d8a2d182060909b0a7878026263906a09c9cbd11fc20609089be76280e66d9904a78e847e792858a6c287822b3458b6b79e1e549846111fcb667cf4463009898e0efd3368a8a39d078dd8a6b799de6799c46008825e0789e2e0fa9e3a2d18666264906a72f81ee0ef86a61778dba26e838a0e4881a18a862e2309f067fa8c367ca810a2f0897d0efc3ea78e9ade71180220789e2e1999d8a09789922d1906a72fa1ca0ef9b665bb8d010fac9a636d8d01078dade7629c4609780220399b660789e3a26483be26ea1ca18f87824cd9f3e1628d210efdc462649ade762825e00895264cd8d123488d023ab8e7a3d0a39e72f9f0e79241e32698b822b28a8e340402b00a80ea078436711f8821078c02a79199e676286fe07a81e209080ee9099e3a2ee825672f804e3b0844264a894210b801a7c1881e04241e37629e4603b9e2e2d0a42678e8bba07880a27b283ea53d41e36c29e1e1b59a7901fca020df9f7500adade1a6807e0a59e3a0ef82420968dbe7b28ec272f9e4e) (ReplayFast.packedGroup 2 0xc8cb460c8447f76281e271180ee78b80de6d9847e18f869a7db9e3a2d185891a6c0a20379b6678b9c467629e4a7bc8b361be83ea78e8bb6098950911fc1e20379b6603b9e2e7119d8a8729e1e11f9f6e78e8b46196858b3409f527c3830e4659cbd11fc3ea2ed8acd078c1e211f8292))))) (ReplayFast.packedGroup 1 0x47f18f865e7b99e19078c1f21ac94a500ac02a11f80ea078447f078847e0a68205))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(2,16265550367),(10,131132),(16,105667),(20,4439367835568378503),(31,32274994855),(32,32126883471),(36,50393631),(43,1178022451056588246044839),(44,6765857840594975),(45,28508525209),(61,55617612),(66,12252775786643),(68,8809312306156698),(70,18973426985476),(71,13971837233798),(72,49099411),(76,4406376085616695),(77,4042272598806004255),(80,7444210364093853209),(82,5356699477098008),(84,181065),(85,93843),(87,8670640299928728),(93,9861879635390984),(94,13766483585673),(98,4186954599242474631),(104,5372203513187933706),(108,49903267),(109,4186670920545378345),(110,32122162831),(112,30115936845),(118,20079519484420),(119,114340),(120,17279518606507),(121,4185544952321740935),(127,61437099),(129,62214309),(130,3464895261824546335),(132,1108825954581179288070),(133,4475043133953179688),(135,3573301278731210887),(137,1126029653132766202377358),(138,114368),(139,4006810749039628455),(140,15829952975015),(141,15828877659782),(142,15829951401606),(143,15829952974470),(155,31733932196),(165,61170341),(174,4476744293709343),(175,8739488599674904),(176,3911039375384070),(178,48848043),(179,14315832778760),(180,61430955),(181,7929694120066585),(182,31858449579),(200,1894366182268489231),(205,3176526907431739439),(208,4294123577359228424),(214,121575),(215,31860293291),(217,4006810751189470870),(219,8531211577286306),(222,22995357327),(226,8354667072948872),(228,59882181),(239,525152937638898735780356),(240,4331350159161081905),(241,4406372996511799),(245,62490254),(247,29976777892),(250,17624056815780),(257,7984500742729),(258,21043475932690),(260,2292129434739424793),(266,16655125669522),(278,4041640795969715743),(279,17075377134292),(280,1025688345957397175817),(287,4259603439528736777),(288,16998722261159),(295,33330098216),(297,17624041872548),(308,8776322380775464),(314,302628881540954731460433602668),(315,1173624312962461248060),(316,26130208045115),(317,4477021452532756),(319,4006951489753675435),(320,62229065),(321,4006951489215751851),(323,25550480554),(324,1034821963283160926724),(326,8810276530517658),(328,1182763120097559780877466),(334,101029),(336,7472856982415944),(338,13219151830079),(344,8744182524476),(361,8741140014583839),(370,17074703650979),(373,1803975879486082052),(374,2292234983700726331),(380,16808968735),(382,529930752651280512196105),(383,3591766269508623),(384,55677125),(385,59871429),(386,31328407749),(387,59877573),(390,32263462030),(391,13483945434861656),(392,64072388),(398,600772070704815685846519446),(411,27963249287),(412,11548249968366105),(413,8192407150157),(414,2051487103507484191878),(418,61186757),(421,61180553),(425,15970888681608),(428,8847113526539938),(431,63292097),(432,14320679863449),(433,62758091),(434,8494098757800584),(435,15418175045695),(436,2183407864999603737),(439,14677735074206793),(440,22829382801988),(443,9023439091300913),(448,4477020381945421),(449,51207214),(450,27025825415),(451,16590437715113),(452,3912966614556169),(453,11759150042745870),(454,16383207118022),(455,14321487285390),(456,16383207117966),(457,16383207115918),(458,16383071587470),(464,2292128880022285849),(465,1948551218563944980),(470,17209454072986),(478,4349789523488366767),(482,8606205913668),(485,14786179920862793),(486,33081648827),(488,4294230028402379918),(490,11970670340647492),(491,11969020535539732),(492,2183901960995908116),(493,572496795310984970644500),(496,16042431721685),(497,5911824375046506504),(498,127701),(499,16797136160916),(500,3825926647516031552),(501,30253356167),(502,6903391588219657802),(503,26199199101502),(504,31192879769),(505,8177645701632135),(506,3885168639929294011929),(508,16246161098813),(515,2002134881976193540),(517,17625670340807),(519,15835320110743),(528,4476813820862029),(529,16516072374833),(534,4494255868762229910),(535,55919769),(538,14588160048212),(541,17140997254809),(543,17072545411192),(544,59091656),(545,63292057),(547,4330716842059137082),(548,4477021459099733),(550,2255606058820335643),(551,8775230137141384),(552,32274486981),(554,55399466),(558,62740111),(562,108197),(577,7895482433323089),(578,1173406871822944452122),(584,24202299093072),(585,17622442811591),(586,30256771280),(587,8811378329097365),(588,34418833616),(589,34418831568),(591,7614420870335624),(598,8742592823273640),(600,59093199),(613,22279761463817),(615,2111592775940837892),(624,64334021),(629,8601228251555948),(631,2291987043023354927),(632,27020857723396),(638,17075645570742),(639,4439967002313991318),(641,115413),(642,2272956331814239162006),(648,4186670233060135433),(651,8495335842613384),(664,4041780017594922015),(667,17074703667368),(668,8742243840086558),(671,8636142587293320),(676,16522931183808),(681,57767577),(682,121457),(691,123117),(693,59091664),(695,19630979102),(698,3717733466524409408),(699,2292234987869616190),(701,20218437193225),(703,32407133838),(708,32275012782),(709,4477021452540489),(723,6633704478092597808),(726,12956179172989481),(727,3887010299645954146889),(730,12956454058762288),(751,1155014981080157816892),(755,65887403),(758,14320674886286),(760,63276686),(762,63029955),(763,25684435627),(764,8777776389260450),(765,9024343482153173),(768,16591650660015),(779,11971292707461705),(780,32400837807),(782,17072550654041),(784,31322889383),(793,2255782325351905339),(796,12674084645129765),(797,25855332248661),(799,16655125669531),(800,4638442182970540201),(804,33752183979),(807,3027305320353377849926),(808,17068634194497),(809,1024624368480483019780),(810,17143550546628),(811,32128192679),(812,31998186126),(813,27835850887),(814,14539888233848351),(815,13449173917031486),(818,27296102066),(826,33319065665),(827,7081983121665035268),(828,7172055114212445188),(829,204595),(830,4294723985883095215),(831,13799293733342726),(832,34405962916),(833,31752735),(834,4620287392188786801),(835,25012296767),(838,203529),(839,207625),(841,14317318129744),(842,199439),(844,207631),(845,157461),(846,15489718126728),(847,23381431069204),(848,17074704208552),(849,6697836187831438),(850,219929),(851,33604335251),(852,4060742680068791885),(853,26197923905),(854,17623897397296),(855,4403346247802394),(856,7472847441398302),(857,204577),(858,2256100293058013716),(859,3947873821806095),(860,203557),(861,15828877396617),(862,1034912775658805414404),(863,33483506383),(864,23384642853449),(868,201515),(869,67224272),(870,4403583263815313554),(871,164653),(873,10387094950403112),(874,156425),(878,62236869),(879,64311461),(881,32805065364),(882,215863),(883,16521157191757),(885,8178472619974345),(888,34558303981),(890,14940098106510),(891,13412679838374474),(892,13766487781513),(893,32125832847),(894,4493411031109430934),(895,64073941),(896,208709),(897,7732335187937758230),(899,2180467588098120782405),(901,215881),(902,4476029670761226280),(904,213837),(906,17209721459866),(907,4406377427802697),(908,211791),(911,217935),(912,15285306875051),(913,33336392780),(914,208721),(915,3876132708717076),(916,4476029670750441492),(917,215893),(918,4477021459104336),(919,22831664503370),(920,8738530574004287),(921,7444104811786046486),(922,1127200186143294134810),(923,7732475925962986522),(924,2309849960701567523994),(925,1025255083605281739782),(926,208745),(927,215929),(928,20217631100425),(929,8174891275718697),(934,220001),(935,62741675),(936,24472538767),(937,16593392077966),(938,54105771),(939,199463),(941,26086294662),(942,65631907),(944,59855013),(946,11794198722288202),(948,217969),(949,1016519721563463126084),(951,13353361941641),(952,2255783218302982729),(955,26086294679),(956,9024342274187465),(957,8459668265689152),(959,26130210396737),(960,47270111824),(961,13449174318341663),(963,13273114617108572),(964,11760322838567497),(965,3609645559735943199),(967,2292232715553500703),(968,1173570163732780195902),(969,4265433515735120),(974,17072528080927),(976,20217631886863),(977,2292126543291644975),(978,14594734617205),(979,32400839855),(985,8177296161661481),(986,4042698122697148992),(987,7260510164123176),(989,2374702359801785057456),(991,15489711562376),(992,33350342356),(993,12529525124648),(994,4403826936893200409),(996,4406377435939408),(997,8354456611933320),(998,9023168515707452),(999,1108825958293239254543),(1000,4406446555965972),(1008,30115922457),(1009,13237654151786025),(1013,1163781420304977717448342),(1015,17070916944473),(1017,22967089928777),(1018,1173624208030241443920),(1019,59078292),(1022,4330716830105901632),(1023,7891833059590184),(1024,13386914744025660),(1025,2291809883942841887),(1026,4330928486095037005),(1027,1948551218833166868),(1028,24205521631312),(1029,11688991352199753),(1030,12117488454693),(1031,6204154121833508),(1032,3068292482136298511),(1033,9023792384680112),(1034,3910212324706831),(1035,8493755160693931),(1036,13479879285156878),(1038,63276715),(1039,7472856566104094),(1040,17623907652668),(1042,119461),(1043,31721608356),(1044,62496963),(1045,17209580414122),(1048,4293417954743442986),(1049,6204150064892424),(1050,1034912703361620644356),(1051,62227109),(1052,2996169749554024996),(1053,2292126612278763039),(1056,4329374946900875816),(1057,26745981390345),(1061,2374900870511089788054),(1062,4406376756714057),(1064,13449173369910831),(1065,23398797477),(1066,7891760973889048),(1068,8459658733853248),(1071,4293630996130062383),(1073,32400839343),(1078,26204996121),(1079,3665026476184084),(1081,55937177),(1088,33483494083),(1089,8740319682136606),(1092,7472855760794654),(1099,4477020377225788),(1100,3027142944476187890246),(1101,15419367014431),(1102,8738523177845311),(1103,14179742852239),(1105,2292126543291643439),(1107,6412231034306079),(1110,22962928652814),(1111,63298755),(1114,566865534806481813436712090),(1115,6777820217000372809),(1116,23380216818244),(1118,13378805574976060),(1119,32805046932),(1123,4186954599242474632),(1142,3608801138037805592),(1144,8601228253128764),(1145,13449174320438815),(1146,8455814603915816),(1150,14595423796293),(1153,8744182524478),(1155,2217651559315804569641),(1158,8670293209736358),(1159,9021514938612273),(1160,32260022326),(1161,8741141908353078),(1163,8777498014091400),(1168,26267918588990),(1169,13378805572868668),(1170,4510367901828068495),(1180,4474336688054746648),(1185,4330716840452742720),(1191,16384952213134),(1203,3102076522762760),(1205,4330505725887679040),(1206,14679316294048324),(1207,32262642240),(1210,153009814998457154985993873951766),(1218,12530342723112),(1219,7472512969771584),(1221,23376050819604),(1226,32252156440),(1227,124653),(1229,9293627406422532),(1230,17074693660737),(1233,17624583206575),(1240,4617537900775753737),(1244,23380216818196),(1246,32271030880),(1256,4258728515109953613),(1277,4475043136369098810),(1302,33336391744),(1304,13426093228057),(1305,32245348973),(1307,6768198341918239),(1308,16035036089990),(1309,7893279125298216),(1312,53304491),(1313,65397473),(1314,2003119425784651268),(1315,13766353039497),(1316,6768203828851752),(1320,2273100658525699920039),(1321,65893547),(1333,109210),(1336,8460429710954664),(1337,2183901962205182025),(1343,9023586195264049),(1350,4265431905122384),(1351,11759150178277958),(1354,9019316173556233),(1360,4620181697868947631),(1361,16034633436815),(1362,31457640107),(1365,12806295977535),(1382,17623906076732),(1384,59089049),(1389,8602973934139),(1390,16035440316038),(1392,8313699092953108),(1398,3753896878680609340),(1403,13838695605385),(1406,8390129546748476),(1409,52529817),(1418,1921997983236976035849),(1419,1921998196476869644842),(1421,2143576213353649967630),(1422,17074701566105),(1424,2199348791139014054414),(1428,21043878585877),(1430,15418167195706),(1437,16593392080073),(1444,33345077401),(1450,63292117),(1454,7444423398635118157),(1456,8388131036421798),(1461,16517667527226),(1464,27970078361),(1467,31854513807),(1501,14183085425233),(1509,16520375747153),(1512,59867813),(1516,25819966619),(1528,7472301448931359),(1573,17693178970304),(1574,1173570164834440355405),(1578,7083486392946823),(1580,63036099),(1583,12871251077267),(1586,1173551410118320487483),(1588,2199422119911302156368),(1595,59091651),(1597,32263436909),(1599,33484286660),(1604,7894516075888680),(1606,26749511816),(1610,63014509),(1612,8317829131065424),(1615,56732355),(1621,8670639898856598),(1624,26267917517371),(1627,4474832021276622895),(1631,62743211),(1634,67224271),(1638,62248133),(1642,25009398918),(1647,64078549),(1658,30256767175),(1660,59091573),(1662,30256766665),(1667,15418972502080),(1669,27836125871),(1671,109243),(1674,7516410554539614285),(1677,2180902467831573027401),(1678,8742249091680456),(1683,61165733),(1684,6203878968185385),(1689,14311925762056),(1701,10351220562611727),(1714,62223531),(1723,53310635),(1725,55675557),(1730,52529829),(1743,8315216172996622),(1775,2254761506879107541584),(1797,8317004495751216),(1856,8316592448919611),(1877,9023165033402429),(1891,4258729892197210689),(1892,4402421487757457456),(1952,32400825992),(1958,6977933679333511),(1970,51728549),(1971,17074032578728),(1974,33604335282),(1976,25854794590233),(1977,61182149),(1978,6597218146119605291),(1981,11687544483519044),(1983,213845),(1985,26080786054),(1986,2125489689979423114394),(1987,62740135),(1988,33483506396),(1989,13237930102648345),(1990,59095241),(1994,8354875116201114),(1997,62747819),(1998,13356719748742),(1999,32275028708),(2000,26757124263),(2002,8741766846042225),(2003,27952979976),(2004,62217387),(2006,32262415015),(2007,13353361944200),(2008,8493819694731312),(2011,62773993),(2012,62248169),(2014,10384342939601924),(2016,24204447889481),(2019,196437),(2021,25854794584089),(2024,65389249),(2025,213885),(2026,15973171958408),(2027,67236577),(2029,26267917774367),(2030,55915673),(2031,57750681),(2033,211839),(2034,196449),(2035,59061396),(2036,13449173915688479),(2037,13838695608980),(2038,25550483114),(2043,4620287239821255245),(2044,13484350219510806),(2049,67232481),(2054,196473),(2055,26080782982),(2056,26267918560799),(2062,29712021170),(2065,16593392079502),(2067,196465),(2070,16588417604744),(2071,8177094997658248),(2076,34418833624),(2078,51304494647),(2082,59093200),(2083,8742247209218240),(2086,65389264),(2090,28639315078),(2091,4477021460677180),(2092,2292234988135164493),(2094,4620003840698401357),(2095,63292105),(2097,67224265),(2100,64327877),(2101,55939225),(2103,13354303825033),(2105,26267918594622),(2110,6677217972756),(2112,174925),(2114,33474581161),(2115,17623916041296),(2116,17143555274960),(2118,62773988),(2119,115401),(2120,33483506384),(2123,26267917808190),(2127,26267918594670),(2130,26267918593134),(2131,64338074),(2133,1173569881637981285913),(2141,61188293),(2144,26267918564407),(2146,14251012465807),(2149,16383207118025),(2150,8706511870202504),(2151,1118157381129707490326),(2154,7426338010087594570),(2158,13483048582552138),(2160,67224280),(2162,62230725),(2164,8812267649719962),(2165,3753896878814827068),(2170,61165221),(2179,8606205913620),(2180,60120235),(2181,13081846045850),(2184,12527377640984),(2193,23450420014623),(2195,17059104718391),(2198,4042273701683843680),(2199,8742233087984153),(2206,1173497824663765557310),(2208,32399263913),(2210,57767572),(2213,7444104398663094806),(2218,1155105406568379756604),(2219,3357092140772245016),(2220,27971654791),(2221,15969947823752),(2222,8494028689579144),(2223,13354303829641),(2227,8742248554809544),(2228,9023788612148395),(2230,62233803),(2233,29712021162),(2237,15966585308808),(2238,24202298038857),(2239,24204447887437),(2241,67224277),(2244,3428939450392531495),(2245,16243344099390),(2246,6697148184820784),(2248,6203733590430247),(2249,34423014078),(2251,27836124337),(2252,15966585571432),(2255,24206058500176),(2270,4042486463483641896),(2275,25010143807),(2276,20218434833935),(2277,13219822921387),(2279,6489096157701104168),(2281,16447352950406),(2285,15416556582958),(2286,25818655807),(2289,3826102565609973824),(2292,16522794081353),(2296,3465313213546520095),(2297,12530342776463),(2299,15829951401609),(2300,31320526473),(2304,16036109831814),(2307,9059457927859368),(2308,16448426692230),(2312,721421810836704260),(2313,61164169),(2317,25819962535),(2320,25009410213),(2322,5921432907567134),(2325,62248101),(2327,4041146698897313823),(2329,12530343563431)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27896,get4 s27896 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27896 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5198b1057c15e070814601085e625a801625e85e212882d244f872a64a8cde0e19dda7919b8a79b85ae06f8fb1128c94e41384c23b0415f01085e6178a32e051815e18680e6408415f004801605799aa051896a2538aca41384ca3b0415f010891a16384ce12885d23178c46057423f6b0866276a41c32fa81470108d7e070814612e946242b41c305181c23dc84ce42b41c30708146178804230c87061dd891a177823e21d90e613385a240d90924c3874a794857a3ec423f0708146010877625a894e3d88f561d28cc62b48f8e2af9ea9070c146440908a4388fba13381ca3d64147440814643881ce3ee414705191820738ff1051cfc216a85e20108c321c1855a0518d5616a8fc2178804230c8706156814620e915e2b6891a070874a073a27a3cf8c1621d8fa5083c83a8be414724385e20108c321c1915e2b6877624685de005895e0048f723f3887643991764118dc608f85a2450910e0518cbe1e385ee20b8f367309e52381820e1948ffe6b8517731b917545fc65a6ba50430c09c293bad6b24109cfe0bc9dd9371d046305918117fc1be17f4557155933e55b855e557455737185568f84dc74eb855a4e24d9b04e8622371848a45f8d9a1814d3f20f98c91c2c40e05585961c281b23329a1657f47ab3039efe3ba8c75059c72e2f9878e34f87aa05986424ba56bb04488ce1f544f716184f55a0c3ae5a096855acd0420b882fe75846931a18692208559b56696b272282f270156b30ba830275856af01983652cbcb2e2c99c76735824a6c44ed73b59db27708b267714ed73b58b3a2cb9dd13b5ced676d56876348b362d09eb55a0cb322d19ea1598c2f26ca47a77699ba21e99dc90ccc3b27049bea0cc9bcd0e8d13e0e8565f0b2904d2bbc5862bb564726c9a394bbd6464bb4b4b1ce8aea2b88ece2d2513f035913d552c1ca4aa5537552981950fd5568ab524728697cd319d89200298291f7d2461f78c654d4cb3a75e47e702587e515fd35215f9451116c45a15f85824d3445b116943d187cc0e2f9861e8394f3b3ce943d54ac8e623880f54d8d0b24ff52e35b1939e002969947cd33254d81ca47c44e777c84e674b51b74b891b654a9361224c832224564f303a20d052c14a4bf493f218893d4b8d1b669c82466a251b76b1952a70a50ab4b890aa46d564b50e980e0029879169c5a64c9564742c92a5587cc0e31b8be63c38c75546c1461609ff280850972a08b0941ac87229b5023257896a2c39051407ca1e5464ed72c89db9227c76a2274cfb1e08bb1327c20e15f9ca1306c3ee33e4aeb1ce96b9241cb1e2ba40af0a280ad226c82e327481f1cc8ed5118c906408421f09a8461056c15a0874813204881d0f5cc1a42542270f58225222c25a41a46c35b886c117ec88a226452332385210d2c34a17e501b406901d3e7c2563e75617323a1d1583c1c64fe55ff0108019574cc327a0863602955cf07395ad571c1d207293d115cc54615c4cfb2c18cfa3d34ef73bd975d56cc4ae57355af07491a156ac1ce4ea556b0739445559dba676a87a6775555b0ee83ce517555320aa3c547fd1fe15b91c1553c1d2470554b17b97c93b5c5ee23b8ed554ec5ee49652cf20b92cd1bacabe1ba4ed71858ed554bc1721f155271db8d95465c8f246555171dc9e75541d5064be547b51e92ed544cab22af93fd543cc0216751c707192a9242c196242414b05291c5541d1c200292ad530d4c2024931153ec1726b05147321914515cc57615c9341461d1865db5287251a2cd2bad2862ba54f35c580924ed546f51b977153bd3ce16095f551bd46e4f354cf48c857646951bf46f94cb4bf857649354ab2f980f5525c1c64e953974e592ed51fc1c651252472ab9245154c552157938151ec1c6510546b0358772447539746e800a4a9528b511800a60652731858f1d47ae01a7b8519723d80f5461d3d2002971d458d272469515767c9399447d11e1c9512b31b85863d1511f1c887f622b892942fd96e56150634ee93d22bc93413adcad618044ef20c84ed373c0360b0447b3738eb50d9c47a0d9505f07494a9377cdde1d287365ba50235e597b6601873260c4eb77889ad21989e11269d1ea54b49075dd89050c7c9a67cf43130c4831e74242136b39e161999e1100fc03e0844e0b2a3a455379c3ee7d44ddf5bc87325c9431b0c690bd1a6c69a7039ab20999d79369c3263698af5266c0a6012c04a01443372668335376dc420bb9d1d373cdce78586666b34dd31cd94d1373c65a1979ad5310cc4278c4dc36979ada0bb9a912fecbfa7894db77429c2e0bb9e0536cc2322508ec135cc13a6bd4bd72f59cb9310dc3a0bb9d1530ddb320bb9b49216c7922164bfb74482ee70d4bd76f482ee7264bc737380f52f0c41a145499b2669b4a0c49b45266c316408498755285d1230c6624cd42230888eb502bc9f631880ad0c6d0620c683166d846ff0be9e311a6c69a697826a70e469b098825e6b5458b0dd8c41076cd7207644631988461) (ReplayFast.packedGroup 6 0x3d882e1e384ce23f9fa224784b65019506608813e2848c0e0ae8c3e8678efa352840a5a9864a05da289102c1927e8998a60884ce00c8a1228180f6847860223f86be102855a8a2810e12c85ce1ca8e51102cace79e84b229b419300c84ce281a11e18086be2478ab61d3819217b8466384840a4268a1222686160028ace5459419102c4ce00c8ab6064846638485ee1d38a0684786027e886be12d840a4bf849a61087722b39e75126c5ee20b874e2ad952e403440b2ad846638d8f1217b874e2ad8a0684786027e886be1028ace545983d119ce22405440b281a11e1809fa21af8c6e2b39e761dc941612292da5898f2a7ed419300484ce00c874e2ad9fa21af8a06064986650a914a2b398624658c6e102982e1dc9e2614b96b63fb848a80796321f59fb61ada1b9102cab62d2900628696321269521064c4ce00c8a0624781920029431064ca121d38ab6281891e303800a50b8c6e3fa8b4a2b68ae6503946a4d240338479fa2281891e00c97aa03d800a4f74033133a11e7e88a0600c97865e2978e2ac818f465961d00cc4ce8479fa223b8ab600c93ea4fb961e4fc4033247800a00489121338ab623b86be2b3878e8479fa212d97ce4a390ea5f490ee43c8c6e20d813e13b968e3fb810e049801a35a80322f7848a5808c167ed85823c7989a3ca8f2e3cd979a7bf8dca1f587ae1ad85f639b81920638cee33c8cfe33d89e6102846513bcab615d852e13c81963579e063c295961649fc68609601133c6be7e8886a13b88fe281891e12d939621d988662284ce605944261581ae043848a4c5a24648848774a2887603d981e4ff8be631b848a104922121dc00a5098b16512486b847891e5f1978200293e513bc4ee28186be7e8a11e1808ace21a891e12c908253d44ef8479fa21af824229b8a06180891e2b3886a287928a13b946678c486b621981661585ee2af9e1913bcace287928a78c919613b8bc51f4d1da4a38a1a47b472b2b38a6e1f486521ca9eca11083ce54d9bb51f4c7d26218a1e5f247d328592451cadba211086511c1c70671d82ea75447070c082f26fe46ff1bf8a1a28597b91bfd20e61b46531949c3a1bf9d79194c6520bd8302770465371d82fe707461f0b89a55186c2f273a45fb508800a61245e70048edd178c3ee41345df18f8a65082c57208293d116bc3fa2b345435448541156d6d65a78ab25a945435118ab650144cf621852e06796d1132d9c217e8e69070cfaa17c9079057c1f207d8536143855e1518fa9051c96e07c81ea25480b72b4904d010c01207c8019005dd5678e4013004804263b81c1004c04217790e664f885600480163d68f6256d9a1e3d44017004804264f88560728fba0108fbe56d9a1e3eb401301085de4398f8e00580120728add010c04202d998a05780b625c81462538c0601085e625a85e22b484ca1db902e4148b062de8b6e1c18dd60ed95a2133854214c8abe15691e1150c15e4368f8d133c15e1779db67709daa75f865a14c90f9132c15e16a8146335415f02d84ca432815e3338be9057c15e02d44cb13384ca02d8cce15044cb13281461f490b9150c0b65498041132c4ca133804202d876e4148b0625c81462538c0625a909233382d22b49e4e75982f27b544cb13284cf2fa80b5132c0b605180421db90522b684ca1338cce42e909e434908a84f9f8e30b44cf01080b61db8972051894e30185de25a9e921949eb1132e0be02dc14601085e602d81c213290ca42e909e4248be6101908a13396763368ada1ca44cf02d84ca432814642e909e2f9909225c894e301896a2b08ce67fb90b5132c4ce1c18542132455b05194aa44644cb05180b6339894e25a8ac213298f614c9e45132c1c205180b6454855a33984c9156c4ce1c1854301085e230c44cf02d84ce1878541133c54213385f23ef44cf18681c2150883e133804217985ae41496761cb89223a29fc615681c2005801221a8f4a10190fd156c55a83945af186854202d81462b68cda17c85ae1cac1c205189722538c0601085de7a4872a7ac8e5a1d991f91cac5de05189722538c067a4896a194c6d62b49ed5186c30e25a895e2c3854202d861a187c01600480922b7461b414814602d8ce6253896a2b0854225c8c06010895e1da8a5e4ce809234285af2f98fc9150c1c20518ca1133c8e223a915102dc1c225a814602d894e2b18cd201085e625a85e28cb89863ba40b702d85e20108c321c1915e2b68be240e83fa1dd814625a894e2b480de15084ce44680f64498fbe435883e2f987aa396858645c865a18744cf23a8abe133874a4e8454340e80421dd915e25385de8a086a63b08b6e34044cf05190f643f8fba1508aed02dc1460108016178801246491523f788e24668c0e133915e30c91222b687062b78586072a27a3e3874a02d90f9133d1520518cd2132d18a25a894e2b18042177992a4489e8e1d485ee7aa876a43e44a31228429070c14645991363f3415f6628041051c5e617880428cb815e)) (q (ReplayFast.packedGroup 6 0x3e4c0316a8c2e30096b9084ccc21e1a11e2b58212157854644e93aa444939a3038789084c886158891e30c800a0848cf24684213303891e158800a1e18ad6847860223f8cc26588f2a3cb9efe39f8cf65418fe24fb942e3589f964c58a0e287810e4cc81ae13b85260844cf76588f2a7e98c863bf856130cc78682287f62b5a11e180856233085aa33d93a651393ea50a910614a9dfe576859e30c941533dc886330891e33d8cc215888861e1a11e2b5860234288fe16a852a07192d24a395da17b92be5439dfd342c1c64934cf3247800a4ea8cf2481915533fc8b24154cf330391ea8394563221856102dc95207a896e02d45635aa80f63308cf2500940614c856133cd6aa03d8cc233c855e247920633dc1c65414cf333091c533bd06669648ab22a8cee0b882f26654cef66082e66714ac72b19ab5324c06a006450b1428c9133ac5967f64cbf32f98fa64582fe6404cbf32f82f60c0999532fd9c60be99811fcc7f222a99c60bb9901328dade6c98c966c84c7722b8de930fcb6e24c419306487992f8cbe256f4a7b29e871930bc9161db8bde23f9482390880240b4bf33a787212fac76e4474be34d6800a33a4bdf1db8b06035911d2c5cb1676d4bc705584d5103c40e1354aef2f18bde2bb9a592f7c2fa0bf9a5d2f1dac269b82f66b64b170c09c192bbc3026ac4adf1db8b7e3654acb0bd9c592b1c2f66984ac30bd9c552aec1260104a7b1fda08921ac9be21a4a6751791ca0719305068ca7a02a81a1297c05a0064a171fe9219190c9ea1904a072818b362d09ed1281deaa2ca9ead05ec63e0294053029817a01449e71d287364f6473f074898649f873e4a649871d287364a0497f1ea8ffa5c4497b1ea81ca13340b302c970d25cd3b62ad93c525ad1b20749421257d5ce4e7494f17e80f524bdf2a66647e331687e1244c10a00648e32c196c11cac8e21ca9d9a0b89d291cac2fe1ca48e37819d0a0b99d6d226ced65a08b3e5a148772eb8bb22948cd921ac9b22eb42a30a880f91fac98e19888891f5d5428b444cf1e584ce49b91ba07387a9133c4ce24785aa12e92ed1e5c91e132c4ce1ea87d62198796822872e1dc84ca5d997125ca86ba4f197625c48e5e3879fc6808849648844cb219a08a1dc872e1fa92f64bc92a64ae8c6e23d8ace14c932a13247eb51f81c651188668228c6e1dc872e50493fe2af88f63bf86ba37b47971ea84ce1e5416b1cc85ee23b878e4b39ef63878e268a58e5605a93151f5c4ce1ea87d64a298851f5ccd61fa87d602494491fad75e58e94791f5cc0e83180921f593e638b93fd1f5e30650944cf13387a91edcbe61ed47ab1ea980616a90b212e986d1ebc1fe0e647ab5d3987214c8cde00a47a31e884b64f147a316a8cde1e5c4c658e42df22a87960b882de640479766082ea63e44a3067819a128472b0bc9ce51afc72a1af9dc11cac2e20bf9d511bdd2ee1bd90b2897986d1bdd3fe07298051b4d31a07291dd1afc2f273c46b306a892d192de2670d82fa75d464743195d1190ca9605040130049fd5088c01208845f7004a01d078c0120784593004a0dd156c012862451300495ed13cc01245a44ef004a2bd126c0127d744130048eed102c0127ce42bb004a0a9064c0122fc418f0049f0505dc0121ac41670049f09050c01225f401b0048019045c17600c811660382ba1024117102803204593fa004910a31b848a584858210492061264117102818e00c84ee16a9362045a0e63ca8f2e7e98e7e05084da14b856245e80f62f494d60668d99050c19212280f67c59369045c3fa23a884e303890e122936a15a939268780f61e38be61ea937245c8c76224961e3c981163b98aba05981421bd851113bc1ca102c4b610284b600c92a24aba0e63ca9fa613c84ee03d44f312d92064ab44ef00484b63d7a0aa687800e48e8d9a14b9001126c0f62f4a0aa0039a1e366440b46b85821229211063cc2600c84b62c78cd22b3817606392a24ab932a23a9e4614b923a687961e03d418f05d8b1e3098032334818e2ac8b1e0ae9379063c18e60382bb0729405063cb1e2b39e4614b818e064da1e5a681ca4e4418f06380f505dc03212d92b260481ca50240331af9fa284784ce00c819205d98262848ace60a8ab20ae97ee66284b229b95020f385ce77042bb0649fa205d982628180f6133940a244803228484b64ac878e18586d2122962105dc90e00c8a0606480f620b878e1339fa212d817610286160ae940660892ae30387ea1e542bb1858ae203d882e1e384b62ac919631b82ba4aaa156126440b03d97ea5f98ab246582b905dca0606480f600c84ce7e881762ac91960ae840a305849b1229619102c0127e88a0603d8ab246582ba50091161028f2a3c1a022852959e5868ada0f980d608887a1102c0127e88a0603d8ab246582ba50091161dc882e1e388fe7bf9fa613c96a28a2848a043812658687ae8628f1e19086464478ada3fa42bb31b8c0e2f98f0e45b417724380322818192) (ReplayFast.packedGroup 6 0x4c282d22558c2200681160cc8aee3a18b96192a2b221e964a1cd8dda4b0487b1738abe2758be625387363768c4118eccd21738cbe09b842b173801a44f8f4e10a833201389fa0e9442b03ea05a2dd887a0e9806218e42db8c5904e0b681fe7cd8956259842a003823a1b38c1a0e980de0398aee1928dd60458736376921648f856a4b14ddb0728172507941a593940d375d1be072944e05c94024e9852e5704dd310ca28a06b81fe25984a1372d54e50e4dc725a97e25ce4d9f2af93f916fc8ba2eb430b0c28d9e16f4dc300e8662009864201e83ba4218d11257c95e4e2496b25a93bd320ca5a3204db77769042762446b11aa395366c87e024932691294c12d2cc6e2ab8b49358cd620be82fe7104d7f0e18e9d358de3e0bd9c8125ec4ce1ea897a07493c520ec3ee20e4d47011804e35144871048485357cdde2f8c0b24ed45731ae8ae21ce8eca547453f155820a14f85722f8422f019806237e822d352c1ea07c904d146c51a2364cf3131969133bc8fe245904e0698eaa14288d92c5c4ce498873a497464b1928b160bf82f671a4bcb305a0b129ccbca29c82f20c09c010eac46a11b83a9333cdc233c83020ba9aa5331d4ee5dc4c0367799220c09a2500fc03e7114b0f7149e0e0c09e6d2a1c52614c907d00fdb6678e803e72f4a733768bc9269cbaa26982660938d49269c9a629c825a33c9a5d29cdbca0bc9072099824e69f49a76f89c760969a6d25bcbe6127484f2a58a8241348034818be616ca0ad065c19642880ba40c45af16b861f1e49af516bc1ea20087ee16b80e603b880687a86a916bc8021fb86a2159e4261a743df25b8ad102dc5ae02d435f1a98dba0e2862e0ae40b741b80b60d743330e6801902dc3320f785c602d81f27d480de2b38b620e9804e17d43df0cc83de02d81f27d48ace2e280fa144c12644f40b741b80b50f7d06e0d7c5d20d78d010c6ccee0bd83190ccc3322a3906e4cb8ad226d83de14483326b28ace0d79f5207ca03a1748b8a03e841644f45130cc9aca12c8ace0d6835e7d480de8a2a32680e8b620e9846e8fb43df30081ad0ced1d24738566467433341b80b6340431b1879a590b7cd560c6935902dca720b7835a02d42df29c833a33189be0b740b71738a720f782de02d89b62b48a8a2a18e290c4cad22409f2902dc5ce29c833a2e28d262df8cc633382de2f48aa202d8332045884e1d2819e066848a17384b629c833a2dfa33233382de37885c612c83a208c901a0c49a528c485125558a5d213ca720b7833a3318cce2f48aa204584b6067964a42a92e23ce88f6213852e303a2a90ccc4b60cc89a661e987e50d88f631b8c9a3c29fc67ed848a58f49a71d28736234819a0aea2b25e68856144918d0ccd80a55294010b7ca720cc82de2b346d316989a61d486d10b7c5c617381a606a803212d82de0f78a722d88b8a3318b7e349835a4cb80b624b94d617d84b2122812630883a20e6823203e86a63a180d212785a62c381150e6c08e21e80490cecace29c43331738a7200c85c62b38b622e28b7e0d6932e11384a206b88ae8b98cc68cc8d2612c84b6122842a003823a0e6901a0c48e868c4824e0378e621b395560cc8722045873656943134c294768c683120bd83392c3c74a3744a73173904d15dd29648d857646a46ff1bf8a711f4c5424ca81ca4de46ff25e87d2072a25a1bf953118cc71e1c886322de8b0d355d45614b93ad352da8669f82f269d4d0b6c49ad60bc9aa1188c6223864cf771983027a54c9352988d9201c806200879e324406b1fd87fe01a4c6b2388db530ddb3e30d830231a4bfb2fe8cf60bc83026fd4cf775182ea71a4cf369582f269b4c6b5989b3d310d2c22f992b5300c4a21134bcb7569e3e0ba9c812eac7063104a5f5a5960a15993f126fd32e11749770bd9bf10cedbf271383460ce9b368f99bd5238c8e20bc82ea71248e36fc830274a42db0b6965d20ec36e2ea47eb4c5a102405419325d81911c3c83a44c416b2128169116c45211643230958321190c0261fa45e30fb88e1158c732403451f23c961d142cbca142442307b8a5d06cc1f2190417716581b205d85165858422050422307aa1ca36e88560818ace1c3862e202890226f8ad22a287922a1818e236421307b8221057e0063308212158891e1e18886847a08a1fd851e07c815e3ae80b631a88ce0fba32e33c8fda0718f79147c8fe084878682287ee06781ae22185aa330891604985f6300851e3aa84fe390875a0fb913e19b8c8a14280fa135804e285451f23f821206785aa06b85f630087868228cf61d6851e044a2da10e85e133dc8fe084819e06b85f61e1888616a8cc233d8cea19b84d533dc8fe084819e16a8cc206b85f6300878682287fe1fd88861588cf60fd80e203a806a90d85aa7f684d533dcc6a23f819e06b843223f819e06ba11e247850e14d84423498cf233d8d0a1cc81c60af4d0b07192bd33dd3ea1cc941533cc00a84b8f2a7e98efe50693ee3d1935530cc05a))) (q (q (ReplayFast.packedGroup 6 0x1e694a205081b20b18bb203b91b64c2457f2949a4e4138a2a28f81e232f826e3528c4a06981aa1ac81162a78192050457b40f8f6a072953a5f845776c89e8e7af8642737456b15a9ec67af8b2a773456b53f9dda2c88b3e777451f2459f1a3f58929116c7fa866445778a830271b442b6c49f4e2c99b15109dba66e783026e3441b45394550f5d62a69943c7416852e43042870a183c66b942cf0a182ce0f1de521989e610a1c2866b886667954287197917d089c6e21b986ba5c885ee5ba41770b481fe03b80ea0318176909844210ba28a3fba03a0e18f7505dc0ea07c826e32f81760898c463148c5e31689ce012801a0ae86021a48106040844d089c2d207f80ee07c80c610680ea32f81fe06782d203b85960318cda335a11e82288fe2f781ae33b8a160a18df105dc0ea32f826e07f819e0b480de07c80c60f1841208981762c083d633543c70b782d207f80ea32f826e03b81f203183c6106c39a3fb8cd90f1c19e03b80ea07c80c63118c5e316804a822801a0f181ae3dd838680e842604189fe05043c70128ab90e6c4d619b85f50b7c2de0b18a9603a8cbe09b80ee0318e4223f8cde0ca8c5a2eb42df2a5895603a80de07c80c60b282de35183a600682868fb84962f142df2a58a9e2a680ea03b81f20b784960ca891e847a08a23f875a13b9ece2268bae132432b0318cd90b7c0c616642db0a68ec1093c1be4f141176bb8c91031c5c610680ee03784b600c84b217380b616a83c619284ba03181161159b566cb83026d4411716a85ce02d82de106803212d80ee0f1a3160b6845a12e848a15d864a037856a093832a045839a07298090cac32a1cd81ca4b18582485432b0028f3a160963d093c03210685ce02d8d4a093857a50d86ce3ce964a6878abe14785f9031c5aa17380b60b7841a00c84b603b8d4a12c83c68c582da11684ba122857619280de06f824e031832a115856a15e86ce80e9eda067a28a322842a4d3457b1cd9416279941a507808e2af851e0ae940d15ac5e22fc445715a86d1093c11650040c716a85ce02d82de106803212d80ee12c83c612e848a15d864a0318abe1b59c161a5865209384b600c85ce47c964a4e0945632787368ed85e250640c702d85ce0f1a3160b69d7e75a9cae137845603145777c3a3f22268bae1bd40c712283c60b684b600c85aa4dd937e4d7875242ca03a7b6819e885a28a3228429001c0c600180c915ac3ce1bd424f1b486f60f38b3a2269c227c3824e72b44eb0498591106c4b20b783c60b685c6116841a22c88d685384b60b783c60b685c6116841a5298c8a2f388d612e844e1228032334842b02d85ce0b782da1168cbe09b8d4a535812610a449f16f80f9116ccca6bb441b12d80b60f185ce171a31612e8cbe09b82da0b78032106849e7b686b20b285a633481161139e8247c8bd21228f863db87363e4441b02d83c61738aee12e803216a845a13a841a1bd44eb11680b60b783c61738aee12e8032171a31632f826e0b68d4a7b686b20b2844e2f48f820ae848a03386ce03ea05a375872e2e5811619488e62878f263038a5d116c2de0f185c60b68459128c26609a9c21116deda07f441b0f3884e35086520999c222c89c250f1c44210682dd0e8da020bf99b10e6c4b604592a90e5dd721969d790cec2fe0bc9b910b7c5ce02d904e0b7819e12c84b612284ba5e889ca27185c611088b61f38d4a063819a22f894a25189421ca803222a833a1b38c220e683a236c89220f1433b17380b641397a227289c617184420b788b61f3803206784b212e84b630e848a1288d4a063819a16a86f61f49d024b8965a54a84ea11642df17380b641385c611097a22728946250872a412803206b88de240a2e612c842e12e848a12d82de003810a08e8cd217386ce0f181ca0ce94ca50fa2220458c1a0e580de8ad8576261901d0f1c6ce15a940a50c93865148d560f1945515ad55630687ae2b6856a59693924e9935e2f2939915ac56a321936a210936d0b7c5ce02d904e5e88942240848a25284ba15e85aa00c84b61bd8c22171a2e61ca86ce22b88a641288aa352801a0e683a2555857e2eb80e60b78923072943d15fc9462508b1a2dda2b10e8c5ce02d8d4a00683a20338b7603e457b240803217380b641384b212e84b630e848a10b85c68b988de11097a227289c63528b1e00687d2740965a11692e213ac3a20338d462b680fa1cb89223a58ed22da83ce15f896e526445b740872a4138db213a857a1168be60f3849d15ed5624e6857a57249d70b89aa5128d7a225284a1253db9a0b89ba521ec87a2d0935121ede222cf9d7518edd7e78c8b3278f457f47882fe0b89d5d116d5667648c960bc9cf9106c5c65e8894607fa28a10ba0390cccb3a2d19d7d0b6c43602d843212c84b612e848a17385c68c5904e32f826e07d8dd222b88fe2408cd20b684161068332334840207d842a18e9226116857e54681ca15e920118ee24e595433333485ce8c5904e32f826e18ea466) (ReplayFast.packedGroup 6 0x4b5885e40240630008795016de2678c95fa1998992222827e72e40030199d7e038827a05d805a0199d7e0fba3a678f82362558062108800256e86a66b69e1a789865e6d78afe1be95920d182d274640671089ada0189e1a0009e26197805a009827a05d83ae06e9b5e0c294720328bb20df80650c2dada00d83ae7869e2619780262c79e321a98bae09aa3a64cd830e0e3837e3449e0674694ea34a80aa22f855e02f40cb00d8b1e2db947278f830e1be86964cd8d123488d1e34a8e4a36b80ca1d781ce0f641bb0eb800209e817606e8bae5518067693904d000c06278684226b681761e187820ed9e4678c8ba22dd86622639d7e78f826a536a39e3ac8d1e031905e000405b0189e1a1089ada09e805a6d780660ed9e4678c8ba22dd88de75f406709e805a10880fa1089ada0189e1a789865e09e805a6d7806605d83ae0fe83ee7918b9a2de9e321a99e3e3a986fa53495925ba82660d38309018c4226b681760d99e320189eca03880f270f9b5e7898022099899200d866617540630d99e321089ada09e817675f826a01888b62ee8bae031a3a69048cae0df846e781850e740949122dc06209e81ee1e082ba1804063108836609e806601888b61e086026c2904e25bc6062519a1e07f48b76b699ce1a39c3e22d904d1a3db0a6bd845a655436709e817667199ce7b9868e1a0896e0d9a40125bc3b67918b9a1088c3209e4697097904a70f442303a80ee108836e2eb442375f827a013817606ea3a69049b5e0e3837e781904e03b85b606fa4262ee8cea031938a10b9d0109ec1762c79cba09e9ada25b9e1a1a59e321089d7e03b8bae0379b5e35b9eca16d904e261cd7e78144231089cb925bdcba09e9ada25b80ea78c827a6b69d7e26180de6d74987095898e276827a6b68b1e3d08d8e39e8a26196897703b9e2525bdcba09e836e6b6442309e80ea6b6427b09e8252092825a75f9c3e0a59e3109ec42209e863e25b9e1a6c29c3e7b99e3219989927899e462dd9e3e039948a6d7496f2c786421979e320ed9e25108c026008801e7869c3e35c9bad09ec03a2c7807a3488e7a09e9e3231c888a70f898a1119e4109ede462db8b9a78f880e75f41770fd827a05d9e322958a461819e1a0ed9e261089ada1979c3e00b904e75f824203e88ba78f880e0a29cb9108c1760db9e3105dc3f609e8a0e10880ee0268bba2eb884e05d904d108ca0e1089b5e0fd827a4139c3e75f8d4a6b682b222d9f0e1e09e3e0879e1a181a2ba25182ba08682d1108c3f609e904e03780e612743b72e59e4509ec27a0a69ad909ec27a78c8b1e1089e1a19083b672e442309e83f63529af66c2878221587e60ae43b709e9e320fd9d7e0ed80e67919b5e2dd88dd0edc02609e9e3219883b60fd9d7e0908b1e2eb9f0e74688be6d784220558df522fc31622f43b709e83f675f8b1e0ed894a09c9cb9252de3209089da1908e827868d8e6c28e7a18f8446289898a790427b0fd9d7e0908a56909827a7b99ada72e9e1a00e80267918b6e2e59e3e7898af61979f79248c63e198860678648df0879e3d22fc3da36a933522dc0227898b1e78c8bae19989922229f0e72e48a73ba8d02221ca829154847130848e12f85f60e680ee079484307194111f5cb8a2d98b8203b87af7879d8a6d99e3a792821e6b7479b8c682e225d475b211955a56083b252f473f64099b263399d240a992d0badc7278b82ea75346d322e80f91b3c0de4a781ad1a4ccda340460b3a79599178c3f603a8296817436f03a8d4a03ba426192904e178a0068b4857e4098bb27cd83864d1a3160648db616d836e2908dde53c436f7cd819e0e1836e0788bc1064cc5606445e31788c4e06445e30318cda90980ea4138cc2221a11e0ab9ece05d45c790980ea03b80de17880c61828cf2171460b03780ea03ba42617885fb0319895178d04e36587aa4de9e461788e9e0e185d28c585b24f081be6e245e32818db5171c0c633780ea909904e03ba09a847928605d45bf0318cdd0d2cf164ec418b0ae812a06241df11381de1ac42c7319945506cc19e0b240431c6863601041930b181921a298fd064ca523168c620b1879228a834a6938c4a28f959a07885be160997e21381b20649f3516fd59a2b68bb20fb80ea03882ca52085be6c885c6125a46516fc302649819e38a434b6938b1e7919e2e5669c4667982fa76283ee2dc80ea03882d27929ade6d98a761be834a72fa4665ab95b90b1cc5a29382c62dc8b9e03a80e216f9e466b79b667929e2e1c4860a78745bf31682c62dc83ee2949a4e28a80e203a858216f8ca2125823217183023259c91171dc8a7b59b8a737802226745bf3168a5269382c62dc8a4e0fb8b9e03a83fa038a1225668582520872216f9b8a7aa86fa60e9732131873d16fc30269c9c726d087121829c61160dc8e0c09ed115fc7761f542c72949a4e15f844e0b1904e12e849611aa3ba8c542c72949a4e15f844e4138a2a28f8cbe09b8d4a3128c6231684fa8c58496)) (q (ReplayFast.packedGroup 6 0x26d85f61138416006417f0bd9c6269c9c7e723821e6d0416f6b28a8e07c816e02285922b485f6105817726d844d05bcf962b440c34879dbd02fc0aa1979aae0b89ac502addae0b89d3d01fddbe0b89d4d005df5212982ea2e18016199865a6bf40778c89d7a0919c39018c0c6335405b33c84cd000c0760189b5e00080ea03c9ada789803601f805a0a59e3202a824209683fe72e842e0d49f5a0da9d1a74082c278f40ab01d80ea6b6805a02a801e1109bad02ac07603c9e2603a9ada016829678c866601f80626d78036000807a3448eae02a9eca0ff86a60c394de3a095fa0da9cb902ac0760a4805b01d9c3e03c9e260189b5e01680c20c3816e05d9cba02a9d1a65f835678f9e061bea39206f8d8a34c800502ac07603a9ada016816e05d9cba0c380626d7803603c9e2602a80be781837239d9e3d02fc0aa008803617f81be24e80be0768d2d05dc0760189b5e03a9ada03c9e2600083527d6836a7469e0678f81be1be8dce74083aa7d087264c7416f01d805a01f80f278980ea6b680626d7800267199ce092826672e9e320d49f5a0da89f67469e3e37384da74083aa12080ae528906a13540c370f805a01f807600083fd01fc0761739e45016c07603a9ada00880626d7803603c9e2609083e20aa805a09f8e9e78c9cba74689da1999f7a6a540770009d7e01f9e3e01d8176090817e72e80c270f904e05b9ada0ac8022203863e7918c5a4a182d105bc17601f9e3e75f818205b417f05d827206e9ada05d824201d80626d79d7e01f9e3e70f904e008817e78c821e2649e1a0ef863e884860505fc1d605f8175075c17601f828a18e41bb05d807e0a3863a05b41832cd897505dc07675f800279180c61d6407701f9e3e75f80626d780c270f904e01d8b367899e4603b80c66b6825e05d818272e837678185b606f9311060c1760309c3e01f9e3e75f80762cd9e2603b9ada008825e791863a000880e18f8c5a29b41770309c3e01f807618e9e3e75f8b36789868a78689a203b9ada008825e0189b5e0a2948a72e4077030807605d817f70f816e6b680220909d7e01f9e3e000828a72e8da606e81d21324177030807605b904e75f80626d780020ac837678184b2093416f01f9e3e0189b5e000809a03b84ce7899e461be80c625e911e210972901dc0c270f807e78f9d7e0189b5e000817678c826201d9e261be950a32c87261c894de1fd88ae53d874a24a87a901ddc3e2649d7e098807e78f80626d7800267099ca671872e03b9ada00d80220879e1a53d86e238783be18f866a1958922180a0d22509e4205f807605c816e6eb8e661ef87ba3028c2a54f8f9e2fd9cba03188121478cdd05fc2622788d1505dc0c270f80626d7807e000817e0609ada00d8022075868a78689a205d8a6e18f85d5075de3e0189b5e0009e261be950a32c847e53741830009e4603194be01985c505fc0c24139c3e75f80626d780020919cba0dd9e0679180c609340c375f80c272e817e09082566939e3105fc07e05f904a18e417f05f829a4129ada0189b5e75f807e78f832e0c2417f75f80626d780027b29a4e3b09e3226089c63e79e423098621030c07e78f9d7e0189b5e000a1ea78c863a030824209a9ada03b9e2679186fa031817e5238cb20f2972905fc04e0189b5e00099c667387a2060817e06f867a11c9e05030c07e87a863a78c80626d79d7e78f80c20759ada0879b0a78641d700080ee09d9e265379eca1969e19030c07e87a863a78c9e3e75f80626d7800232c82727b2950a78686fa0879e2603b9ad901fc1d672e807e87a9e3201f81d672e8a0275f80626d7800203080ee35d9e26791838e2d180c6781824f16d824d030c07e0759cba0189b5e75f9ada09a80c20e39e0616d81be79180c609c9311030dd7e01f80020759cba7c39d1a6b6806203e8b1209a80626d7803602a83161bc876a0309b0a34b9e1a3468026230407f0759cba000807e41341d70759d7e09e82520919ada9099c3d09ec1d675f80626d7800209e9ada909904e3a780ee0e19e267919e0603185b606f93c64c480a24ec8756171427b07589ea000806e412904e2138e9e2c28f7e17e9e45075de32075904e09e80ee6b69d7e78c8256370853a786430b78c8642786894a7b2427b75f80626d7800209e41d70759e3109ede2679183222d1806613241d775f81d616d8985075c0626d78f423618d660008e9e79183860319e0606f81d62478cdd018c0e601841bb094803a0c98ca5032cbe623c8bbd018c062032a11e3ad40cb79180c60008ce20389e460319e2600080ca06e83323169e3106ec7aa01996f61d29711032c0e279180c67899d7e000817678c8b461ea806603241773169e45018c17678980e2018833278c9e4600085f905dde2603880620cc9e3275f8b3678f8002847a09a59188ba41340637919e26000806284780c61ea80663bd80cb25f87e225e406707381d21e884cd018de1a0389e460319e26352800201887aa25e87a20739712) (ReplayFast.packedGroup 6 0x52d462300c94c517fc03249745fb00c9275179c03249a45db00c9209175c03249e45d300c91d5173c03259e45c700c9665170c03248c45b700c967116ac03233845a300c90cd167c0325dc459b00c859d164c03221f458f00c9589160c03255c456b00c9579157c03255f454b00c91f5151c032561453f00c93c914dc0324f0452b00c93c5147c0324ef44d700c9389132c0324d044bb00c93cd12dc0324f444b300c91a5129c032135448b00c85a1120c032166447f00c976d11bc03257c445f00c975d108c0325d443fb00c958d0fcc0325d643e700c967d0f6c03257a43bf00c876e0ed83ee0ef88ca245819e39c43c700c81ea390811223483d90efc8ce323871e18c89250edc3b61db8bea2de89310edc2a20ea876e2eb8b0684482ca00c891e14f859e1ca42a30ed99fa26c876e8448afe29a83f60a843b71db8c3e1db80d224a87f61c688d207a825d0eacade1db8d962d88b8e0ea9faa1dba1ca0ed82c29158a8a29e43b72f79f510eac76e0ea8b62037911d0eac76e037893631d89310e3c0322a183c50dfccce2fe86662ea41e300c83f613081e23368bb9078ca3207880323368ee908ac03208a437302781350d2c532000433b1588e4e2c890dd0b0c2c20ccc6a604d431b00ca3ba16687290afe19604d426b3e68b8a11e413700c82be09a833204d8cf24a581c60c6433309a81ce0c643232b385320c8431b4fc82bf00c826a0c6837e0cc891e23f8a920af886681c84ca0bacab214c82ea00042bf00c831a0cc837e335833a09a81c64fa83328c182bd0cec03233c826a4a385f20ce42bf0af819e0cc88fe06b810e0c6826a17c964e4f7433309a83720ed83a90c6c26a0c681360dc97ce13183bd0c6c0320e342bf0c6834a24782be5f393ee00297890afc0320d2891e33c831a0af837e335a30609a83e64fa938e4f585da4f7431b00c837e0d288fe2a483f2219831a09a89620cc431b00c8cf209a805a48d927e14a912e1dc83190ccc1c60cc43f300c834a0e3ccf209a929207193ed0d2c1360e3826a0fc852a0d2826a0dc83f2131826a5f3852a5a343f30df826a0dc81360fc84c65f197ce5a385461f797850fcc26a04d837e07492920d284ce15187de49f438f0fc93ed0dfc37e131838d0dfc26a05781360dc837d0e3c26a057838d0fcc1ce09a405b00c815e01643e7071826b00c826a5be80924ec426b0f984c609a43e700c88fe4ec96e60f9831a1ae83f25c0a09a7c496fe1cb96f632e88f686a43f300c8cf249696e64ec82d65be43e700c93b21dca09a02496f90f7c52e00043db8ac84090dcc13607383724fb438f0e381350efc1d24a443b704d84c60e3c1ce0e343ab04d837f07393e9047c7763a9872218d88ae04781ad04dc0325bc93e204d84c634197b90ccc3324fa831a0df93e252193f24f593e614c912d0dfc3324fa84c60e343330cc93e223a837e4f78be60ea93663048f2627993d50eac3324f881d212491a90dfc3324f8837e0e3c1d246a437f3ed885d0dccfb620093de074885e46a436700c8ce600a434b5a281d248d43330cc831a4f793f205788922b893e50cec03233c91a90ccc03221488fa309a08e05793f10c8cabe000431b00c831a5e48cf24a096ea07193d90c6d3da00c81ce5ba43172df8b8209e431375d9ab21979d710c3c07672782626f4430b314844d0bacb8a2b342c3349a332199831a11e42930678c7d0a3d32e26d8312117427f07f904d09ede1e6b7865e78b4277063891109ac0320d296f1099c0ee826425f17d81ad096c96e180424f30d8bfa1be8a71062c856062416f25483dd031c03268340b722c88d606b403300c83fa00c84ba096403300c816e02d80c6030824e3ba858e12c90a5096c03205b85c212283e60fc80c602d819e12d85aa03a80f2885802a10b959a1828b0e1f486f691982d2160930a7aa8d422cb425712980c1093c0c6174424700b80c1087c94653840c336d80c20879c45030c0c21bb421f0be800105bc0b605b85ce087829612c84ba12d9eca0fe80ea03c87d21a986fe7af421f087816e1739599087c16e0f982c905fc17e0009b960b99b9d076c52e47f41bb06e89d66b041bb0bc82fe6a3417f0ce894d05bc0c612c817e05ba4423ba417f0318eea03184b612e84b216aa44205f86f505bc4ba12c80c605b904d05fc1fe12c884e350856905bc1f20b283ee07f89462558966213883a33e8a69030c2fe410403f14d850e152402f0fa802e05b84a60c38d026b28a8e07c80b62c7a00605f8bb603088ba0e18b062b480fa075803e06e8d5e3bc870a13541bb0f281b900fc03e8de41d704885e500fd1f23668532309803d05fc3ea00b8b6603b818203991b61f5817e76b9c2a6d69cb240a9ddd06edd8a16c9d9d030c0c278b402f3408a8e7dc8d025bb9f0e2ed80ee060802e1eb41831e0a1c900bcd027c38bb603b96ee05f8d027c38b1e2a89dae7d89c2a77789a200b80ee2749ac6099866235e416f3409aca2a381f2129816e0868ad2)))) (q (q (q (ReplayFast.packedGroup 6 0xca42632bb86521989c31046c23a00180020468262245a0be84888fe049a08a2b5813618087ee1fe832e11e80ea37c8d4a2eb83160b983aa3a79f360e1819e146850a12184a50cbc23a00180022e6836e69383122bb830f19282fa1979c31098c0060408001046c23a00180021e18103046810108ec006000805226784c616a41ef5838839068c91e074898d047cab617f40534ca854207188f9001c0062b340131989d71001cb7e2e28b8e00180de004a1ca051835d004c26a0cc40072d88b7e2e28b8e004800603e8052267809e04da1ca83584c626185a6073931a4c8874a87540530818052174863626181ca82688c1004c11e03e9d7a081830e01381ee0ae801a36e831617d81360048239047dd766d480fa76086fa047889226187ae8268cb2230874a04d411f2c78206014837e581831604d4077261a09a24c40072df8b6208183ae1a68076001826272d81ee01380de006a3326b281d60e740070eb8b7e081869a01d8b627109bd201380de6cc832e0f28b620819c422e29c366cc86fa2df9c3a001811e6fb40076cc8b1e7ba8ebe3b18d9234c81a200184da06f9c2e11c8481047c2066cc81ee7d49aca0dd840a70b81be1d7811e191437f847809e08189d225e8a4e01443170e59d75014c16e014a1ca36e808e0ae405303a802e014a0be1448105014cdf205b8ace03a80de03b8b620c58a8e7d49aca2b483a626d84fa165844e0e6837e317822a014873e3d99981144c16e2b380ea037853202382460068b620e7c5f608ec2060d6815608e83162a39f526b28ad20e984fa05d43170e783368cc830e262426b0c582690e0c08206b88fe0468002097c532041cdca0718105076c08235280da53e411b04681c60748d9e372411b0418abe1c692a1041c76e4b941032638abe03140db111800216e81ae23f8902036a44212f84c2031857a164852e3e28be61bf40db06b890223f800216e842e6bd88b2136851604080da12684be061827642983760e08069036daf626380da00c41036be9e8a77d8172007965234d8119036d04a8ad86a609d80e61e098aa25e837609c89e5020c19e07f89463b081b2352818e086819a7cd848e44f89260e9405f75c861a76a405707a805644f80ce066825e015805e07a80ce06a80da0e081ea44f84120418cfe120405f07a805603382ba6bd913e06680de039805e1ff881a1048102041a08a1a881ae80e831a020a44225b887611885be799405f07a8056033805e036c42e09d405f07a8512015c0de03980da0178056218844202d81da10b9ed9076c22a0b2817e1ca8d0e124904a076868e11ec6a611e8135076c1ba16c817207685c1218c59a067844206b88b2122859a044848e429477b22689791dbc1ce372471b46b81ce17f46271e08135050cec228c81410b0d04e2b38b7e36e82c115ec5fa14b85c110ac1ea07c816e56643577b280f203a820603886a604d847a10a86261979e7a6db82f274d90a665f83560fb9e7e7958b2615e46277b280ea03c86a604d847a03882067a59b760bc9d4242983560fb828606f85b225c442b7b280ea03c86a604d847a03882063429a46429997e0d583ee10a9aea15ec1be16c85290a4c29211340970258135156c62604d447725b84828c543c72ac83490efc06287043b721881350eadd0e744865e1969a92745a4262df83b50dfc47631184a5049c76e0ea81260df83b62f7a08a3a787f652087190edc0ea413437f30b876e2b5876e0df8602189893d0dfc1260ea904e1db8d3a04d95262e6837d049c8fe04942a30fb8779049c2a207a80d2156818e04981ad0a8c2a20ea876e0ef8bae2c183b62458e9e22a83c623399ea1c7403300c8579279c03255649e300c8dc5211c032211469300c869100fc03200f446b00c8469276c03233149d700c8c81089c032089495f00c895d274c03236649cf00c99110e6c0320e6496b00c8969271c032357497b00c8979268c0322c5499f00c8cf1263c0322f8498b00c8a65103c03210340b300c80b125cc03225c487700c887525fc03225f420b00c8209155c032155498700c94c1260c032554497700c95c525bc0328ee496300c946d255c032533490700c8905253c032418494b00c90bd24ec032461493700c916124cc0328de492700c97b1248c0324fd491300c94590f0c0320f048fb00c92dd223c03222348f300c8a91237c032391421700c8215235c032492409300c8091044c03204442d700c82d5234c0325f848cb00c90c1230c03252e43ff00c83fd22fc03257d48b700c971d224c03252b487f00c9705214c0324ed484f00c9715210c032577483b00c970d204c032423480f00c972d1f8c0325c847d700c97351efc03255d47bb00c92611ebc03252c47a300c96691d7c0324ee475b00c95e11d5c0325c9470b00c97491bfc03259b46f700c92651bcc03257946ef00c97391a5c0325d0468b00c973119ec0325d8466b00c9755195c0325d1464300c976918ec0325c6463700c931118cc032) (ReplayFast.packedGroup 6 0xfde8290982a100ac01600f802a7d481f24298e9e21d41f300a803e520801609b8cbe3a781ee06c82d22f38e422eb8102041894638a839214c816e00c8a4e0ca416f07c9c1500ac03e00587822e28b9604d816e19480ee2bb825a040866200a81f30bd9c5d05bcb962e2878200f80166c2813652080ee0b280822f39a1e05b810200a416f6c281360bf81f205b81ee16e803279e41f36be81ee16e803105bc22a07c86620e886b2017c0da6ee403f005803e1e08b8a2e5813641386be03b9b0a06e866201782e20bf9d3900fc01600f904e34981ee2d8810614c816e16487ca0b080de08282020fc855e161879a1258489080c1ca1cd874a08087b9082c5361cd874a1d78203811813505bc016309869100fc01600f9eca0819a4e1af816e1a981ba04d8666077c10264c416f005803e08188aa3b0886a25189427b2822a0ca8b1a3178c4632a899900fc2020b6829e123842e14e803e122816d062c1ca1ee4077041853227140170058ba22e68b7a2e383ee0fd80e20c581de0829eca06280762fe418b07c818a2fb407703880162de83ee2e38b9a2e883f603a83160829eca08e813632c845a09387f201d860e21586ae206880a18b8a0a2698ff60ae40770058b8e0fd83ee2de8b9a2e880e20c5820a7b2824e03a823a04d8cb20778942254823226980764c7a11e1b0837508cc47208c423b18f860625182d23338bfa1998705082c0ea1a9813608f823a429820a0d5423f03a86a604d826a429835658b82f208f426b1a9813633d823e0c083d508fce0e79d423b08e86661969a620c09af908ec23a0c09c5a71e9a6a1c49b3908edb121979e79082c6661969afa0bc9a99077c0160fd831603880ea2e88b9a2de8b8e0fb820a07786a604d826a08e835609c823e0d383420cf866675242731a9813658d86661969a3d09ac20a00583f60c58b8e2de8b9a2e880ea03881de0fb90a616c94821c886a604d826a09c81be0d388521d787321159ea109cc3ee0058b9a2e883f603a80e20c581de2de94821c8826a16c86a604d963659082721d785861f542732bc873222d426b16c86a604d823e16087be1cc963508fc5b206f84c9077c0160fd83160388ba22e68b7a2e383ee7b281de08ecc3629c81be0d385b2132420b0fd80ea0058ba22e68b8e0fb816e7b28c6a077c1f20b2818b0b489460678606183839206281ad05bc2860cc40170fb83f6005859a0609e0e03a80f20b2816e2389eca693820905bc0160fb859a06080f203a9e0e0e38b860d781368728285005c0160fb816e067811222c8aa603c83f603aa006566a10e6938dbe178835604181361998ca105bc0160fb83f607c948203c90a63a782d26878bce2e9894625981927b38c0630086c210381dd005cde60fd82060fb8b922e1819e08a811222c88c603a816e24b835e0058135082c2ce0cc41838e3820a155416720687fe7b2856501ec35a05b8ad22a38165019c95e5738a6100ac23e7704027768866276c40130048026019829609a40270198012060802609a836a2dc82820ff4027004818265f82722dc831e09e8012060997e09c8b720c78cce019800208e80262f5803a19789963808d2201e824200a423b70c82ee743418309c806600480f2038823a0608b9a0009e1e6b79e2e6d98712792423b00482aa00ac23a00a427b03c8bf909cc066004826b03c8479060c0660048b922e18479019c06600481820fb83f67b280f20c599de679860a5668ba626b8392390418306086020198002847802a16a84c61f4418300480f22b5839e00a406700480662b38b922e18389019e1ca004862e18a868219f8ace0fb8b8e0e583f608d4013004806636e87928728ace051826a060838a2df8a566938245060c012060806509ac9ba0e4880a18b818e24b41e31aa8135019c0122b3801209a81361e08a2e48b827a8a0847a9038245004c0120be82726c2904a11e4013004802a0c5a11e019a10a16a40670be801200a81e284782621ea864a019897d078c2fa000802a0c5a11e2758879004c2fa00481e22ec8bae2958315078c1e241382fa1b441e300482fa35285ae09e9af67b289ca1b28856295822a2eb87e6847839206386c607888d909ec47a8a09a4d004c2fa04d82726c2801209e427304d8aee19282721999ee619442fb0be87820c3904e091825a004430f0be87861e080026c2830e0e69a4d0c3c2fa1e081360048f9907bc1ee068c1a21c642fb0be805200042fb00a84be0c542732bb80020c38311098c05603e401304d80020048b960c482fa09882724129c3109cc65e4128649098c2fa4129a5d004c1360c58002004837e0be8272098439f1f285a90dfc37e0c587862e280020e6c4be04040136ac801275e437f0df83160ac847a6c29af621587e68bd82b90e5c39604d9e3a6b7866678b439718f847a2c783f67b29e3a7119ade72f899200888890dfc3f60c541ef07b92a10cbc32e1574377073a45d041c106031432f15281ca132431704682e726784c6)) (q (ReplayFast.packedGroup 6 0x8cc41a167419715b819508bc63e180422718f8a6d04dc6ae04d421f1a78135080c6a204d41ff1d9813507ec76a04d41f71a1813507cca5604d41e72938135028c0a204d41df28d8135023c08e04d41db2158135075c62e04d41bf21b8135024c79602441bb14c8011024c0920588979024c1be06e87aa133809207381d6076409314a809211741db0738fd22179425075d44a200944106fc7aa55a867906ec4c625e41b37c68135064ca5a04d41831df813505fc22e08d417324788de05293ae0b596dd05bc1821668729059d62e19686666a641437509d361979aa1009c6a604d814205980266ae416719686666ad41431a9814204d40ff1a98136004816603f816e1979abe0bd9a6905bcaca76941671a98136004816605b86662b0802505bcac6004416719686627d3414376c9abe1979da5045c9b205040ff71982f676c40e725a88d24b281c61bb40bf7af9b221989e8d02bc2962fe40a70298c5a71c40a70928c5a734409f1498011020c0be004407f01f9e2d01ac76204d405f2478936057814900dc1821668799008c036008405721c813500fc52e190403b0a684a500dc52614c96c900cc3f214c9881008c66a14b85b5007c9f227a8725003cd4a003818e17d9fce008904e352800e17d818e00780ee192803202984c6075827e7cd9ece1b38bae11840330038d4a0ae809e0158102041834a00c4023352800e006815611d8d4a003801a0488021003c03600380220408106023800214c8076687803d00dc00e131805d003cd4a003822a4138cbe23f8e4244fa11e220860204d899e007803a0048aee03e80361e1816e198865229b8c5a7eb403b00e899e007904e08a80ee0138d9601a82de09f406b03ba09a23f892a4138cbe390899e23c864613f8a16129403b352800e08a904e32f88fe390913e8478882180899e007803a03b806a1418eaa04988f101ad04e11a8d4500ec13632f904e0048aee3df80fa3aa80361e1850605b827e198821e194401f32f904e352822a12f801e003808a00888fe390913e19b821a01a84c200e40230048102041853200c8021007c4be352801a06385f606b801e23f84160408076000405f0ca80c100ec7860ef40370408786014401f12f8242352848e017801e13b81ae23f8101007d04e0048aee0bf8302702842600780e600e80366f38ea26cb405f12384be01780823fb8475020c0020978021017c00235280ee02280a20ab864a0ae81361808652196816d008c02a4138cbe3528aee017802213080ae07988460ae82761138a7e00f402300a8aee01782424138cbe352822a0a2808272b9d6a708803a00880e66e9813a06a81a617d803e0458cb62928a3a13f8cca14884f1039c17203fa42102bc22a52081b22f382d253586b23e0844d020c0020bd805e413828a6f880820cb8e9e0c98d61020c0020bd805e0a29be2130808216a80c1020c05e090904e2c78a56369803e3589a1e2be81fd017c00227384a2194805e0bd83ce0ec825225e832e6f8819208484a5017c4a2194904e32f822a708824a72b858a7c3837a8c59dd26d581be0d384ca08480ae129405703b808e028801a17d8276055844e1ff881a12989c2315869d00fc00205f81ed00ac102000807600f84428a2a03a4128082015849e0178029020d04a03b829a0b690a60e1886a1de403f0208ee900cc03210b904d00ccd4a00f948206c94d6040800201d84fa105801a00c843a059805600ac02a039a2d100fcd4a06e81020008076105803e00641bb041897a2ac800201d84fa16f80c210e8166015403f07d800e44f8102000807606794d613e8b1e077803e07681ba22b836e03b808e01386023d381f1077c102000807615f8246059805e0984033040800207b8e9e0b4894618381de05b803207e802a33e41fb16f80c1077c01603c897a8ac85be2419ed1076c102000807610ca28906ec1ee004a05a05fc60200c816d059c19e5359af607b81ea11081ae03b88ae22c8d4e006808e8ac80322719e7501dc10614b853201d80db13581ca16d408316f803f00a805e00f40571f480825359af60ad81ee07e8382015810600c80da7769ba60c19ac216a8172368889e26885e61bd8e9a20aa33d036c0821f481ea03685be6f1410b13089cd015c0820159da9039c0825359af607b878200a8102041853200c9e8d017c0161e080ee03987761cb805e11081ba07b9b0a04d817e05c8102041807614c9a1e33a803217984b21ee85d617699fe260927101dc10614c8579017c1ee6c281ea3aa8082017a44252994d601d8382040857a00c81da6ee407708a86b217d821a201405f02081ee6c28136040810614c88f668780320899daa3898e56015810e4c589e1015c1ea017403f00a801600f8262015810a01d81dd042c1ea028808e059801a06385f604281561058319015c02a005803e098a4262eb805607a8b1e0e19f3606782022f6808e059801a17d98bd080e4266c2948e07cc1ee01d9d8e0409cce76d9e9635b9b79) (ReplayFast.packedGroup 6 0x40848e0059eca6938206084857603b81f1011c0360058146247820a05588fe365892a1fd805e01381ae067818e0118049013c20a247815624e81c22b58126043807e214804e14f407f243813e01f884e18e80f630387b501fc2d6190880e1a58abe158404b046803f14b827200f4047033808a056403700d858200581461638046217899e12b856a15785462f9832a1018179011c036152832e00d858208281560498ad6070854605a83f900dc03618e8852005814606588b620e858631b88ea011884e0ca8c0e20f81ca05e82563c885fe1cb885e02482ae08b8081011c036065885212b80b1010c146088801a022802500dc016065804a00d834a034832a083874a3a28e327f18042060834e1a2875e47987d5010c2ae01f40370128046309835602e84aa02d80160108036091404308190a605b811100dc4ae02d830a00d82ca5208e9e0a2804100dc0160468036044c19e044404b0658016051825a104817a0ca81d630984ae05c81be02e823a050825224681e6156804a21681f505ec01609682560ab8eea22982060748219013c4b612e8abe31b8fa214740470658016051804e01140d30c78535013c10e06981aa7ef81025358c2624480e62f9804d011c01602e835601180fa03485f5011c0160d284ae02e835606584ea011404f04180e620ba0fa35a8c6e0fc404705e8046013a2b206988ce520833601d811102ec34a06580ba062875502ec356065834a0d7817206f80ba0d9897612b85d50d9c73623986ba2bc86761f6a14a277858612e40bb1ae85360fc866a16180ba2bc88f64908f2a3cc8e2238f8716184821e17a86e90d7c732185834e38c8e8a08385360fc866a31b90750d5c196060825a0d585360fc866a44a87550d5c25a060834a0838e8a38c834e062c75e12b81890d3d15a3f980ba253434b065833f1248591065c91e082815604988fe2678ad6070805e24e819606781ae043833e05a8642252880e1a583432af881d05ac2d6303875e05a851d0cfc852213863a13d80f5065c33e214884e21f813e30381950cfd1461d7800a203424b1cd874a247807a09281890c9c29a0a38025079c0a2079432308d800d0c7c83a00284210c6c52e24440db22e80d90c4dde27628c9677642332c79095024c232024430f2c785dd0c1cb1e8f441e7079809105bc4da05b42272c78225045c11602442530948091097c25e024420b1e18091014cb1e014405f017809100bc02e024407b082809100dc4da00d402301e802101dc4da01d424709180910c0cb1e0d9423708d8091057c15e02442cb13682c90becb1e15042f713689610bcc4da25542ef2c783fd0bacb1e0f042e32c788f90b7cb1e23c42db23580210b4e28a008411304480210b3cb1e17242c32c788a10aecaa6008412304880210adcb1e25642b368780210abe2d202442a332380210a7cc8a008429b2e280910a5cb62024428f2df8091067c19e008428b1078021018cb1e01842872c785bd0a0c416008427f2ac83dd08cc09a9098231090ce9e7db80ad050df523a780d9009c01200982e205042332ee8206091421b2ed809107fc9da154823107dcdba41341d73078329025c1d6025821a090416733f8021005c016024404b187882201281f5011c04605e41430cc8166050406709f8065079c1e607f823909fc4e613884de741427b6df9b762c89b79049c126024427312e800a18e426f08a828d090c1360cc82b20769af5080c0162b341f32ee8091074c1f202441c323f83b624a404b0128179060c77602440db2268bae02440671438021016c55a07e8201008c0660168021019c0da019413323f81b1016c05a074813105cc1e602441330608059019c0660f9806601681c64ea40670168066070806604c80920168162057817104ccb1e016806652585f2090406717384d601685c60728009016c132170806609b85c2016925509bd252170923a2c78321098c55a07e8725036c0da23f8866521892a7eb809204c82420ba81c6494418307284d5036c13217084d6036948609840db13587ca1bf813217080da09887a202488fe219892a22383e60608ee217140db036826b23f88661dc8929036c13203685c1098c1ca008425f1898331096c6260244157521809104cc99e008813213180860dc80ea051885e006815609681ce097413304b899e008849213180120e3885e126818604c825f1bf85c6248840504cc13206e95d5096c4d64d7813300895aa14c8131061c0560dc8185070c1d20084133008813256b81ce0084133096813221781c241f425b1f2813300895aa019825a00881ce13180224e98c122f9878a04c8f921b59391096c0220739399094c1fe093c55a087402309485b601992e256c85b64e7854e114949e093801612080220f29d6d093c5b60939699094c5b600880120268065093c3225b2424b1568725090d3aa0c8939108fc19208ec1be156813507ac55a1c740a70298a21045c1ea04540ab02a9e1d032c83203242372df83e9))) (q (q (ReplayFast.packedGroup 6 0x18801a03387ca00f80a2273808e356403f07e81be016a17608e40370058162013803600a80ee164810601880ce6c88072042403723f877204a401b01a81c1005c01a0058639006c01a0059405006c01a0718016603899e00592ad006c0160739405005c022204803e21080ce074801617f899e217812e048883a03d919600684c6053884e0618c122f98101005c0ce074803e21082b203d9196019883a23f81b20108052043884e304803600587b1019c162068405300f884223f81b209a88b621f8c6e055403f00f849217f403f00f88fe01080ce04a80f2110800d010c8fe06b80ce074819d00fc16207b40172f48be666f80f5004c02200480d201282b2005853e1a58f023a29fc60cf846e808847d005c04a23d90120058e961478ed200f86f2123811a18c403f4048e8a7f1a0221c2401723d804a4048e8e0189a29004c022004801600f8be6108804a3c08e8a7f18592124846e81e847d00fc012008801623d803e01086ee012901220f8e9239f805212f849208580fa1bc4053004802200f89e2010c8f637f890204e81da01380d2404809a3a4403f108869637f95b6076401731e88f60188c9a3c28f1a7f18e9a005804a0448f02404882637f8695005c03e00583d900fc496034402705086f5004c01226a80be00982aa06980ca0398042076879227b89f208a8822217841212940271118025004c4460048027033800d004c05212f844611280be0a9801224788fe00f82d1004c0120ca8025014c0be00b805100fc012149803d014c05211180be365a30603c89be003405302f806607581960ca8446009c0c20338026014406702f81d6065832a10d844611280c205a80e264680667a6842a1268275075c0be00b844607540bf2ff84463148c5613181e603080ce014c9c203c805202f8331019c3520d88065079c44631481d703a80c303380c103bc0ee033815a7aa40db26e80da84682bd001c23200141d309f800506ec30e00141b70c1800506ac27a00141a70898005014c052001411f0478005066c33a00141970c08005063cb4a001418b15c8005060c7ea001417b0be800505dc7de0014173119800505bcaea001416b0bb8005059c2ea001415f2428005056c2e200141571d08005052cb4e001414719c8005050cd52001413f401800504ac2de00141271c08005046cb5a00141174268005044e2fe0014103539800503fccba00140fb3f18005039c2ce00140db0b08005033caaa00140cb0ad800502ee0ba00140b73c4800502ccf0600140ab7e08005026cb5e00140977f48005024da36001408f0f38005022c3ba00140870f48005020cae6001407f2b8800501ecab600140632ab8005017c73a001404f1d38005012c75200140472d48005010df4a001403b286800500dca1200140332d5800500bc062001402b0a18005008c0062aa83c5005e07a0fc40070088006247820a05581262678ad6070815e05288de0b1853208b81c650795da50c4007008801600a81ba14c80320408002130800500ac0161318105005c01600a802214c81ba00c859100ac016008944e0739879005c016051802200a801206e85ba041964a217804e07384be04b942e00393327b29a4e36f825e28787a500ac016051802200a810602180320068526048402b0058146008853200c81ee040800200180a2140808a00a818e00680e61e7890204a826e1f340070058206001802d00cc09a0c5804500acabe17b80c9009c0760ac4023008802600c801201280c614b82b1008c03600980320128016008842e00a40236bd801200581460818e0a0c980aa07b80e601d85ee008825a05e81d202540370098032004804a0058246031852e0ac800e0c8829a36e80fd009c0320048036005891e082815623f8d962b581c203e803e08b819e06b8026003828e03f402710e82da0a8829e9158116036802500cc04a005803600c8156010803a003404308288fe0058d962b58156051932e0a389be010805e06b84ea129405f0698291010c8fe24a87ee2458e0a081a456010819a7ca40330058032091a42603b81f2221821900cc0ee01280c6017852e01280160518032022807a008c19e00685f60a081ae0598022382817501ec146003802a0a0801900cc05e14b82b201280e607b8102067806e005814600c800e6bd802a10e843e0a081ae6ef801a22b808e8ac92ce1d2875500cc016037804a273805e14b82b2039878e07b80360d6828e0a58dba081a3ee06d84a6092807a31785e60f6803220d951a8088f1e1008f2a184830a7bf8d82087405f012810604080020a38316000804a07b8016051803602280a2063850253580e61e385ee20b9e12785874a19385360f68f1e0fc404b0058146012804e0268086011801a0c584c60c68121013c016051885e36e804e09182360a680fd013c4be081404b005814621782e60919af6011801212684c604b84be2448dbe69383120bf80be0614047005824603b809100dc492125803601180160ca8246) (ReplayFast.packedGroup 5 0x480160018022028823e009964a012808676f4027028823e0ca4023001801601380ce0218021007c01e06e402301e9db5006c1c60014013008800700487ca00980060fc859e1c28012001826a00687d5009c016004802606f804a239800600b8f023a38e2205686e21b985ea1ad86ba1f581fa01680de07a402f00480061f28709009c01623980aa3a38006168859e01881721c2897621785d5006c01601081320438199004c02e247893a001c016006800600d801212c803e247893609a87ba057802500fc016004800600682f200d85e601d8175004c0162678036131801100dc0160068c8600185fa23282f6267885e19a8656239804a20a8f2234f8c1601484ae22f401b00d84ba00f803600684ae244401b005803600f899e19a804a0679fba1958f023a2801a22f8c1607f80fe1a280d6005804a3c08e8e20a88ee3c8a27a2258ada1b7826100dc00600d84c600fc01600185fa0478c6e00d84b212585da7ed8f2a3cd87ca3a686f605c8132179804a3c040370058012247899e24d401b006803600b84c6005800617e854a17984b20839fca02c4037005801a013800626785fa152811e12c808a020804681380b100bc066005401b006801604c8065006c01a04c84c6005800617e85e604987b9006c1fa005801a00a800600b823a03b804a0dc85e500bc01606481de283891a06f802a00b804a682817e03b805a6c3803e7b280a6188402f005855e19a81660208c6e0528ece7f1809614d40070058006309802e00d8067004891100dc01623f82d68c1a07212e851e04583b5001c06604c806600d8162014810600580061d7812614d4007005806200a80061cb806e03b806901bc1ca1d5406b0058c6e23d806206f86ba063816e2838e1e3c286da32685ea2f488160784007005802a0728756017807e7aa9eae0d68005019c01600d8162013806a01b802a01481b60319b0e01981ca01c84c2230406f005803601b808e12e868a04f80b622f8e3a385814612a8621023c01601888f6010810e023809a1f287e1026c0161858189023c016018818101bc016013864200b880e01880428c186ba04387461a5406b005804e00d806a00b80ed01ac16201a8266031406b01b806602387ca01a408f0058c6e018884a17b81723848f2a1f19fb6125875901ac0161f8812609986ed019c0161d7812601f85360d08142147403f00581be07e805a03680b900dc03600f40530058012190403f006802a05885920418016)) (q (ReplayFast.packedGroup 4 0x491c100ec0124be4037004922900cc0124b940270738005008c01250b401f0049439003c1fa0018012007813200380e203a81ea02788ae0ae8105003c016004801e003813250e804a008401f005800e013801e008c006033808605e9db5007c016004804e00383ae0078ada0088a0e00981a609a80323b68e9a0839439009c3e2090402300480160038022033817a02484c2513402308080160138022004800e4cc402300e807a7a5401f080801600480e21c8804e003801e06a802205e933200e9e95008c0120f8817a520935675183467a8401f00580e21c888ae1c986121fd804e00783e252080ad007c0120058a0e003801e06987c209a943a50b820e054870d003c0160088a0e00383ae010804e00d8ada00c8eda3a6820e002803e0048006267826a009403700d800e038911e00a404304c803f00a8037005801236580360128106131964900dc00e00bc016080807a7aa4023005800600b804e0088d960739e9e00e801259284d2041402f0048132156802e04d8056041402f03a800d008c02a23f8129003c006005801200880ce021807a76d804e0128132002987a00381be7b29a4e093402300580120018022247899e09a800a009c1c64be4023) (ReplayFast.packedGroup 3 0x247899e000803e002803a125804600d806a09a8041000c01a0338056000800600488fe003812a0ac80220198025004c0160588011005c0160078031009c00e03c805601680ce08b9da9005c026005401f131806d005c01e018800e02a8e8e017801221780220158015003c1320168056033800e00a9dd9003c00e04c804a03c802a00b404b012805201340130048105005c172005406f004964901ac13e005400b0028015019c5ee00540632398015017c0123f840071498005016c086001405701e8015014c05e005404b0128015013c01260e40470049301010c0124b0403f))))) (ReplayFast.packedGroup 0 0x38012))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3366:=zb 4 3 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3644:=zb 34 1 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3771:=zb 48 3 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3803:=zb 52 1 (by decide)
  have Z3820:=zb 54 1 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3824:=zb 54 4 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  intro h8 h16 h22 h64 h70 h72 h78 h79 h90 h92 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27896 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [19,59] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1254,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u79 79) u102 102),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u90 Z2992 90),(zp false [17,20,54] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1507,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3328,(zp false [20,24,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z924 90),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1779 u66 66) u102 102),(zp true [26,35,59] [] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk113.2.1.1.1.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3641,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2015,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z2015,Z2015⟩,⟨Z2820,(zp false [3,39,51] [] 0 0 (by decide)),Z2820,Z2820⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R Z3078 u28 28) u64 64),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1575,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨bk113.1.1.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3433,(zp false [20,39,51] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z989,(zp true [11,28,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1838,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1838,Z1838⟩,⟨Z2666,(zp false [3,6,39] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3690,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3690,Z3690⟩⟩,⟨⟨Z1163,(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),Z1163,Z1163⟩,⟨Z2055,(zp true [31,41,59] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2856,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2856,Z2856⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1401,(zp true [19,26,41] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1591,(zp true [22,31,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2522,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3500,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1022,(zp true [11,35,38] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1866,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1866,Z1866⟩,⟨bk113.2.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3739,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3739,Z3739⟩⟩,⟨⟨Z1188,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u79 79) u126 126),Z1188,Z1188⟩,⟨(R u72 Z2094 72),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2878,(zp false [6,51,54] [] 0 0 (by decide)),Z2878,Z2878⟩,(R (zp true [11,61] [16] 0 0 (by decide)) u126 126)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u92 (R u90 Z1454 90) 92),(zp true [19,31,59] [] 0 0 (by decide)),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3307,(zp false [18,30,33] [] 0 0 (by decide)),Z3307,Z3307⟩⟩,⟨⟨Z750,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u79 79) u126 126),Z750,Z750⟩,⟨(R u92 Z1656 92),(zp true [26,28,31] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3572,(zp false [23,51,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1068,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1068,Z1068⟩,⟨bk45.1.1.2.2.2.1,(zp true [28,47,55] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [3,23,53] [] 0 0 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3823,(zp false [51,54,57] [] 0 0 (by decide)),Z3823,Z3823⟩⟩,⟨⟨Z1208,(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),Z1208,Z1208⟩,⟨Z2202,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z2202,Z2202⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [22,35] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u90 Z1283 90),(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z463,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z463,Z463⟩,⟨(R Z1514 u94 94),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3351,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z959,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z959,Z959⟩,⟨Z1784,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨Z2645,(zp false [51,53] [46] 0 1 (by decide)),Z2645,Z2645⟩,⟨Z3653,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1149,(R (zp true [14,19,31] [] 0 0 (by decide)) u79 79),Z1149,Z1149⟩,⟨Z2021,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z2021,Z2021⟩,⟨(R Z2837 u127 127),(zp false [3,51,53] [] 0 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1360,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u79 79) u127 127),Z1360,Z1360⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u92 Z3091 92),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1579,(zp true [22,26,31] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3460,(zp false [20,51,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z995,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z995,Z995⟩,⟨Z1844,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),Z1844,Z1844⟩,⟨Z2672,(zp false [3,17,18] [] 0 0 (by decide)),Z2672,Z2672⟩,⟨Z3708,(zp false [30,33,39] [] 0 0 (by decide)),Z3708,Z3708⟩⟩,⟨⟨Z1175,(R (zp true [14,22,59] [] 0 0 (by decide)) u79 79),Z1175,Z1175⟩,⟨Z2063,(zp true [31,47,59] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z176,Z176⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [19,28,31] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R (R Z3153 u126 126) u127 127),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1603,(zp true [22,35,38] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3519,(zp false [23,30,39] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R u92 Z1026 92),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1878,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1878,Z1878⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3760,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z3760,Z3760⟩⟩,⟨⟨Z1193,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u102 102),Z1193,Z1193⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [35,38,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2882,(zp false [9,20,23] [] 0 0 (by decide)),Z2882,Z2882⟩,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127)⟩⟩,⟨⟨⟨(R u72 Z333 72),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u92 Z1459 92),(zp true [19,35,38] [] 0 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R (R Z3311 u126 126) u127 127),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,19,28] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [26,28,59] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3579,(zp false [23,53,54] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1949,(zp true [28,55,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,⟨Z3829,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u22 Z1216 22),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u79 79) u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2946,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩,(R (zp true [14,55] [16] 1 0 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [22,55] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1293,(R (zp true [14,41,47] [] 0 0 (by decide)) u79 79),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u102 102) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u127 127),(zp false [17,23,53] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [37,61] [32] 0 1 (by decide)) u102 102) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1518,(zp true [19,41,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R Z2456 u64 64),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z979,(zp true [11,26,55] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1807,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1807,Z1807⟩,⟨Z2650,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),Z2650,Z2650⟩,⟨Z3672,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩,⟨⟨Z1154,(R (zp true [14,19,41] [] 0 0 (by decide)) u79 79),Z1154,Z1154⟩,⟨Z2046,(zp true [31,38,41] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2841,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2841,Z2841⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1385 u28 28),(zp true [19,22,35] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u92 Z3098 92),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z565,(zp true [47,59] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1583,(zp true [22,28,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3467,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1002,(zp true [11,31,38] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1853,(zp true [28,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2676,(zp false [3,17,33] [] 0 0 (by decide)),Z2676,Z2676⟩,⟨Z3715,(zp false [30,39,51] [] 0 0 (by decide)),Z3715,Z3715⟩⟩,⟨⟨Z1179,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z1179,Z1179⟩,⟨Z2080,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2868,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2868,Z2868⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨(R u72 Z186 72),(zp true [31,47] [16] 0 0 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u92 Z1446 92),(zp true [19,28,59] [] 0 0 (by decide)),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2312 45),(zp false [3,23] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3181 u64 64),(zp false [18,23,30] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,14,28] [] 0 0 (by decide)) u79 79),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R Z1623 u79 79) u127 127),(zp true [22,38,47] [] 0 0 (by decide)),(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,57] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3533,(zp false [23,33,39] [] 0 0 (by decide)),Z3533,Z3533⟩⟩,⟨⟨Z1031,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1031,Z1031⟩,⟨Z1885,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z1885,Z1885⟩,⟨Z2734,(zp false [3,20,51] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3767,(zp false [39,53,54] [] 0 0 (by decide)),Z3767,Z3767⟩⟩,⟨⟨Z1198,(R (zp true [14,28,55] [] 0 0 (by decide)) u79 79),Z1198,Z1198⟩,⟨Z2155,(zp true [35,41,47] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2886,(zp false [9,23,51] [] 0 0 (by decide)),Z2886,Z2886⟩,(R (zp true [14,26] [16] 1 0 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [35,47] [32] 0 1 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1468,(zp true [19,35,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,53] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3315 u127 127),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,31,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3613,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u22 Z1097 22),(zp true [11,47,59] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1966 u6 6),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2795,(zp false [3,30,33] [] 0 0 (by decide)),Z2795,Z2795⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u72 Z1233 72),(R (zp true [14,35,47] [] 0 0 (by decide)) u79 79),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2957,(zp false [17,18,53] [] 0 0 (by decide)),Z2957,Z2957⟩,(R (R (zp true [14,61] [16] 1 0 (by decide)) u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,(zp true [26,31] [16] 1 0 (by decide)),Z88,Z88⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R (zp true [14,41,62] [] 0 0 (by decide)) u79 79) u127 127),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk43.2.1.2.2.1.1,(zp true [38,47,55] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R Z3074 u28 28) u64 64),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [38,55] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u22 Z1534 22),(zp true [19,47,59] [] 0 0 (by decide)),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R Z2485 u80 80),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,(zp false [20,33,39] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z984,(zp true [11,28,31] [] 0 0 (by decide)),Z984,Z984⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2661,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2661,Z2661⟩,⟨Z3680,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1159,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u126 126),Z1159,Z1159⟩,⟨Z2050,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z2050,Z2050⟩,⟨Z2847,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [28,47] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R u92 Z1391 92),(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1587,(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),Z1587,Z1587⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3491,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u92 Z1017 92),(zp true [11,31,59] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1859,(zp true [28,31,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2680,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩,⟨Z3722,(zp false [33,39,51] [] 0 0 (by decide)),Z3722,Z3722⟩⟩,⟨⟨Z1183,(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),Z1183,Z1183⟩,⟨(R u72 Z2084 72),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2873,(zp false [6,33,54] [] 0 0 (by decide)),Z2873,Z2873⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z300,(zp true [31,55] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u92 (R u90 Z1450 90) 92),(zp true [19,31,38] [] 0 0 (by decide)),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨bk109.2.1.1.1.1,(zp false [3,53] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3234 u64 64),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z727 16),(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1628 16),(zp true [22,47,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3551,(zp false [23,39,51] [] 0 0 (by decide)),Z3551,Z3551⟩⟩,⟨⟨Z1038,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1038,Z1038⟩,⟨Z1889,(zp true [28,41,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u22 Z2749 22),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3799,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z3799,Z3799⟩⟩,⟨⟨(R u22 Z1202 22),(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2178,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z2178,Z2178⟩,⟨Z2890,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2890,Z2890⟩,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [35,59] [32] 0 0 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1489,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1489,Z1489⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3323,(zp false [20,23,51] [] 0 0 (by decide)),Z3323,Z3323⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1748,(zp true [26,31,59] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.2.1.2.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3619,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1996,(zp true [31,35,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2807,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩,(m.conC 8 (by decide))⟩,⟨⟨(R u72 Z1244 72),(R (R (zp true [14,35,62] [] 0 0 (by decide)) u79 79) u127 127),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u90 Z2976 90),(zp false [17,20,30] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R (R (zp true [14,62] [32] 0 1 (by decide)) u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [19,59] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1278 u26 26),(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u102 102) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2993 u126 126),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1509,(zp true [19,38,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3335,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [11,26,28] [] 0 0 (by decide)),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨bk113.2.1.1.2.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3644,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (zp true [14,19,22] [] 0 0 (by decide)) u79 79),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z2017,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z2017,Z2017⟩,⟨Z2823,(zp false [3,39,53] [] 0 0 (by decide)),Z2823,Z2823⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u126 126),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk43.2.1.1.2.2.2,(zp true [41,47,55] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u92 Z3085 92),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [41,55] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1576,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1576,Z1576⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3434,(zp false [20,39,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z990,(zp true [11,28,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1840,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1840,Z1840⟩,⟨Z2667,(zp false [3,6,51] [] 0 0 (by decide)),Z2667,Z2667⟩,⟨Z3691,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3691,Z3691⟩⟩,⟨⟨Z1164,(R (zp true [14,22,38] [] 0 0 (by decide)) u79 79),Z1164,Z1164⟩,⟨Z2057,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z2057,Z2057⟩,⟨Z2859,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2859,Z2859⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1412,(zp true [19,26,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.2.1.1.1.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,53,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z613 u80 80),(zp true [55,59] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1592,(zp true [22,31,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3503,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u92 Z1023 92),(zp true [11,35,41] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1867,(zp true [28,35,41] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3756,(zp false [33,53,54] [] 0 0 (by decide)),Z3756,Z3756⟩⟩,⟨⟨Z1189,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u79 79) u127 127),Z1189,Z1189⟩,⟨(R u72 Z2095 72),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2879,(zp false [6,53,57] [] 0 0 (by decide)),Z2879,Z2879⟩,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (zp true [31,61] [32] 0 0 (by decide)) u126 126),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u92 (R u90 Z1455 90) 92),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨bk109.1.2.2.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3308,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z3308,Z3308⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u79 79) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1658 92),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3574,(zp false [23,51,54] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z1083,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1083,Z1083⟩,⟨(R (R Z1939 u69 69) u102 102),(zp true [28,47,59] [] 0 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3824,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3824,Z3824⟩⟩,⟨⟨Z1210,(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),Z1210,Z1210⟩,⟨Z2203,(zp true [35,55,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [14,41] [16] 1 0 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u90 Z1286 90),(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z474,(R (zp true [37,59] [16] 1 0 (by decide)) u102 102),Z474,Z474⟩,⟨(R Z1515 u94 94),(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3352,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z962,(zp true [11,26,38] [] 0 0 (by decide)),Z962,Z962⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2646,(zp false [51,54] [46] 0 1 (by decide)),Z2646,Z2646⟩,⟨Z3654,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩,⟨⟨Z1151,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),Z1151,Z1151⟩,⟨Z2022,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z2022,Z2022⟩,⟨(R Z2838 u127 127),(zp false [3,51,54] [] 0 0 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1371,(R (R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u126 126) u127 127),Z1371,Z1371⟩,⟨bk107.2.1.2.1.2.1,(zp true [41,55,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u92 Z3093 92),(zp false [17,33,39] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1580,(zp true [22,26,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3462,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z996,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z996,Z996⟩,⟨Z1847,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1847,Z1847⟩,⟨Z2673,(zp false [3,17,20] [] 0 0 (by decide)),Z2673,Z2673⟩,⟨Z3710,(zp false [30,33,51] [] 0 0 (by decide)),Z3710,Z3710⟩⟩,⟨⟨Z1176,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u126 126),Z1176,Z1176⟩,⟨Z2066,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨(R Z2865 u64 64),(zp false [6,23,53] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [31,38] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R u92 (R u90 Z1443 90) 92),(zp true [19,28,35] [] 0 0 (by decide)),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3176,(zp false [18,20,23] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1609,(zp true [22,35,59] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3524,(zp false [23,30,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z1028,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1028,Z1028⟩,⟨Z1879,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3761,(zp false [39,51,53] [] 0 0 (by decide)),Z3761,Z3761⟩⟩,⟨⟨Z1195,(R (zp true [14,28,38] [] 0 0 (by decide)) u79 79),Z1195,Z1195⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [35,38,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2883,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2883,Z2883⟩,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127)⟩⟩,⟨⟨⟨(R u72 Z336 72),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u92 Z1464 92),(zp true [19,35,41] [] 0 0 (by decide)),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨bk109.2.1.2.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R (R Z3312 u126 126) u127 127),(zp false [18,51,53] [] 0 0 (by decide)),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(zp true [11,19,31] [] 0 0 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3589,(zp false [23,53,57] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1955,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,⟨Z3830,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3830,Z3830⟩⟩,⟨⟨Z1219,(R (R (zp true [14,35,37] [] 0 0 (by decide)) u79 79) u102 102),Z1219,Z1219⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2947,(zp false [17,18,30] [] 0 0 (by decide)),Z2947,Z2947⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [22,59] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1299,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1299,Z1299⟩,⟨Z2242,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),Z2242,Z2242⟩,⟨Z3052,(zp false [17,23,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u22 Z1521 22),(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2482,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2482,Z2482⟩,⟨Z3366,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3366,Z3366⟩⟩,⟨⟨Z980,(zp true [11,26,59] [] 0 0 (by decide)),Z980,Z980⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,38,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2651,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2651,Z2651⟩,⟨Z3674,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3674,Z3674⟩⟩,⟨⟨Z1155,(R (zp true [14,19,47] [] 0 0 (by decide)) u79 79),Z1155,Z1155⟩,⟨Z2047,(zp true [31,38,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2843,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1386,(zp true [19,22,47] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3099,(zp false [17,39,51] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z566 16),(zp true [47,59] [32] 0 1 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1584,(zp true [22,28,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3472,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3472,Z3472⟩⟩,⟨⟨Z1005,(zp true [11,31,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1856,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1856,Z1856⟩,⟨Z2677,(zp false [3,17,39] [] 0 0 (by decide)),Z2677,Z2677⟩,⟨Z3716,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3716,Z3716⟩⟩,⟨⟨Z1180,(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),Z1180,Z1180⟩,⟨Z2081,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),Z2081,Z2081⟩,⟨Z2869,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2869,Z2869⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(zp true [31,47] [16] 1 0 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u92 Z1447 92),(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3182 u64 64),(zp false [18,23,39] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1624 u79 79) u127 127),(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3545,(zp false [23,33,51] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨(R u92 Z1032 92),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1886,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1886,Z1886⟩,⟨Z2737,(zp false [3,20,53] [] 0 0 (by decide)),Z2737,Z2737⟩,⟨Z3771,(zp false [39,53,57] [] 0 0 (by decide)),Z3771,Z3771⟩⟩,⟨⟨Z1199,(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),Z1199,Z1199⟩,⟨Z2175,(zp true [35,41,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2887,(zp false [9,23,53] [] 0 0 (by decide)),Z2887,Z2887⟩,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(zp true [35,55] [32] 0 1 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1471,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3316 u126 126),(zp false [20,23,30] [] 0 0 (by decide)),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3614,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u22 Z1099 22),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1967 u6 6),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2796,(zp false [3,30,39] [] 0 0 (by decide)),Z2796,Z2796⟩,(zb 59 0 (by decide))⟩,⟨⟨(R u72 Z1235 72),(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2958,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2958,Z2958⟩,(R (R (zp true [14,61] [32] 0 0 (by decide)) u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk43.2.1.2.1.1,(zp true [38,47,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R Z3075 u28 28) u64 64),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [38,59] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1572,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨(R Z2486 u80 80),(zp false [18,30] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3412,(zp false [20,33,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z985,(zp true [11,28,35] [] 0 0 (by decide)),Z985,Z985⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2662,(zp false [3,6,20] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3682,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩,⟨⟨Z1160,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u79 79) u127 127),Z1160,Z1160⟩,⟨Z2051,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z2051,Z2051⟩,⟨Z2850,(zp false [6,17,30] [] 0 0 (by decide)),Z2850,Z2850⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [28,55] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u92 Z1393 92),(zp true [19,26,28] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.2.2.1.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk45.2.2.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1588,(zp true [22,31,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3495,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1018,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1018,Z1018⟩,⟨Z1862,(zp true [28,31,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2681,(zp false [3,18,20] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3733,(zp false [33,39,53] [] 0 0 (by decide)),Z3733,Z3733⟩⟩,⟨⟨Z1185,(R (zp true [14,26,47] [] 0 0 (by decide)) u79 79),Z1185,Z1185⟩,⟨(R u72 Z2085 72),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2874,(zp false [6,39,51] [] 0 0 (by decide)),Z2874,Z2874⟩,(zp true [11,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z317,(zp true [31,55] [32] 0 1 (by decide)),Z317,Z317⟩,⟨(R u92 (R u90 Z1451 90) 92),(zp true [19,31,41] [] 0 0 (by decide)),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3235 u64 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1633 16),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3553,(zp false [23,39,53] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z1042,(zp true [11,38,41] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1890,(zp true [28,41,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u22 Z2750 22),(zp false [3,23,33] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3800,(zp false [51,53,54] [] 0 0 (by decide)),Z3800,Z3800⟩⟩,⟨⟨(R u22 Z1203 22),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u79 79) u102 102),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2179,(zp true [35,47,55] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z2891,(zp false [9,33,51] [] 0 0 (by decide)),Z2891,Z2891⟩,(R (zp true [14,35] [16] 1 0 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 Z398 72),(zp true [35,59] [32] 0 1 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1490,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3324,(zp false [20,23,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,22,31] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1749,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1749,Z1749⟩,⟨bk113.2.1.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3620,(zp false [24,33,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2002,(zp true [31,35,55] [] 0 0 (by decide)),Z2002,Z2002⟩,⟨Z2810,(zp false [3,33,39] [] 0 0 (by decide)),Z2810,Z2810⟩,(zb 59 3 (by decide))⟩,⟨⟨(R u72 Z1246 72),(R (R (zp true [14,37,41] [] 0 0 (by decide)) u79 79) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2986,(zp false [17,20,39] [] 0 0 (by decide)),Z2986,Z2986⟩,(zp true [19,38] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [22,26] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1279 u26 26),(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u79 79) u102 102) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2999,(zp false [17,23,24] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z455,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),Z455,Z455⟩,⟨Z1510,(zp true [19,38,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,30] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3337,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z936,(zp true [11,26,31] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z1781 u66 66),(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3649,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z2018,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z2018,Z2018⟩,⟨(R Z2834 u127 127),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [26,55] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u79 79) u127 127),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk43.2.1.1.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u92 Z3087 92),(zp false [17,30,53] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [41,59] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1577,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z1577,Z1577⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3437,(zp false [20,39,54] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z992,(zp true [11,28,55] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1841,(zp true [26,55,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2670,(zp false [3,6,54] [] 0 0 (by decide)),Z2670,Z2670⟩,⟨Z3696,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3696,Z3696⟩⟩,⟨⟨Z1167,(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),Z1167,Z1167⟩,⟨Z2060,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z2060,Z2060⟩,⟨(R Z2861 u64 64),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [31,35] [32] 0 1 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp true [19,26,59] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z618,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z618,Z618⟩,⟨Z1599,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1599,Z1599⟩,⟨bk49.1.2.2.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3505,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u92 Z1024 92),(zp true [11,35,47] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1875,(zp true [28,35,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3758,(zp false [33,53,57] [] 0 0 (by decide)),Z3758,Z3758⟩⟩,⟨⟨Z1190,(R (zp true [14,28,31] [] 0 0 (by decide)) u79 79),Z1190,Z1190⟩,⟨(R Z2096 u102 102),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u102 102) u126 126),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2880,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2880,Z2880⟩,(R (zp true [11,61] [32] 0 0 (by decide)) u126 126)⟩⟩,⟨⟨⟨(R Z325 u8 8),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u92 Z1457 92),(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3309,(zp false [18,39,51] [] 0 0 (by decide)),Z3309,Z3309⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,19,22] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1660,(zp true [26,28,41] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3575,(zp false [23,51,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(zp true [11,41,47] [] 0 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1944,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1944,Z1944⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3825,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3825,Z3825⟩⟩,⟨⟨(R u22 Z1212 22),(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2204,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2204,Z2204⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zp true [22,41] [32] 0 1 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u90 Z1287 90),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u79 79) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u102 102) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1516 u94 94),(zp true [19,41,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3353,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z968,(zp true [11,26,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2647,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2647,Z2647⟩,⟨Z3656,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩,⟨⟨Z1152,(R (R (zp true [14,19,37] [] 0 0 (by decide)) u79 79) u102 102),Z1152,Z1152⟩,⟨Z2043,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z2043,Z2043⟩,⟨(R Z2839 u127 127),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R Z2839 u127 127),(R Z2839 u127 127)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1383 u28 28),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u92 Z3096 92),(zp false [17,33,51] [] 0 0 (by decide)),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1581,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1581,Z1581⟩,⟨bk113.1.1.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3463,(zp false [20,53,54] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z999,(zp true [11,31,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1849,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z1849,Z1849⟩,⟨Z2674,(zp false [3,17,23] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3712,(zp false [30,33,57] [] 0 0 (by decide)),Z3712,Z3712⟩⟩,⟨⟨Z1177,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u127 127),Z1177,Z1177⟩,⟨(R Z2072 u8 8),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2866 u64 64),(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(zp true [31,41] [16] 1 0 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u92 Z1444 92),(zp true [19,28,41] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk45.1.2.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3179 u64 64),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [61,62] [32] 0 1 (by decide)) u126 126) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3528,(zp false [23,30,53] [] 0 0 (by decide)),Z3528,Z3528⟩⟩,⟨⟨(R u92 Z1029 92),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1880,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1880,Z1880⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3762,(zp false [39,51,54] [] 0 0 (by decide)),Z3762,Z3762⟩⟩,⟨⟨Z1196,(R (zp true [14,28,41] [] 0 0 (by decide)) u79 79),Z1196,Z1196⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [35,38,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2884,(zp false [9,20,53] [] 0 0 (by decide)),Z2884,Z2884⟩,(R (zp true [14,19] [16] 1 0 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z1466,(zp true [19,35,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(zp false [6,39] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3313 u126 126) u127 127),(zp false [18,53,57] [] 0 0 (by decide)),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3591,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z1094 u69 69),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1964,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z1964,Z1964⟩,⟨Z2787,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩,⟨Z3831,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z3831,Z3831⟩⟩,⟨⟨(R Z1226 u8 8),(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2949,(zp false [17,18,39] [] 0 0 (by decide)),Z2949,Z2949⟩,(R (zp true [14,59] [16] 1 0 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1306,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1306,Z1306⟩,⟨bk43.2.1.2.1.2.2,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u102 102) u126 126) u127 127),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3054,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z492 78),(zp true [38,41] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1523,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨(R Z2483 u80 80),(zp false [18,23] [46] 0 1 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3382,(zp false [20,30,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z981,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z981,Z981⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2659,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2659,Z2659⟩,⟨Z3675,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩,⟨⟨Z1156,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z1156,Z1156⟩,⟨Z2048,(zp true [31,38,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2844,(zp false [6,17,20] [] 0 0 (by decide)),Z2844,Z2844⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [28,41] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u92 Z1387 92),(zp true [19,22,55] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3105,(zp false [17,39,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z567,(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),Z567,Z567⟩,⟨Z1585,(zp true [22,28,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3488,(zp false [23,24,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1008,(zp true [11,31,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1857,(zp true [28,31,38] [] 0 0 (by decide)),Z1857,Z1857⟩,⟨Z2678,(zp false [3,17,51] [] 0 0 (by decide)),Z2678,Z2678⟩,⟨Z3718,(zp false [30,53,57] [] 0 0 (by decide)),Z3718,Z3718⟩⟩,⟨⟨Z1181,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u79 79) u102 102),Z1181,Z1181⟩,⟨(R u72 Z2082 72),(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2870,(zp false [6,33,39] [] 0 0 (by decide)),Z2870,Z2870⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [31,47] [32] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u92 Z1448 92),(zp true [19,31,35] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3184 u64 64),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1625,(zp true [22,41,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3547,(zp false [23,33,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨(R u92 Z1033 92),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1887,(zp true [28,38,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u22 Z2744 22),(zp false [3,20,54] [] 0 0 (by decide)),(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3773,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3773,Z3773⟩⟩,⟨⟨Z1200,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u126 126),Z1200,Z1200⟩,⟨Z2176,(zp true [35,41,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2888,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),Z2888,Z2888⟩,(R (zp true [14,28] [16] 1 0 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(zp true [35,59] [16] 0 0 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1477,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3318,(zp false [20,23,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1731,(zp true [26,31,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.1.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3616,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1968 u6 6),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2797,(zp false [3,30,51] [] 0 0 (by decide)),Z2797,Z2797⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1236,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z1236,Z1236⟩,⟨(R u43 Z2225 43),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u102 102) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,(zp false [17,20,23] [] 0 0 (by decide)),Z2960,Z2960⟩,(R (R (zp true [14,61] [32] 0 1 (by decide)) u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1341 90),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3076 u28 28),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1573,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1573,Z1573⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3413,(zp false [20,33,53] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z986,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z986,Z986⟩,⟨Z1833,(zp true [26,47,55] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2664,(zp false [3,6,30] [] 0 0 (by decide)),Z2664,Z2664⟩,⟨Z3683,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3683,Z3683⟩⟩,⟨⟨Z1161,(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),Z1161,Z1161⟩,⟨Z2052,(zp true [31,41,47] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2852,(zp false [6,17,51] [] 0 0 (by decide)),Z2852,Z2852⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [28,59] [16] 1 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1394 92),(zp true [19,26,31] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2294,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2294,Z2294⟩,⟨bk45.2.2.2.1.1,(zp false [17,51,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z593,(R (zp true [47,62] [16] 0 0 (by decide)) u127 127),Z593,Z593⟩,⟨Z1589,(zp true [22,31,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3496,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1019,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1019,Z1019⟩,⟨Z1863,(zp true [28,31,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3735,(zp false [33,51,53] [] 0 0 (by decide)),Z3735,Z3735⟩⟩,⟨⟨Z1186,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1186,Z1186⟩,⟨Z2092,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z2092,Z2092⟩,⟨Z2875,(zp false [6,39,53] [] 0 0 (by decide)),Z2875,Z2875⟩,(zp true [11,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z320,(zp true [31,59] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u92 (R u90 Z1452 90) 92),(zp true [19,31,47] [] 0 0 (by decide)),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u16 Z1639 16),(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3555,(zp false [23,39,54] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1044 22),(zp true [11,38,55] [] 0 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u22 Z2752 22),(zp false [3,23,39] [] 0 0 (by decide)),(R u22 Z2752 22),(R u22 Z2752 22)⟩,⟨Z3803,(zp false [51,53,57] [] 0 0 (by decide)),Z3803,Z3803⟩⟩,⟨⟨(R u22 Z1205 22),(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2196,(zp true [35,47,59] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z2892,(zp false [9,33,53] [] 0 0 (by decide)),Z2892,Z2892⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1503,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨bk109.2.2.1.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3325,(zp false [20,23,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z883,(zp true [11,22,38] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1754,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1754,Z1754⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3633,(zp false [24,53,57] [] 0 0 (by decide)),Z3633,Z3633⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2006,(zp true [31,35,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2817,(zp false [3,33,53] [] 0 0 (by decide)),Z2817,Z2817⟩,(zb 59 4 (by decide))⟩,⟨⟨(R u72 Z1247 72),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨bk107.2.1.1.1.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u90 Z2987 90),(zp false [17,20,51] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩,(zp true [19,47] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [22,31] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u90 Z1281 90),(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u102 102) u126 126),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z459,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z459,Z459⟩,⟨(R Z1513 u94 94),(zp true [19,38,59] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3339,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z941,(zp true [11,26,35] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R (R Z1782 u66 66) u102 102),(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2628,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z2628,Z2628⟩,⟨Z3652,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3652,Z3652⟩⟩,⟨⟨Z1148,(R (zp true [14,19,28] [] 0 0 (by decide)) u79 79),Z1148,Z1148⟩,⟨Z2020,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z2020,Z2020⟩,⟨(R Z2835 u127 127),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [26,55] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u79 79) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.2.1.1.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3089,(zp false [17,30,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [41,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1578,(zp true [22,26,28] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3439,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z3439,Z3439⟩⟩,⟨⟨Z993,(zp true [11,28,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1843,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1843,Z1843⟩,⟨Z2671,(zp false [3,9,39] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3707,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3707,Z3707⟩⟩,⟨⟨Z1168,(R (zp true [14,22,47] [] 0 0 (by decide)) u79 79),Z1168,Z1168⟩,⟨Z2061,(zp true [31,47,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R Z2862 u64 64),(zp false [6,20,53] [] 0 0 (by decide)),(R Z2862 u64 64),(R Z2862 u64 64)⟩,(zp true [11,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1600,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1600,Z1600⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3506,(zp false [23,30,33] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1025,(zp true [11,35,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1877,(zp true [28,35,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3759,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3759,Z3759⟩⟩,⟨⟨Z1192,(R (zp true [14,28,35] [] 0 0 (by decide)) u79 79),Z1192,Z1192⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [35,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2881,(zp false [9,17,23] [] 0 0 (by decide)),Z2881,Z2881⟩,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 Z1458 92),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3310,(zp false [18,39,53] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,19,26] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u92 Z1669 92),(zp true [26,28,47] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2574,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2574,Z2574⟩,⟨Z3578,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3578,Z3578⟩⟩,⟨⟨(R Z1090 u86 86),(zp true [11,41,55] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1946,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1946,Z1946⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,⟨Z3826,(zp false [53,54,57] [] 0 0 (by decide)),Z3826,Z3826⟩⟩,⟨⟨(R u22 Z1214 22),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u79 79) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2206,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2206,Z2206⟩,⟨Z2942,(zp false [17,18,23] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (zp true [14,47] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1292,(R (R (zp true [14,38,62] [] 0 0 (by decide)) u79 79) u127 127),Z1292,Z1292⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [37,61] [16] 1 0 (by decide)) u102 102) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1517 u94 94),(zp true [19,41,55] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2435,(zp false [17,54] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3357,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z970,(zp true [11,26,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u102 102) u126 126),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2648,(zp false [53,54] [46] 0 1 (by decide)),Z2648,Z2648⟩,⟨Z3671,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3671,Z3671⟩⟩,⟨⟨Z1153,(R (zp true [14,19,38] [] 0 0 (by decide)) u79 79),Z1153,Z1153⟩,⟨Z2044,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z2044,Z2044⟩,⟨Z2840,(zp false [3,53,57] [] 0 0 (by decide)),Z2840,Z2840⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1384 u28 28),(zp true [19,22,31] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk107.2.1.2.1.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u92 Z3097 92),(zp false [17,33,53] [] 0 0 (by decide)),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨(R Z559 u79 79),(zp true [47,55] [32] 0 1 (by decide)),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1582,(zp true [22,28,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3465,(zp false [20,53,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1001,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1001,Z1001⟩,⟨Z1850,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1850,Z1850⟩,⟨Z2675,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2675,Z2675⟩,⟨Z3713,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z3713,Z3713⟩⟩,⟨⟨Z1178,(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),Z1178,Z1178⟩,⟨(R Z2074 u8 8),(zp true [31,55,59] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2867,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102)⟩⟩,⟨⟨⟨(R u72 Z185 72),(zp true [31,41] [32] 0 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u92 Z1445 92),(zp true [19,28,47] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3180 u64 64),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1622 u79 79) u127 127),(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3531,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u92 Z1030 92),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1884,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3763,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3763,Z3763⟩⟩,⟨⟨Z1197,(R (zp true [14,28,47] [] 0 0 (by decide)) u79 79),Z1197,Z1197⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2885,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩,(R (zp true [14,22] [32] 0 1 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [35,41] [32] 0 1 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1467,(zp true [19,35,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2329,(zp false [6,51] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨(R (R Z3314 u126 126) u127 127),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3596,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u22 Z1096 22),(zp true [11,47,55] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1965 u6 6),(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2789,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2789,Z2789⟩,(zb 57 0 (by decide))⟩,⟨⟨Z1232,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1232,Z1232⟩,⟨bk43.2.1.1.1.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2952,(zp false [17,18,51] [] 0 0 (by decide)),Z2952,Z2952⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u126 126),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk43.2.1.2.1.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3073 u64 64),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u22 Z1528 22),(zp true [19,47,55] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R Z2484 u80 80),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3385,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z983,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z983,Z983⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2660,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z2660,Z2660⟩,⟨Z3677,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z3677,Z3677⟩⟩,⟨⟨Z1158,(R (zp true [14,19,59] [] 0 0 (by decide)) u79 79),Z1158,Z1158⟩,⟨Z2049,(zp true [31,38,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2846,(zp false [6,17,23] [] 0 0 (by decide)),Z2846,Z2846⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [28,47] [16] 1 0 (by decide)),Z141,Z141⟩,⟨(R u92 Z1388 92),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk107.2.1.1.2.2.2,(zp true [47,55,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,39,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1586,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1586,Z1586⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3489,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1016,(zp true [11,31,55] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1858,(zp true [28,31,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2679,(zp false [3,17,53] [] 0 0 (by decide)),Z2679,Z2679⟩,⟨Z3719,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1182,(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),Z1182,Z1182⟩,⟨Z2083,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z2083,Z2083⟩,⟨Z2871,(zp false [6,33,51] [] 0 0 (by decide)),Z2871,Z2871⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z218 u6 6),(zp true [31,47] [32] 0 1 (by decide)),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u92 Z1449 92),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk109.1.2.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3232 u64 64),(zp false [18,23,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u79 79) u102 102),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1627,(zp true [22,47,55] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3550,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u92 Z1035 92),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u102 102) u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1888,(zp true [28,41,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2748,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2748,Z2748⟩,⟨Z3774,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1201,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u127 127),Z1201,Z1201⟩,⟨Z2177,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨Z2889,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [35,59] [16] 1 0 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1483,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1483,Z1483⟩,⟨bk45.2.1.2.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3319,(zp false [20,23,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,19,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1742,(zp true [26,31,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3617,(zp false [24,30,53] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨(R u22 Z1102 22),(zp true [11,55,59] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1969 u6 6),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2805,(zp false [3,30,54] [] 0 0 (by decide)),Z2805,Z2805⟩,(zb 59 2 (by decide))⟩,⟨⟨(R u72 Z1237 72),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u79 79) u126 126),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z2971 u26 26),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R (R (zp true [14,62] [16] 1 0 (by decide)) u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,38] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u90 Z1342 90),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R Z3077 u28 28) u64 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1574,(zp true [19,55,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u49 Z2505 49),(zp false [18,53] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3432,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩,⟨⟨Z988,(zp true [11,28,38] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1837,(zp true [26,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2665,(zp false [3,6,33] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3684,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩,⟨⟨Z1162,(R (zp true [14,22,28] [] 0 0 (by decide)) u79 79),Z1162,Z1162⟩,⟨Z2054,(zp true [31,41,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2853,(zp false [6,17,53] [] 0 0 (by decide)),Z2853,Z2853⟩,(R (zp true [11,14] [32] 0 1 (by decide)) u79 79)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u92 Z1395 92),(zp true [19,26,38] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [47,62] [32] 0 0 (by decide)) u127 127),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1590,(zp true [22,31,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u113 Z2521 113),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u92 Z1020 92),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1864,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1864,Z1864⟩,⟨Z2705,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2705,Z2705⟩,⟨Z3737,(zp false [33,51,54] [] 0 0 (by decide)),Z3737,Z3737⟩⟩,⟨⟨Z1187,(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),Z1187,Z1187⟩,⟨(R u72 Z2093 72),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2877,(zp false [6,39,54] [] 0 0 (by decide)),Z2877,Z2877⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (zp true [31,61] [16] 0 0 (by decide)) u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u92 (R u90 Z1453 90) 92),(zp true [19,31,55] [] 0 0 (by decide)),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨bk109.2.1.1.1.2,(zp false [6,18] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3237,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3559,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3559,Z3559⟩⟩,⟨⟨(R u22 Z1051 22),(zp true [11,38,59] [] 0 0 (by decide)),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u22 Z2754 22),(zp false [3,23,51] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3820,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3820,Z3820⟩⟩,⟨⟨Z1206,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z1206,Z1206⟩,⟨Z2199,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2199,Z2199⟩,⟨bk49.2.2.2.1.1,(zp false [9,39,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (R (zp true [14,37] [32] 0 1 (by decide)) u79 79) u102 102)⟩⟩,⟨⟨⟨bk1.2.2.2.2.1.2,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1506,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3327,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1755,(zp true [26,35,41] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.2.1,(zp false [33,53] [40] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3635,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u22 Z1110 22),(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2008,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2008,Z2008⟩,⟨Z2819,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2819,Z2819⟩,(zb 59 5 (by decide))⟩,⟨⟨(R Z1249 u86 86),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u79 79) u102 102),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u102 102) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u90 Z2988 90),(zp false [17,20,53] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩,(zp true [19,47] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
