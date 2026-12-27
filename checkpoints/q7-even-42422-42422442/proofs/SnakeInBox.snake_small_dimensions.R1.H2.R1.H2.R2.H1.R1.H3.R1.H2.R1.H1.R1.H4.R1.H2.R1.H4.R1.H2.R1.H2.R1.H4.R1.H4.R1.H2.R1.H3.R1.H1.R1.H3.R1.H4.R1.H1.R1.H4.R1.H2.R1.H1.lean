import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s34887 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 918844288233209928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485877828) (lf 1135017068803883080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 7010501413119470108680) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044928033423917192) (lf 7379562399781945344016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092016033906830) (lf 1144019870683217984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007367613317292) (lf 8707800029585975410702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 7822347312344609701912) (lf 12148170899) (lf 12148170899)) (node (lf 729159) (lf 1004393985495842824) (lf 729159) (lf 729159)) (node (lf 139104664461525) (lf 936839987327336486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893331) (lf 105564659540032) (lf 10268893331) (lf 10268893331)) (node (lf 12953575607) (lf 1008900885806055464) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 950352990869733412) (lf 16980353229) (lf 16980353229)) (lf 9408965512754617893054))) (node (node (node (lf 1597587) (lf 3227955) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1144030866671910996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747592) (lf 1080987067414872160) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282128667113555558440) (lf 9002947931467330224136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 7084261376612771282968) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 1135023666544738388) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 1153019371074240532) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805715087) (lf 100066498117656) (lf 10805715087) (lf 10805715087)) (node (lf 64325255864341) (lf 900814494077878302) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 950373879980359692) (lf 1630359) (lf 1630359)) (lf 16577781943)) (node (node (lf 10330573028832560988168) (lf 864790095440904244) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592313) (lf 7379562412976084877352) (lf 4362592313) (lf 4362592313)) (node (lf 141302345474257) (lf 1062965521945559082) (lf 141302345474257) (lf 141302345474257)) (lf 17248952513))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 819742003263946768) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162629) (lf 7527136372163099492404) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1071944681640542220) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 1135001674298916888) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556937) (lf 8855355995265201438784) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 882798996190953514) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 107213927727134) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 918834390145531934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 950352989795991572) (lf 1827037) (lf 1827037)) (lf 16980599019)) (node (node (lf 10671579275) (lf 112163273752652) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 9372080988917983051816) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1098994320709419076) (lf 1892581) (lf 1892581)) (lf 3227913))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 1135001673762045968) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 8265096207105371308084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1153035863212032012) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961376916589078724614) (lf 3473791) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1974417) (lf 1008906382290452504) (lf 1974417) (lf 1974417)) (node (lf 696403) (lf 8855355999663247949896) (lf 696403) (lf 696403)) (node (lf 68727329415253) (lf 1071971071261786192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283283) (lf 1144021518340046878) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451705548954) (lf 7822338308443889827870) (lf 137451705548954) (lf 137451705548954)) (node (lf 1810525) (lf 116011631378500) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 8191210140627843104910) (lf 918839888039215168) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 123157517533280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 7674485120582419595272) (lf 7047258181) (lf 7047258181)) (lf 3473689)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 1008918478260535372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 1342130965958639626) (lf 8265006115321614434320) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434573) (lf 927853685638807628) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 1153052356020912142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898505) (lf 954870333050617872) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 9371900836136794882072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778263) (lf 950373879711924232) (lf 778263) (lf 778263)) (node (lf 9298262528114529304756) (lf 140749434191922) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546515) (lf 113262785298510) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 819754099502645288) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 1004417077119418404) (lf 1040479) (lf 1040479)) (lf 17249067249))) (node (node (node (lf 1409359877) (lf 3227961) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 1144037463741677664) (lf 125906229469349) (lf 125906229469349)) (node (lf 7181295691) (lf 1144046258291196016) (lf 7181295691) (lf 7181295691)) (node (lf 16175145189) (lf 1153055654153191432) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 7084306412609045069848) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843385361) (lf 1144037462869262432) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 878307490654584856) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 1008900885134966814) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 140751649472524) (lf 5973385289) (lf 5973385289)) (lf 17248985321)) (node (node (lf 88520954929289) (lf 954870335466537012) (lf 88520954929289) (lf 88520954929289)) (node (lf 141300197744801) (lf 8265006128515753967656) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564942032) (lf 122608297689144) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 819747500822167568) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947140) (lf 8855301945472603127860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1153011673955860492) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 3277173) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040386703) (lf 7379508360984463310872) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556881) (lf 8855365002464456196160) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 114359947362360) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 107214598815774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 1080963976731164702) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 1098994317488193556) (lf 1810587) (lf 1810587)) (lf 2089211)) (node (node (lf 221205) (lf 123158390030432) (lf 221205) (lf 221205)) (node (lf 97926681115943859833552900) (lf 918833291573428276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1062965524495695952) (lf 1876131) (lf 1876131)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440740) (lf 7822230214356251344912) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707854107422429315212) (lf 8855446060660679245876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 1153055654421626892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365063) (lf 139651063988259) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174653585) (lf 7379562404179991855128) (lf 16174653585) (lf 16174653585)) (node (lf 1990867) (lf 9371900864724097204300) (lf 1990867) (lf 1990867)) (node (lf 13724936101521842143284) (lf 1071986464424575084) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117110136283269) (lf 900827139132686376) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140533) (lf 9298113863140357341214) (lf 8389140533) (lf 8389140533)) (node (lf 794717) (lf 127557510103144) (lf 794717) (lf 794717)) (lf 14093884496544902529118)) (node (node (lf 106113677910169) (lf 954868685058244672) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302181895) (lf 900825490133680192) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1144026468625399884) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 954876382243618894) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 140746615619592) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 7822320286348798918672) (lf 15772000427) (lf 15772000427)) (node (lf 44535523123217) (lf 1135019268498227276) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194347) (lf 882793497827508244) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080250851340) (lf 878288798956634136) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3557187621) (lf 774711505487986718) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038938879508502) (lf 140752454746120) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 140753326932024) (lf 2023667) (lf 2023667))) (node (node (lf 12282159239) (lf 138550009159804) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 9297969753449839362088) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 950352991003951142) (lf 2089183) (lf 2089183)) (lf 141304358772929))) (node (node (node (lf 4630618117) (lf 3244349) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 774702708455309328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 918834391621926964) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 7231790286609372577804) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (node (lf 1400975) (lf 100067102097432) (lf 1400975) (lf 1400975)) (node (lf 132505178595533) (lf 7822320312737077985344) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 1153051256911921172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940557) (lf 954870333587488792) (lf 14026940557) (lf 14026940557)) (node (lf 134702322458773) (lf 819754098831556638) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973286937) (lf 950352989393338382) (lf 5973286937) (lf 5973286937)) (lf 17181884648)) (node (node (lf 84122707067016) (lf 1135006073083625524) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 7822320299542938452008) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 134154579509304) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 810742500590780432) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114897932) (lf 9298059832039456702516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 140746884055052) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1581229) (lf 8264952076524132401176) (lf 1581229) (lf 1581229)) (node (lf 132505178546321) (lf 9298113881832055013440) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175145169) (lf 1071961175657136190) (lf 16175145169) (lf 16175145169))) (node (node (lf 1677893637) (lf 918841536971112478) (lf 1677893637) (lf 1677893637)) (node (lf 1405158271937314856) (lf 7527136360068471586846) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1826971) (lf 116009618112550) (lf 1826971) (lf 1826971)) (lf 8389615733)) (node (node (lf 1302559) (lf 131954483052656) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1080962878159061044) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1099008065611399276) (lf 1925315) (lf 1925315)) (lf 3440913))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 9371756716550672252944) (lf 92919941079177) (lf 92919941079177)) (node (lf 100948774286038799349235726) (lf 9372080995515052818484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 936836692953399310) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892722831) (lf 107213927612432) (lf 13892722831) (lf 13892722831)) (node (lf 16174817425) (lf 8265006119719660945432) (lf 16174817425) (lf 16174817425)) (node (lf 102762974726248130400632900) (lf 9298239993616737894484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 7674593222366639472676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 1144021519011135528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 130856044986478) (lf 8389369933) (lf 8389369933)) (lf 115457101795695841518534718)) (node (node (lf 123708011454623) (lf 1080969474624847936) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 1008911881190768704) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 738678308946083848) (lf 15906709733) (lf 15906709733)) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 29139809902597) (lf 1144027568137027662) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035209) (lf 1008922876307046484) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1153029265873731592) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 3162467) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234469) (lf 9372080975723843518480) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 1135020368009855054) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 1098966279941685268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731956877) (lf 810731499300347928) (lf 9731956877) (lf 9731956877)) (node (lf 3825639461) (lf 9297915704756752678942) (lf 3825639461) (lf 3825639461)) (node (lf 1827015) (lf 950352989259120652) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 1153051260938453072) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759285257) (lf 100067638149155) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 1008906383364194344) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 950357389318963242) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224686305))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7822104113566684741648) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1080963978207559732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 87970325921804) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 1958055) (lf 927836091439497240) (lf 1958055) (lf 1958055)) (node (lf 114912858284177) (lf 9371846814931498893376) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792662138960) (lf 140748495519780) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14027071633) (lf 1135014318682636312) (lf 14027071633) (lf 14027071633)) (node (lf 134152566636692) (lf 8855247890182446678046) (lf 134152566636692) (lf 134152566636692)) (node (lf 1007691) (lf 116009215361044) (lf 1007691) (lf 1007691)) (lf 8523833459)) (node (node (lf 253979) (lf 105565331415104) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 9298113868637915480104) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1044957721847988286) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 918828891647868944) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 9298077846437966217268) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 1153029266142167052) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 17043571204107) (lf 3506557) (lf 17043571204107) (lf 17043571204107)) (node (lf 1384593) (lf 864791194214334488) (lf 1384593) (lf 1384593)) (node (lf 8855378520966094717072) (lf 9298239982621621616704) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16443662515) (lf 1071964474192019524) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425477) (lf 1008913529518686238) (lf 5704425477) (lf 5704425477)) (node (lf 12013887643) (lf 8855301933377975222302) (lf 12013887643) (lf 12013887643)) (node (lf 2056395) (lf 10738098232) (lf 2056395) (lf 2056395)) (lf 9445872513900345131228)) (node (node (lf 10551960982613777367054) (lf 138551552819324) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 109963377999944) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424531))) (node (node (node (lf 79791760605869319544422404) (lf 3473749) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342749833) (lf 1008906381753581584) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 954868686333313088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 7674584203072756809742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480967) (lf 100065222352912) (lf 10671480967) (lf 10671480967)) (node (lf 11289920812058490978322) (lf 7822320290746845429784) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1098999269653364932) (lf 1004380791356112904) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 140748494667812) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080579607) (lf 12215222435) (lf 2080579607) (lf 2080579607)) (node (lf 12953575607) (lf 900814494748966952) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 17181179987) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106334)) (node (node (lf 123708011454609) (lf 1135012667535679552) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874309) (lf 918844286689706056) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1044923083607834632) (lf 16443613413) (lf 16443613413)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 954873085252239432) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99135164195684672269221896) (lf 1144024268058640456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 3391835) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 7527136352371890192400) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1008916279908368456) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8781587005880947834894) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 9298086838244058185752) (lf 16308936883) (lf 16308936883)) (node (lf 974937) (lf 950352988990685192) (lf 974937) (lf 974937)) (node (lf 139104664461493) (lf 140748628885542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671562903) (lf 107215270019136) (lf 10671562903) (lf 10671562903)) (node (lf 106115691372703) (lf 1080958479844114472) (lf 106115691372703) (lf 106115691372703)) (node (lf 1135030266232471756) (lf 122606552809508) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17249067261))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 1080987068958376032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249731208) (lf 1135030262943416416) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145191) (lf 1153035862943596552) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 11611185293) (lf 7822131139562495524888) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418129) (lf 1144030865799495764) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943823) (lf 882786895388934164) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817679) (lf 100065759223832) (lf 114909770817679) (lf 114909770817679)) (node (lf 3557072917) (lf 918828892587393054) (lf 3557072917) (lf 3557072917)) (node (lf 2023575) (lf 1062965519932293132) (lf 2023575) (lf 2023575)) (lf 17249001717)) (node (node (lf 10330573028832560971784) (lf 878307492533633076) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 7527136365566029725736) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709890896033) (lf 1071972721200316458) (lf 123709890896033) (lf 123709890896033)) (lf 17248821441))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368157466630) (lf 7084261372214724771856) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388872717) (lf 7600923348458071916596) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1098966279404814348) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 3539313) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040419495) (lf 1144008873553674264) (lf 16040419495) (lf 16040419495)) (node (lf 132505178579145) (lf 9298077853035035983936) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 936842191719497770) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403094675) (lf 810737553727979550) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 927841589400289310) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 116008409301012) (lf 1810643) (lf 1810643)) (lf 2072827)) (node (node (lf 1302683) (lf 113262785380430) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 100067639132212) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 140751649931332) (lf 1925349) (lf 1925349)) (lf 3293449))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 1144008873016803344) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 8855392017465150701620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 1153049057351761932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953428137) (lf 1080963976328511512) (lf 12953428137) (lf 12953428137)) (node (lf 679955) (lf 9298113886230101524552) (lf 679955) (lf 679955)) (node (lf 68727329300565) (lf 1098992669026058320) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99516071190661) (lf 107214598897704) (lf 99516071190661) (lf 99516071190661)) (node (lf 137450900242586) (lf 9298077834343338311710) (lf 137450900242586) (lf 137450900242586)) (node (lf 6510321749) (lf 122608701145156) (lf 6510321749) (lf 6510321749)) (lf 1153060609204256988)) (node (node (lf 8191210140627843072142) (lf 918841539252813888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 131953610555504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1152999579059339272) (lf 7047258149) (lf 7047258149)) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 954875284275494988) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 1080976072298594380) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7674611221371986198536) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130965958639626) (lf 8855301925681393827856) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523155985) (lf 954875283403079756) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 738678309751390228) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361882121) (lf 1080971122617221136) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 9298167903037351002136) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 1004417075240370184) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 936853181466918968) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 123156846370912) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 7084360464600666636328) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 1044957720103157796) (lf 778271) (lf 778271)) (lf 17249067233))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1135039060579942512) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214667) (lf 1144052855360962684) (lf 5302214667) (lf 5302214667)) (node (lf 15638241481) (lf 720654015100207116) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 7822176175558769311768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 1135039059707527280) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 1153029266679037972) (lf 17114718415) (lf 17114718415))) (node (node (lf 114908697043081) (lf 900827138058944536) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 1080958479173025822) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 116009215311886) (lf 5973385241) (lf 5973385241)) (lf 140753999134952)) (node (node (lf 88520954912905) (lf 1008905283517022260) (lf 88520954912905) (lf 88520954912905)) (node (lf 17248559265) (lf 8855301938875533361192) (lf 17248559265) (lf 17248559265)) (node (lf 1013431976714698912) (lf 116012436029496) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 7084306408210998558736) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344237589254090412032012) (lf 9298023803242437673012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 1153012773467504652) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583311) (lf 7527082313574408159256) (lf 16040583311) (lf 16040583311)) (node (lf 132505178579089) (lf 9298086860234290741312) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248952557) (lf 129753110380600) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 1135007172259708958) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 140752454844436) (lf 1827027) (lf 1827027)) (lf 2056435)) (node (node (lf 221197) (lf 131953610063907) (lf 221197) (lf 221197)) (node (lf 117111747322053) (lf 927840490828185652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1071979320820219984) (lf 1925351) (lf 1925351)) (lf 3244303))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940888539839889416) (lf 8264952072126085890064) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8707854109071898083468) (lf 9298167918430513791028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 720657313769357326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956871) (lf 878285499884830736) (lf 9731956871) (lf 9731956871)) (node (lf 12953395345) (lf 7527136356769936703512) (lf 12953395345) (lf 12953395345)) (node (lf 1728659) (lf 8855392031758801862734) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 1099008062188847212) (lf 16980549875) (lf 16980549875))) (node (node (lf 810731505810817156) (lf 1008913530189774888) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1024065) (lf 9371900839435329765406) (lf 1024065) (lf 1024065)) (node (lf 6241820749) (lf 127558315409512) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902398014)) (node (node (lf 123705863954585) (lf 954870336271843392) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893181639) (lf 918839888643194944) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549)) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1080977171810222158) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7674701293364533772296) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 9298086833846011674640) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 1144026467752984652) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 936836693356052500) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023080250851336) (lf 878294296514854936) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3557187605) (lf 6641584558137745408030) (lf 3557187605) (lf 3557187605)) (node (lf 1728711) (lf 950340894631034892) (lf 1728711) (lf 1728711)) (node (lf 2089207) (lf 1153035866970128452) (lf 2089207) (lf 2089207))) (node (node (lf 6715326495144419672198) (lf 138551552737404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564831) (lf 864791195288076328) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 122606687027238) (lf 1826975) (lf 1826975)) (lf 17249050865))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 6641512492847125954576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 927841590876684340) (lf 15772278987) (lf 15772278987)) (node (lf 16175145129) (lf 7674512144379207122956) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 1958059) (lf 864785696656195608) (lf 1958059) (lf 1958059)) (node (lf 114912858316945) (lf 8265042170506912530496) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 1153052356423565332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715081) (lf 1008913529116033048) (lf 10805715081) (lf 10805715081)) (node (lf 99517749035156) (lf 7084360459103108497438) (lf 99517749035156) (lf 99517749035156)) (node (lf 761931) (lf 122605076414478) (lf 761931) (lf 761931)) (lf 17181868264)) (node (node (lf 87971199107208) (lf 1135014320561684532) (lf 87971199107208) (lf 87971199107208)) (node (lf 1614019) (lf 7822347321140702724136) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 17181696056) (lf 843877) (lf 843877)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 100067102031888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 9371846808334429126708) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 7674701295563557027852) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417361) (lf 8855247886883911794712) (lf 1417361) (lf 1417361)) (node (lf 132506252353681) (lf 9371900858127027437632) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952529) (lf 140750240350270) (lf 17248952529) (lf 17248952529))) (node (node (lf 3556974613) (lf 927848736225869854) (lf 3556974613) (lf 3556974613)) (node (lf 1405158271937314840) (lf 7600923336363444011038) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 122606687879206) (lf 1728715) (lf 1728715)) (lf 8389566573)) (node (node (lf 10551960965571011592206) (lf 138550679928867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 1135006073687605300) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 140753327775852) (lf 1990851) (lf 1990851)) (lf 3457297))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 864791193677463568) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 900825490804768832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1062937482520002574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 878300893047848976) (lf 10671480971) (lf 10671480971)) (node (lf 1080969475229286544) (lf 8855301930079440338968) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 102762089264516544363790356) (lf 9372081013107238862932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 1153012775078117412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087250813060) (lf 98967590559796) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956063) (lf 810742502201393192) (lf 69823350956063) (lf 69823350956063)) (node (lf 761933) (lf 130856850292846) (lf 761933) (lf 761933)) (lf 141304358985967)) (node (node (lf 106113677861009) (lf 1080971125838446656) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893165191) (lf 1080969475228827712) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 87970057486344) (lf 16443580645) (lf 16443580645)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 1204363) (lf 1204363)) (node (lf 10773132748219717271556) (lf 1008922877850550356) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044949476249747652) (lf 1080980470345105492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273269289) (lf 8560226073697495678984) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7379454317793767399556) (lf 3195235) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234445) (lf 774706007527112728) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 1144027567264612430) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 140748226986004) (lf 17114734831) (lf 17114734831))) (node (node (lf 88520417992841) (lf 810731500307120152) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639445) (lf 810742501530304542) (lf 3825639445) (lf 3825639445)) (node (lf 2023647) (lf 122604942196748) (lf 2023647) (lf 2023647)) (node (lf 16577880247) (lf 1153052360450097232) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428896601853558792) (lf 100067639058484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325175) (lf 1080963977402253352) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 116009885696042) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224686273))) (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (node (lf 1324080283297005574) (lf 9297843639466133225488) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1679437) (lf 1135007173736103988) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 882793497290637324) (lf 1925227) (lf 1925227))) (node (node (lf 1140957195) (lf 3441009) (lf 1140957195) (lf 1140957195)) (node (lf 1564815) (lf 954857689203769368) (lf 1564815) (lf 1564815)) (node (lf 132506252353743) (lf 7600977398250670227520) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792527921232) (lf 936839992696242214) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7674566190327676371080) (lf 1144021517937393688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 9297969747952281223198) (lf 100617327796375) (lf 100617327796375)) (node (lf 614427) (lf 122606285127700) (lf 614427) (lf 614427)) (lf 8523833451)) (node (node (lf 221203) (lf 107215270101056) (lf 221203) (lf 221203)) (node (lf 46734412161093) (lf 9371900844932887904296) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 140752455188542) (lf 942183) (lf 942183)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 954857688666898448) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 9371864822732938641460) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 8707800028486463782924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 17043571204103) (lf 3359103) (lf 17043571204103) (lf 17043571204103)) (node (lf 1974441) (lf 918834389742878744) (lf 1974441) (lf 1974441)) (node (lf 8855446076609906966672) (lf 9372081002112122585152) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846315699) (lf 140750643003460) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704687637) (lf 1080971123556745246) (lf 5704687637) (lf 5704687637)) (node (lf 104465551409306) (lf 9298023791147809767454) (lf 104465551409306) (lf 104465551409306)) (node (lf 1663131) (lf 14161281080) (lf 1663131) (lf 1663131)) (lf 1153060609606975724)) (node (node (lf 105014166282383) (lf 139651064447102) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172896167502018) (lf 112162401255500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069)) (lf 3375385))) (node (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637749925) (lf 1080963975791640592) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 1008911881861857344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 9002749776382260445198) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124955783) (lf 107214598701072) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282405043) (lf 9298059816646293913624) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 116009215262728) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547861) (lf 8560145024297365651492) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910023) (lf 13087719596) (lf 1677910023) (lf 1677910023)) (node (lf 1581247) (lf 918828893258481704) (lf 1581247) (lf 1581247)) (node (lf 16980386013) (lf 17181597856) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 864779649745617040) (lf 1135014321366990912) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120437257) (lf 954873083708735560) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1062937482117349384) (lf 15906676933) (lf 15906676933)) (lf 3522847))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 1008911880453030032) (lf 1080973874818842696) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135754527523827993837576) (lf 927853684967718988) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9003074085041038983332) (lf 1153011673687425032) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 3440987) (lf 92919001325701) (lf 92919001325701)) (node (lf 163830118498314) (lf 7600923328666862616592) (lf 163830118498314) (lf 163830118498314)) (node (lf 44535523156041) (lf 1080973873946427464) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 1153035863346249742) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9346855575561) (lf 927848735286345744) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 8855392002071987912728) (lf 12282388627) (lf 12282388627)) (node (lf 729111) (lf 122604673761288) (lf 729111) (lf 729111)) (node (lf 139104664330421) (lf 8781587019075087368230) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893319) (lf 109964250415176) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117047) (lf 1135001675372658728) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 1004407181514620964) (lf 794719) (lf 794719)) (lf 141304359002337))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1135030262339436640) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 1144037462198173792) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1153049057083326472) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885804043) (lf 3260777) (lf 2885804043) (lf 2885804043)) (node (lf 15906218149) (lf 9297870665461944008728) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192777) (lf 1080987068085960800) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 140747420925972) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940559) (lf 107214598766616) (lf 14026940559) (lf 14026940559)) (node (lf 7852171301) (lf 927836091842150430) (lf 7852171301) (lf 7852171301)) (node (lf 1108007568218308758) (lf 1098994316951322636) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16577896681)) (node (node (lf 88520954929301) (lf 918841538447507508) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575585) (lf 7600923341861002149928) (lf 12953575585) (lf 12953575585)) (node (lf 141302345474209) (lf 1098994318964588586) (lf 141302345474209) (lf 141302345474209)) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 12282306727) (lf 9297870661063897497616) (lf 12282306727) (lf 12282306727)) (node (lf 59928820162573) (lf 7822284277342989189172) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 140748226920460) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 3178869) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040419471) (lf 819754098428903448) (lf 16040419471) (lf 16040419471)) (node (lf 114912724066449) (lf 9371864829330008408128) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057856721) (lf 140748898172970) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 954863187164561438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 122605479067668) (lf 1810635) (lf 1810635)) (lf 17114816755)) (node (node (lf 1269907) (lf 116561320263764) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 864790096044884020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1044951125986181200) (lf 1990885) (lf 1990885)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3440973) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 819754097892032528) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 9298113875234985246772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1153051256375050252) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953428113) (lf 1135007171857055768) (lf 12953428113) (lf 12953428113)) (node (lf 1745107) (lf 8265096220299510841420) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 140751448309840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 864783498371137576) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372394033306) (lf 7822347315643144585246) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321741) (lf 116012436684880) (lf 6510321741) (lf 6510321741)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 927847087293972544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 138550680322172) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 720657313366704136) (lf 7852630117) (lf 7852630117)) (lf 3522841)))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 1080976073842098252) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1135019267827138636) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 7674647250169005228040) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130965958639626) (lf 9298023783451228373008) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750412361) (lf 1008918478931624012) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 87970862792724) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1224988445433233416) (lf 1135014318145765392) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825639475) (lf 9298239960631389061144) (lf 3825639475) (lf 3825639475)) (node (lf 581655) (lf 1044957718224109576) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 1071971067906097208) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 123158389948512) (lf 10671546503) (lf 10671546503)) (node (lf 1564855) (lf 7600869298665473605672) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 1071972720797663268) (lf 1843423) (lf 1843423)) (lf 17249067201))) (node (node (node (lf 1409392645) (lf 3326265) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 1144046259834699888) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 864791196093382708) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 1152999579327774732) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 1400999) (lf 9297915701458217795608) (lf 1400999) (lf 1400999)) (node (lf 114912858317001) (lf 1144046258962284656) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017742) (lf 8707800032884510294036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715085) (lf 918841536568459288) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573477) (lf 1135001674701570078) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 122606285078542) (lf 6510288969) (lf 6510288969)) (lf 17181884660)) (node (node (lf 720660063086346376) (lf 1008913530995081268) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140750441922720) (lf 9298023796645367906344) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564941984) (lf 122609505796152) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 7822176171160722800656) (lf 12282290311) (lf 12282290311)) (node (lf 100344827885064449117683724) (lf 9371810779537410097204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 855760899175546892) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176328683662) (lf 7600869289869380583448) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353737) (lf 8265096213702441074752) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177937) (lf 134151156957240) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677893651) (lf 878307491057238046) (lf 1677893651) (lf 1677893651)) (node (lf 31339638497305) (lf 1144014371514466334) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 116009483894820) (lf 1827019) (lf 1827019)) (lf 2056427)) (node (node (lf 172045) (lf 131953610481776) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 954862088592457780) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 140751650029648) (lf 1892547) (lf 1892547)) (lf 3375377))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 13745036271621) (lf 13745036271621)) (node (lf 10920940896786378440712) (lf 8855247882485865283600) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 9371954894725486215220) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 8781316789903305113614) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671497359) (lf 878288798419763216) (lf 10671497359) (lf 10671497359)) (node (lf 16174817449) (lf 7600923333064909127704) (lf 16174817449) (lf 16174817449)) (node (lf 1744981) (lf 9298113889528636407886) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 140753327358060) (lf 16443662549) (lf 16443662549))) (node (node (lf 954846693886673028) (lf 1080971124227833896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1024053) (lf 9298167906335885885470) (lf 1024053) (lf 1024053)) (node (lf 8389369941) (lf 129756533358700) (lf 8389369941) (lf 8389369941)) (lf 14093884496544365527102)) (node (node (lf 106113677910161) (lf 1008911880586788928) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503794375) (lf 927847087897952320) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 8781316786604770230280) (lf 7852564517) (lf 7852564517)) (lf 3473693)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 1135020367338766414) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 8560145008904202862600) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400971) (lf 9298113855443775946768) (lf 1400971) (lf 1400971)) (node (lf 53331750412305) (lf 1008919578443251790) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 1062937482922655764) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023080250834952) (lf 94568939978776) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 7852171315) (lf 819747501761691678) (lf 7852171315) (lf 7852171315)) (node (lf 2023635) (lf 116009215295500) (lf 2023635) (lf 2023635)) (node (lf 2023655) (lf 1153051260133146692) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 139649520787582) (lf 1253401) (lf 1253401)) (node (lf 2089151) (lf 927841590071377960) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 1044957720237375526) (lf 1843297) (lf 1843297)) (lf 17249050849))) (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 819738704729014288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 954863188640956468) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 1153002877862707212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 1564839) (lf 900814493675225112) (lf 1564839) (lf 1564839)) (node (lf 123709085573321) (lf 8855337980866691924032) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 90170691354660) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817673) (lf 1080971123154092056) (lf 114909770817673) (lf 114909770817673)) (node (lf 134152566751396) (lf 7822230222052832739358) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007709) (lf 1004407180038225934) (lf 1007709) (lf 1007709)) (lf 2056315)) (node (node (lf 87971199090824) (lf 1144013272338382900) (lf 87971199090824) (lf 87971199090824)) (node (lf 1630403) (lf 9298086847040151207976) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 950373883335802942) (lf 876645) (lf 876645)) (lf 3293443))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 864785696119324688) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 7822338320538517733428) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1153025967607234572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1974445) (lf 9297969744653746339864) (lf 1974445) (lf 1974445)) (node (lf 8855446076609906966728) (lf 8855446067257749012544) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818464107210014928) (lf 936856485370658884) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5704458261) (lf 954870333990141982) (lf 5704458261) (lf 5704458261)) (node (lf 12819259563) (lf 7822284265248361283614) (lf 12819259563) (lf 12819259563)) (node (lf 2056403) (lf 116009886548010) (lf 2056403) (lf 2056403)) (lf 14020088513050675347548)) (node (node (lf 10551960982613777399830) (lf 138550680248444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 1144013272942362676) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 140753462091886) (lf 1990819) (lf 1990819)) (lf 3490065))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749927) (lf 927841588460765200) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929432590) (lf 918839889314283584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 1071944681774759950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955787) (lf 100065222090768) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378130076700524562) (lf 9298023787849274884120) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 102762974726248130400632852) (lf 9372081019704308629600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 1153019372147982372) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 107214464712756) (lf 1237015) (lf 1237015)) (node (lf 174826644299806) (lf 100067102228520) (lf 174826644299806) (lf 174826644299806)) (node (lf 1024093) (lf 134154579869812) (lf 1024093) (lf 1024093)) (lf 141304358953199)) (node (node (lf 123705863905425) (lf 1135012667535654947) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 1135012670757371968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 882793497022201864) (lf 15638241477) (lf 15638241477)) (lf 3440927)))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 10773348927599102173218) (lf 1080980471888609364) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 936859236700815496) (lf 1135023665873649748) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129453998121) (lf 8707800026287440527368) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 15906218155) (lf 6641539518842936737816) (lf 15906218155) (lf 15906218155)) (node (lf 44535388905489) (lf 1008922876978135124) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194319) (lf 7674584206371291693076) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 878300893584719896) (lf 9731956873) (lf 9731956873)) (node (lf 7852204085) (lf 100067102146590) (lf 7852204085) (lf 7852204085)) (node (lf 1826967) (lf 1004407179904008204) (lf 1826967) (lf 1826967)) (node (lf 17114783975) (lf 1153052362329145452) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573011789929414664) (lf 100067638272052) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 1135007172930797608) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 950367284923760682) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224555201))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368224616482) (lf 774706006990241808) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551710789) (lf 1144014372990861364) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 936836692819181580) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140957189) (lf 3457393) (lf 1140957189) (lf 1140957189)) (node (lf 1958079) (lf 1008900884732313624) (lf 1958079) (lf 1958079)) (node (lf 123709085573265) (lf 7822338327135587500096) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 140748629737510) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 878294296917508126) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 864791194616987678) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007643) (lf 950349691261059092) (lf 1007643) (lf 1007643)) (lf 17114833147)) (node (node (lf 221195) (lf 109964250497096) (lf 221195) (lf 221195)) (node (lf 55530505183301) (lf 9298167911833444024360) (lf 55530505183301) (lf 55530505183301)) (node (lf 942187) (lf 950373883738456132) (lf 942187) (lf 942187)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 1008900884195442704) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 7822347327737772490804) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 8781587004781436207116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 1581201) (lf 927841588997636120) (lf 1581201) (lf 1581201)) (node (lf 8855446076609906933904) (lf 7600977402648716738632) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056519836713138) (lf 1044949473497514064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 1134996726899245086) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705614506) (lf 9371810767442782191646) (lf 137451705614506) (lf 137451705614506)) (node (lf 2056347) (lf 14966587448) (lf 2056347) (lf 2056347)) (lf 1153060609606975708)) (node (node (lf 8191075032088930599054) (lf 900825489529700416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 113261912883278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1152998479547695112) (lf 7315726437) (lf 7315726437)) (lf 3408153))) (node (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 1135007171320184848) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 1080969475899916352) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 936826793187803150) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 13892706439) (lf 13892706439)) (node (lf 100617462112403) (lf 7822338305145354944536) (lf 100617462112403) (lf 100617462112403)) (node (lf 1098999269653364884) (lf 122606285029384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 9002947946860493013028) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563219) (lf 105564659515427) (lf 2080563219) (lf 2080563219)) (node (lf 12953575583) (lf 927836092513239080) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 17181696160) (lf 14832804045) (lf 14832804045)) (lf 9445881521099197104318)) (node (node (lf 1008894837821472912) (lf 1144019869408149568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259970569) (lf 1008916279237279816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1098966279136378888) (lf 15906676901) (lf 15906676901)) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 954875282731991116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 3473755) (lf 110511187370117) (lf 110511187370117)) (node (lf 163834346430498) (lf 7822284257551779889168) (lf 163834346430498) (lf 163834346430498)) (node (lf 53331750412365) (lf 1135017069474971720) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574823) (lf 1153051256509267982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361898509) (lf 954852740864573456) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 9298113859841822457880) (lf 16308953267) (lf 16308953267)) (node (lf 974931) (lf 1004407179635572744) (lf 974931) (lf 974931)) (node (lf 134705544077493) (lf 1153029268155433002) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282175639) (lf 112163273670732) (lf 12282175639) (lf 12282175639)) (node (lf 12953575583) (lf 1144008874627416104) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 950373881590972452) (lf 778319) (lf 778319)) (lf 141304359002305))) (node (node (node (lf 872488965) (lf 3211577) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 1135030264486920288) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302231115) (lf 1135039059036438640) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 1153051256106614792) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 15906218125) (lf 774711505085333528) (lf 15906218125) (lf 15906218125)) (node (lf 53331750363153) (lf 1135030263614505056) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 1153025968144105492) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520417976457) (lf 864780748853870616) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852171285) (lf 954857689606422558) (lf 7852171285) (lf 7852171285)) (node (lf 6510288981) (lf 140746884276236) (lf 6510288981) (lf 6510288981)) (lf 17249001705)) (node (node (lf 84122774184073) (lf 927848737702264884) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559295) (lf 7822284270745919422504) (lf 17248559295) (lf 17248559295)) (node (lf 141302345375905) (lf 116011227922488) (lf 141302345375905) (lf 141302345375905)) (lf 9482770506746634698944))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 774711504548462608) (lf 11342766215) (lf 11342766215)) (node (lf 59928551661581) (lf 8265006135112823734324) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7674584201973245181964) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 3195253) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583335) (lf 7084360455804573614104) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353741) (lf 8265069192104676802624) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 104464342564920) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 100066498166814) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1008906382693105694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1062965520469164052) (lf 2056413) (lf 2056413)) (lf 17114816747)) (node (node (lf 1269899) (lf 123157517459552) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 900818893063913524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1044957723055947856) (lf 1876163) (lf 1876163)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 7084360451406527102992) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 9371900851529957670964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 1153052355886694412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956875) (lf 13087719459) (lf 9731956875) (lf 9731956875)) (node (lf 16174817453) (lf 1144014371111813144) (lf 16174817453) (lf 16174817453)) (node (lf 1728707) (lf 9298113888429124780108) (lf 1728707) (lf 1728707)) (node (lf 13724936101522781798452) (lf 1062977066146562152) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117110136316053) (lf 878307491728326696) (lf 117110136316053) (lf 117110136316053)) (node (lf 532533) (lf 8855392005370522796062) (lf 532533) (lf 532533)) (node (lf 8389402717) (lf 122609506451536) (lf 8389402717) (lf 8389402717)) (lf 69826975227967)) (node (node (lf 88521357598865) (lf 927848738507571264) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302198343) (lf 139650191949950) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 666607515399782408) (lf 7315693637) (lf 7315693637)) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 1144026467081896012) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 936823494652919816) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417387) (lf 9371810759746200797200) (lf 1417387) (lf 1417387)) (node (lf 62127843434569) (lf 1080976072969683020) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 855771900063236116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389073414974177288) (lf 1144021517400522768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579237) (lf 9372080980121890029592) (lf 31339638579237) (lf 31339638579237)) (node (lf 974871) (lf 1071972718918615048) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 1098992666072973368) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 131954482970736) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 7822230227550390878248) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 140752454975524) (lf 1827023) (lf 1827023)) (lf 141304358904033))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1144052856904466556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 900819993112412212) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 720657313635139596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 1564843) (lf 810742501127651352) (lf 1564843) (lf 1564843)) (node (lf 123709085573325) (lf 1144052856032051324) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 8781587009179482718228) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 927848735823216664) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573461) (lf 1144008873956327454) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288921) (lf 1004392886386851854) (lf 6510288921) (lf 6510288921)) (lf 16510779624)) (node (node (lf 87971199107220) (lf 1080971125033140276) (lf 87971199107220) (lf 87971199107220)) (node (lf 1597507) (lf 9371810772940340330536) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 127558314950712) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 15503646887) (lf 9297915697060171284496) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 7822320306140008218676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 936825693676175372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1417385) (lf 7822230218754297856024) (lf 1417385) (lf 1417385)) (node (lf 123709085524113) (lf 8855392024062220468288) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952553) (lf 17181179960) (lf 17248952553) (lf 17248952553))) (node (node (lf 5704425491) (lf 900827138461597726) (lf 5704425491) (lf 5704425491)) (node (lf 35737953443865) (lf 7379562407478526738462) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 122606553661476) (lf 2056415) (lf 2056415)) (lf 2072701)) (node (node (lf 1279072873453092876) (lf 131953610063939) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 112713432342661) (lf 1008905284121002036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 140753059438696) (lf 1990891) (lf 1990891)) (lf 3408145))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766245) (lf 9297969740255699828752) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 9298239976024551850036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 1153002877996924942) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 878294295977984016) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174620817) (lf 7822284261949826400280) (lf 16174620817) (lf 16174620817)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 140753461575790) (lf 16443662517) (lf 16443662517))) (node (node (lf 954862087250813074) (lf 1135014319756378152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 173731159212084) (lf 9298239963929923944478) (lf 173731159212084) (lf 173731159212084)) (node (lf 761941) (lf 129757338665068) (lf 761941) (lf 761941)) (lf 14093884494345342271550)) (node (node (lf 123705863954577) (lf 1008913531800387648) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512007) (lf 954868685662224448) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 1153002877594271752) (lf 6778560549) (lf 6778560549)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1135020368882270286) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1144027566593523790) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3539297) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1925291) (lf 9298239956233342550032) (lf 1925291) (lf 1925291)) (node (lf 62127843434513) (lf 1080977172481310798) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1071944682177413140) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 107213927677976) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 7084306415907579953182) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728663) (lf 122606285062156) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 8707908152260916215888) (lf 2023607) (lf 2023607))) (node (node (lf 31337759301641) (lf 139651064365182) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325151) (lf 954863187835650088) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 140752454991910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249050817))) (node (node (node (lf 4630814725) (lf 3162431) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7084234350616960499728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772246155) (lf 1008906384169500724) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 765699906978791436) (lf 15638012073) (lf 15638012073))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1368207) (lf 918828892184739864) (lf 1368207) (lf 1368207)) (node (lf 132505178595529) (lf 9298059838636526469184) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171728) (lf 936838893184614436) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14026940553) (lf 1134996726496591896) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751380) (lf 8264952079822667284510) (lf 134152566751380) (lf 134152566751380)) (node (lf 761883) (lf 140752454795278) (lf 761883) (lf 761883)) (lf 8523849851)) (node (node (lf 1269787) (lf 1144021519816441908) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 8855392010868080934952) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1004417078864248894) (lf 942181) (lf 942181)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 900814493138354192) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 8855355988668131672116) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749317144652) (lf 7674728317161321299980) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1581225) (lf 9371756720948718764056) (lf 1581225) (lf 1581225)) (node (lf 8265082710607389065360) (lf 9298167925027583557696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852679219) (lf 1062957274937262148) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 1008895937332641822) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259547) (lf 8265006123018195828766) (lf 12819259547) (lf 12819259547)) (node (lf 1728667) (lf 122606956314666) (lf 1728667) (lf 1728667)) (lf 141304224719085)) (node (node (lf 10551960982613777399822) (lf 138550679928899) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 105565331488832) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 720652915320127496) (lf 1597603) (lf 1597603)) (lf 3522833))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 954863186225037328) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 927847088569040960) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 140748226936846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13892706443) (lf 100066498052112) (lf 13892706443) (lf 13892706443)) (node (lf 1378164161628233762) (lf 9371810764144247308312) (lf 1378164161628233762) (lf 1378164161628233762)) (node (lf 134704470204565) (lf 9372081028500401651824) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 936838887815708708) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910035) (lf 12215222307) (lf 1677910035) (lf 1677910035)) (node (lf 174830805057599) (lf 864785697729937448) (lf 174830805057599) (lf 174830805057599)) (node (lf 15101305045) (lf 134155385176180) (lf 15101305045) (lf 15101305045)) (lf 141304358887615)) (node (node (lf 123708011454617) (lf 1135012670153392192) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 1144019870012129344) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 936836692550746120) (lf 15638241445) (lf 15638241445)) (lf 3473695)))) (node (node (node (node (lf 1335443) (lf 3195187) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1135023667417153620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044945627757707400) (lf 1144030865128407124) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040680) (lf 8781587002582412951560) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 819742003800817688) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1080980471016194132) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 1153011674492731412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059465) (lf 100065758961688) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 864785697058848798) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023623) (lf 950367282910494732) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 1153055660864077932) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560988180) (lf 107214598996020) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 1144014372185554984) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1044951123436044330) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17248952545))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 6641539514444890226704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 42336231399437) (lf 7379562419573154644020) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 1062937482385784844) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167521805) (lf 3482023) (lf 5167521805) (lf 5167521805)) (node (lf 1958031) (lf 1080958478770372632) (lf 1958031) (lf 1958031)) (node (lf 132505178595473) (lf 8265060184905422045248) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 855777398426681386) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82814444134824463330082835) (lf 94568940027934) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 900819991636017182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 1004392886789505044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980599027)) (node (node (lf 10671579283) (lf 112162400469027) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 9298239969427482083368) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 1062965523690389572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3539273) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 1080958478233501712) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 9298086853637220974644) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 9002947933666353479692) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789794827) (lf 3408255) (lf 43432789794827) (lf 43432789794827)) (node (lf 1974465) (lf 954863186761908248) (lf 1974465) (lf 1974465)) (node (lf 8855446076609772716176) (lf 8265060189303468556360) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 1062963872007028816) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 117108257235091) (lf 117108257235091)) (node (lf 137451705614490) (lf 9298059819944828796958) (lf 137451705614490) (lf 137451705614490)) (node (lf 9224371956932425629850) (lf 122608298491966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1153060609606910172)) (node (node (lf 8191210140627843104918) (lf 900827140743299136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 116560447766612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 720654014831771656) (lf 7852597349) (lf 7852597349)) (lf 3424537))) (node (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637749897) (lf 1144014370574942224) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 1135012671428460608) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 1153029266276384782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13892837519) (lf 878307490117713936) (lf 13892837519) (lf 13892837519)) (node (lf 133602945179827) (lf 9298077831044803428376) (lf 133602945179827) (lf 133602945179827)) (node (lf 1098995421161226388) (lf 1004392885984198664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443416757) (lf 1153052357497307172) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563207) (lf 105564660326464) (lf 2080563207) (lf 2080563207)) (node (lf 17114341567) (lf 954857690277511208) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1004393987374891044) (lf 16980353237) (lf 16980353237)) (lf 9445881518900173848766)) (node (node (lf 1008911880453079192) (lf 1144021520621748288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874249) (lf 1080973873275338824) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 140748226887688) (lf 16443547845) (lf 16443547845)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p34887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc05c82111f76386c30885b71c1a018c18585db043e0cec70b88ab1c3a197c70b82550db21b1c2f883b10c720fdc20e83c7076a13b4798870891570ec40038e030ffa00bc10f82551156212431f88b3088e3e7435783c51c420fdc684c5f30c710cee003833b05551c9602484f702e10cee3088211000e380c19d865f864a388219dc5f507660c2c0038e030db20cea2edc30b000e380c2ed85e90bda17bc70e8e211c2e1b641d9833b9e621c2427b8f8480c7184410880071c06081c6848d0b0446086c2ed85e90bda17bc12a8e1d1c42385c36c83b30bb2197c31c87251ef20cec03182528b6f1ff40038e03005e081c7ca82230b6e0bda7ddc7fd000e380c01785e3043e3ee61318e0e9edb01247b64fb78c8619ea7dac1c7038a008a7d9c37b06b53ec600282888f8f23443e34faf8b021d727d6c20b05093eae3208e1e8f531ea40044fa9838a0d7a7d3c209047a08ec30480551c3e0b146f04fa5919622ba7d1c3b308bf117c1f1481d88b6114c2af47bb919e20723b1c7bb0fc91d6e3ad85470ec5018603085249f230ecc1f1406580ca1492464c60b0c71213e42788b5119122ce31f820b0142111c7c886568f731ee44594fa1919e201a7cfc20f0096180c11a4f9d8bca0ec4018844707921b9432c4f95861a383a7c9c7b110153dbe31f8286905719e4322c6450c8e157a3d9ce1b0e52388a235c1910689001e70780071bd60c6c23547ab9012234440b446b905611ac1058f6e88d7001c6f58f95105609bc7c78e171f26388427785eb041e11ac006809d046617f470e82ad1c1618fc14688150f5623143a986e888d7001c7ca882b04de3e3c70b8f931c42083c2358043046617f470e8deb09de17ac01a83b10ea61ba446487b3109e0f246fb843b025a033a235c00708d53e4e415826f000e37ac7ca820f0c023e4a7b7c2ad1c1520ae0038deb1ede20ac71086011c0e08240038deb1f2a083c119823704aa09ec1968e1b1c1a181c09e82f5103e1eb4404823c9f370b6c16f8b76914b0ecc025860307bd22861d9804b0c060f82415ce070412001c6f58f9b04aa09ec70d85df0c0e20ac27684ef1c2e0ecc025860307c20fdc3108f9d114120ae7038f9b04f6386c3038e0f0bbe095436f80071a12229470b83b30096180c415862107ee0f841ef88c78afa13f2415c5df105522967cd827b1c36181c70785df04aa3e7c357861f1057228c45287ad0f66231c41586e906d60d427cfc0071bd600d47cd827b1c36181c7ca825504123e741d885df1092228446283c90c3e1ba421d86550e9e3e8a7cdc0071bd63e547078f8f1c2e0ec42f5803509de3e6c70d860704be3e7c374874f1f42201c3d5884911420f2430f843b0d5e19547d1c67f1c393e86707825f0c0e082411e4f9f84be181c10488c51f3b1eac403823c9f37001c6f58f95041e17dc7c9c2331edf010c0e68dda88d73e4c6ed428b919e2052114c6490cf9001e7ca820f008e001c70e85fd046608dc12a826f04f60c2c19583311c0e386c7068e210412181c36b823d05ee02be40488d1103d001e003830b06560cc47068e210ea6083436b85e50dce23143d5881d05ed001e0038ddb008e3e541078237045e180c32882d9019a035400d80af02e215f4230400788d60a2c70580471f2a0c2c19583311c1a38843a9820d0dae17941148f8f04aa09bc13d8e071c361b9c46287ab100e20747b7800705f108a605c86511f2a083c70b8465088e08a4119827b17b63e5e38b872e84533e5470785f70452386c5bd825f055a381a145c0a1051611ae05c80471f2a383c10782370c06180470b8e21088e3e5a232c46b0a8a11927cbc6510ea60c745e98bc90b0211aa7cac20f0546376c7ca8f971c2e180c7cd82cf04693e6e1528e1d0546376c14c8e0b01423e4c145c30b0c7e082c19583311c1a38842f287530dae0a2c40a87ab118a1b9a7cbc2a31bb60a6470580a1054a387431f820b0bce111c7cb828b102a1eac4558659039a1d4c6f583311c413e66465884c9f2f0a8c6ed82a51c3a111c2f382991c163e54050863f0416083c16782350c0238843a986591f233e444554f95808e3e4e0e68dea9f231eac40a828a9f1f083c025860304653e364658800913b1ec444e85be8d0315dc2d5467f8cfe170c3404f8b8226075c7c4c7cd1f0f23743f84f85864637aa42dc8bf10b53e0e2c684cf0b553e062c68f7f89ca14927bec58d0f3e16b27bdc58d095e10b423d4f4f8b1e3d3a7bcc40b0a493dde1b18f758e9a1d2c2ec4f739e7207947b8c1c100453dbe30382409edb0ecc27b85ff07c51936326864b0abd3dae4468f6991ae21d27b3c56f09e6073c7b2c8771ec723343f54f618ad2073c2cc8f5f8fd2235c4464f5d884e112a7adc43509013d660b381b08a13143c284876a9eaf163c1f5842d095a11ea7aac7431ea70a3c1b04f518b1a12d47a7c3eb08fd3d361f58f4b8b1a12d423d4f498e921df27a3c58d098215e42d44f458e861d827a1c42d08c13d0616283609e7f068479ec7f111ba1f6a79dc76b06bb1fe444a88e286b70d742ae835a9e7306240df81e49e6f198433885d89e6b128c799c0bf02213cc633186730bb13cbe0e181de9e5b161429385630b353cae2b284a108953ca62c284ab0a5e167a793c52f0b2d3c9610582869e470514184421f840e087a790c041019d) (ReplayFast.packedGroup 6 0x3fb62fa8f149fd71e0c19d4fe98b220e7404dc69b0efd026604c800b01353f9e2bd875c9fcb14142cd4fe38d4217627e3c6190e61205640a8fc716ed3f8635086a70bb13f7e03884029fbb1bbc37e85d89faf1e2438985910dd61bd439e8fd6902b20543fc8b869fb70bec1ad4fd985f60d7a7ebc7790d1a1a4c2ec4e138b12384a7eac8dd1115201e2c488069fa7063c0ef4e138b36222c46e88078fe2236c4034b738b1a384a072c1c101ca077240ac81516ee3f4c5b986f90675203629584e110193f4e40a836716ed3f0e449889510853e9e2b18fc29c0f18c43984b7f86f60eb240ac81516fe2e043d183ad06f22dd25bfc8151f4e2dfc703814b02aa2a9c0d7818716e93f464458fcf91ba236a703cfa7102e2dfa40ac81516223e9c5bf86df0b12381c5c085270ade1384796888d11ae21d427a8b7502aa056c1bc8717154e2dcc7e6c1871e49381e0dc856f09c216340fc8e0703ee291c553852b02f213d443a887711ae23343f987dd0fd6074c0ce881f820a073a40bc56f09c21b7c40b48159f4e2dfc27086df103e3f1c5bb81f103d22e0455385630a4e055440a4fcb8e863f262c0866b0ebd3f1e1b58b850df23f161b38b729f631c5c0c78f2585f60d0240fc5931f4e2dfc36f8f251f622e1437c85b916e62e040ad881e9f87055c40f4fbb8386164c797835f0312063c1844fb19f62164c797818f16e93ee64458f2c9f630df41b58b769f570a5c2ec4fa78dee2e1437f8f9d86da2dca7c9c38f031e3cba7c2c52f0b35384e2bb8e129e4b15b42b18b851702388e2c685b89c3b235c46a4e138f4616b2707c0bf00e2375a706c67f1c1702fc32a8e3e9c0f1e8c2b784e10296055455381f70b5a06bc0da85b10af2148c034848316f61cc430c841916f214a41dd84f11c07102445ac8751157235c42b4823919a21da410c56f103f138440bc527102b13d47b58f2c901b13d40cf880b90ea235c3ee480783aa143c3b547ff872a1dea3fcc7490e2616443c6837f0ef51f8e43a88d70fe51ece0c381ae8c9b139437d864d0bb11a0637586f50bb1185644a87f88c270dc40ea45bd91ae1fa22dcc57b0f2a16b22dbc069022516d63f888dd107d16ce0c3871f0681117e0c18f2e86ab1634340433b86d62e1218bc57f09f90c3e38982f58dfe1cb2148c3e708050a1e2be83cb09f5090e21a8f4c847b1854309852481ab1d2438f877a815f0a442ec4063912a1f8a003c5f10cf9000e0318e0d0006388436b80071c060c5c10380af1c16035470382b7047a3784052828d1032232c41082f681ab02bc70580631c1a000c71086d7000e380c18b820705ee208c45a880d1036090c6f082bf1c3e190430480d48487029402a8f9d051902be0318e0d0006388436b80071c060c5c10382b1055a0acc6f08e071c3e015430482f7015e090a001c0071c060a1c00185e30f650a1e0038e03040e16e411e8e07050e387c15982bf1c16378402a82431012234440b85b6850f001c7018207047a381c2dc80631c1a190470582b11bc20154121880911a2207c2de831105ed08f615682b91f56382a001c003000e380c103823d1c3e0acc15c82bf1c16381c6f08055014a0a3440c88cb10160cec11d423d8b76018c70680071c06081c3048e07055a0adc7058de1014a0a3440c88cb10420bdc1878e0e800708f470e82870006387a143c0071c06081c15982b9057e382c7038de106aa015440c8f930485000e14388d10ffe207c0318e0d000e380c188820705ea000c1114355840e3dba143ce23050e1ca470d4287914608f470e86b1000e380c7dc861e847b117c0318e0d000e380c188820704461ff44678807102a0a1c2d98e0b1c0e0ac44558de081ab3ec4121406381aa018c70780071c060d5470583191f0a08f206ac0631c1e001c7018257056a381a068c0d1001a03522d9c2ad0b6e382a031c5b31c26018c70785b51c26018c70782fb0bb60e845e245db9c1e001c18c8e028b6b0e845eb45b39bee0eac71142858e261cba031ce0f000e380c103831900c6382c14e829b1c3a3e9c6ed40639c1e018c7dd8e0680c7383c0038e030632081c2d982631c360adc15a8de11c2602941d08285102a233c417806306de376c1538e1d0ea6388c3948e208b67383c0038e03063208f43fe88cf102a0ae42ed423f8c820a2211ec0071c06081c11e421d80aa081c2da823f0b6616e410e8f25051116d610388071012233c46887fd102e08742da82889f77001c7018257040e0c647dd88cf0ffa08f610e823d043617a4710845f1c3920ce45a88329f831cf43ae4289814a0a227dfc57709f93ef638b86370e5d3e9e2f4802f04461ff44678807000e380c1568e0704ae3e9a7ddc807102a00122dbc0071c06081c2db4f9d8b72090a792c28b0ff916de2db8f250509214644488509f2b3e843fe4f858ffa233c40a80071c06081c15e8fab050d3c960528e1f057e3782459c04102d522ae02a8242800b0a1c14285b9000a090a3d8c63f0cb11eb61f780228cbf0ec427783c68bb7387c2dbc6411e49117e2fc80071c06009401b8033005e385c6f58ddb076613dc22f423d840e17b4192821c80c702840038e03040e0a1440c87b11042018c70388170f5a20243fe80071c0600bc0038e03040e16dc10f85b3047916de0038e030677095c707406390921ff414180071c06)) (q (ReplayFast.packedGroup 6 0x40ae2c5902aa1931c1427e50c782f2067a862c36717a1184e2c58612a187071c218855e8c271c2c287861306811af635e875aa183298c05f8c0ea17f294c05f8bdaa17b164482950bb8bb20c0c36e50b989c2052c27a50b797d6034405f84a11c79424602382328d9b061c5eb40b3816615ec3668b1f0f2a42b484850b590b61f82859c0f11e9942c642387d68d9b16342dc81ef0e861b3417950af833640443e846cd8af61e542c685a90d9a1d7a434c8dd10d142b63a186f90eb942ae3a18fd8834701bc0398ab48337068c282819aa15307bc52a50a78f3241227ffc58d03d63ffa18bc4e5062d3fce2728ff2a14b02fc2458110850f139414348bd917e22f2851c5230e5942862c0866b0eb1427e38a86230e5542762b485850dee2fbc270852720aa3dac2cc509b8a4a1cac31883f4a0ab1b7c37b905517dd02ce84b80b2a1330bec2d950978e860e5483b508b8e860e5c83b507d87a213e283cc7030ec141de2c887830e261dea82cc19f0296054c0aa8bc520ee2fba059d079184a2cbc0598be708bf0e3c0c7908a81672fdc0c181c30b2615a42c28995132e1d0c1c9845f03ca0d7c1b081e701ae02cc53180f901fe305c24a859d112e211c3eb811306ce01a482c8bd4a0f341f483c8b1d071a0d9c58d909585f60cfa818c71705f61be419b833520621cba849c4e50dee15fc7f9507f8eb641fc39643178dee0c5a848c367163541e61c99079211f1d0c846c1c320f60d8283cc39317c21d0c0e1836106be08542c9800720f20d3c1a4897b15622f0c0c1845f0df20c040f281e709fa035c0598a5317be3cb444b88470fae03e407f802317ba058c24a90898b6e06c283cc5892112422c83c8ab0a117070c797c5931e5e40ce81981e4a0f305d428b90150296054c0aa8bc320f22f7a844c74303860d842c9818305620792843c36714a141661809058a10b14ac81e44fd89ca15fc27e50839e9e2f6283ed07d163d42060b181b1007a0ce283fc6670cb6403a83ec1c30e860e4c1b08bd720f71c5c832818f05820d1283cc6f9062d41de37c8fc4a0eb2fac839c7931f9141c61b38bd4a0df12dc7a7506d89ca13f279dc5891e7541ae0ce8573017e3d8e3ef8f63039d41a61ad82c30679419e0b48161004541962c9818f03860792831c5210a3e0d02830c57f0ec1417e05f81cea0bb10b42af505b86723e3c27f50598362058c0114fd18b0a159c39b8fd0a08b1fc446d81d50a7a1daa06ac3790b1a1e4406a433f86b60ab419ec33d0a460cfa79dcf3b03a91e1e38f85910f0e411282bc5470a920d7a82ac15b09e9414e1c880d48b6b07542da83a29fa715242a08fd2a0a302340d9407b810601ec011504f89c20eec278504d87763d72825c6a10e3b1c6438e85d89f873f0c1d150498b1a13342d44845908e2112823c8e110df22fc43750458e7a1dea821c07103414106382903f8afe1d7281ec155033d40ee0689039817e391280ec0bf1c7d3f463b58fd10b353d067a08ffaa0371e747cd4fab8b260e5c7974f9d8f0a3e6e2bd85ac89fb059c27e4b879eea2df25c2c2fb066d165e29684a50b2d2e0e274855e96fb0e341af8361060e3eaa588c6110c712056253833b80e2000a003c8150676001c5884b798af2131c2d44a478c5240742ec4007800e0cec1d58a46954f15541b040078b2a291c7ce800703fa0b7419d4007902a15a47ce8aa706760e7c0038b870b12164c7c2888b11ba236c39685230e162de45c287370ed61da41b881c303ca03fc5be86891f362e0a7c9c407170314340ce4b798a46164c1be81c30e8607945bac2b106c1291e19d8815148e2c465c087a32035291e7ce8aa71f262c440bc81b90676001c5c38589102a15a42978f851116224c44788dd112a23343f888c110b207540e9837101ae2dd438b83ad0f421e5c16e8b83170a291c25580dd16fa2de481bc6190e5d2dee038819c96f3163c35d86b90caa1a0c5bd8f57085a2de4240807107ca101a814c7a320521cb27c9c5931f262dd280ec65b0e821d627cec33b203a1e5c5c28b75030e409417d8f9ca017164c80550358a5a129c2cc50298a36148c805c37d1e5d0cee19d8b749f8b139418b4b778ad23e1219dd029067640745bb8fc5201607fa7e2c71716ee063c1c7834105f63f12819c0ed04093f9641f884311ba22543f888931fca0752818c5f702c608ca817c593071e070c7ba834503ca0b041b0502d8a9215743b0433b96ea2ddc816833a9f7f13947df502da03a2ddc0038b870b121e545c0856920422c441b981b920522a9c815cf8502f2225c0ea87fb908e1fea814cb77030e3f14813c2fb204b1c5c811c38d068140862c98f92a03f15e426485aa9ff3164c0c781c3071e3fe280ec81520372dd480cc7170e59405e2ae875ca02b15a42978f85033e404e4479011919a1f7a807c7150e221762806c8dd100d402e3ca833aa01315ec803c7430eb9401641f884311ba22543f8889303aa14dc2cd50038b260e4c79750018b263ffe1c9845e9fab3f543f84ffd8e8e1d142ec40d38036034a7f5c4e90e8a1b72003c0070ff22dda003cfeb000d3fee2c88749072e1e02463c4e5118d3fe607681e49fef0f942924ff589ca13f27f9c3cb09f13fc627284f89fdf22544494007902a1c4c395859106d62e143a4875d0eb61de42c086430d7a001a79ecf3d033d) (ReplayFast.packedGroup 6 0xdc483b8be7208b1c5c36887309f1713f42c685b903ea356405980071f160bca81ec60f0c713e2e1b9857b0b1a1e542d484830b7207d485681b90b16412425d84c701a2421c7268349178e2f2c03980dd1f1539360dc858b207a23743f881d701ba2f74602838d017e393281ec7cd06ce2f2c5e480dd214916d62c585b4a06322dc35c4efd8c861c726d6c859119a1f426acc4fd0af6163405981d1000e356455981790f2a16e485681fb0b522f1426784d3069a2fa45f985310c3a36b485a90589b5b2acc2c685ad0b5207ec24184cf097a2fa45f680751b130f9c2034d5989fa15ec2c680b3000e1e542dc85a903ea295417984830b16412425d84c717d22fb45f5807301ba0f9c21380bf021e11c4685c8690f99309682482f296fb15cc82f48bb919a22ea288c1f51f0513f60598743000e144427e8b7d157a0d3c0bc8d590fe2237441f87db1a1614ac60c86f7207e1e0c6128373074535660dc858b03aa2f841b98da71849342e81e819f1832052c18b4b7d89fa02cc288858b0ad20d9c5be85050a06149c297852d1fee2aec5578ab50afe3fcc8568ab70f061e4c5618abf06e6411424f88dd111616725bec0070166144427e83670b162df46d38d0b17aa2b0c37c82fb069e05e419b814b2029342e38b83670ad206e42c583730b36432c4458aaf11ba0bec3f881d502ea408a5bec0b30a2213f41b38b7d1dfa0dcc8658ab089fb144427e898b06ce2f3c8188be089fb14440038d590a4e14b41b38ff709fa41fc38b818712e62f345e3872d0e5e13942bf83171fe6059427c8793179208bc20984171ef22f4424f8d891a1609846d644fd9ab2149c28883671fee2f0c27e8bde9fef1be437b8bcc9ab315a405985110b16001c6ac8717030e0d9c7fb872f0e5a1e4c2cd8893112a230482a907f85f640c483ac20f0669415630c874317a20e341a28341049e0c1c83a90550ec141d64ba89730ca23cdc35d849f179141561c687430a92414e15683609fef061c38b85690b16074436f86f90dee1bac37a897312ea2f3441084e10b36052c44687b30362235c1008127026a02340418875178e0f8427883bb1792160423284630eae3cdc2a9854d1e9f1cc430785249e171d0c5e88bd50b221c4c3bc86bd0e5535661b38b7d0e862f0c27e8bdf1ab23bf65f38ec78f0639ee389872c9ab315a42c5897912f635645f1859b111e233442c8893112a230444688d710c6222c46e88db0fe206e41b98e1303aa075c29c81750a1a143c06b876f0d061a245ee858f1d8e39ec28f847f09021514216876117b6194422786bb217e187425c8bd89cf725e44bd8d5917c61cbc30c8e7a9d8f120c25290829cf7163c35d86510ec2150c2c0852517b60fac5ec83bb080135663c9907e96fb1be45e145118166162c003898317e225fc2b48511156605e42978f852196223c1b888cd0fbe41645eb834d0e2e2f1437c90ab05f607140e38341066a0cdc0c890671027011c0b6451192fe2f5c8188743016606e45f8858b16fa23743f88bd7030e1c5c4bf8007178a144483a8bf310261414293852d03a62fbc5f480d709ca1bdc2bf831702ca356c39784f9045e104c7bc84171b12098468548138e862fc45e28bd70e2e41d45f98d590e8602cc5f8858b16fa23743f88bd70e2e15a45e2859b111a235c43a8ec70e5e225c42387d7111e233442c8893112a230483a8511030e236c4bf81d11e160dc41a2824f102618ac1188f4f1fee06cc1008319063a3bf40918e7a9fef01a4046811314a93d3e0598bd7030e1c5c1a2872d0f062fdc397861917e6074406b8ff7040204e415c86b91e9e1a245f64ff7830e06cc787c08d05e5204e3a18be90c72204c2f883e507ce2fb42c785250a861d82785c0b303722f5c38b872d0f062fdc3978bf3030e25fc4c1858b03aa075c286850f01ae1dbc341868917da0e342c78341068a0c1c12788130c560fac2ec843309012df62b4888b0b361674796852d17de2fa437b857f1fe640fc5f58793093e2fca288cbc517e21d0c38b818720ea2fcc5be851117ee369e2c8878320a52df6293852d17de2fa427286f70afe13e47f9872f1ef2104c5f5849f1b5914463a18bf1178a1c5c83a8bf3030e369c1b88345049e14442868b7d1ab3124c2558d5b17da03c452a4b7d8e2e2fc42b48bc50166162c2cd888d11ae21d4763872f0c32223c466885911262254460874320ea2fcc4bf8983102618ac5be85490ec221fe32886ba902718643a18be90c7210042f887610ecf16042bf8beb07762fba288c71717e215a4059858b0b36223446b88751d8e1cbc30c81871b4e0dc444988951182222c46e87f10e8606e483a8bf303a6035c6ad85110ece1ae2288cbf10e8602cc0dc871720ea2fcc2b4858b0b36222c46e87f103a6035c6ad888d11ae21d47638893112a204c43f818703a214446ac82009ab7127c252849317d62fa47ab8bec9ab302cc2c58717030e14443978619068a08e4003813904d20c9478745119ab235746ad8ff70a213b1e37b905509c22fba6d3c0b317e215a42c5859b1116237446d87f10e8606e438b907517e607440ea850f0ede1a245f6838d0b1e3b1c6d3852504020fac5f484a502723c2a83ac7930e621cb4318909d20ea2fa2866c2fb21230cd48488336a0eb126483a47b5801222243da509987224262865c5690372))) (q (q (ReplayFast.packedGroup 6 0x223446b887509c213c41dc87df040202340d88521027210723efc14b03ce295425581cd104d195e78781b4839318f40ad8bc502962fcc5f8852717ea15d42c2859b112e211c3eb888b11ba2fdc87e814b039a07244038b1f03ce209c2558a548c7b2fc42938bf50aea16142cd888d11ae21d427090f709e910f65f880b317ea2fbc09585270aea16142cd888d11ae235443a888b11ba22041fb897f1302260c35786310fbe40bc0a5815b178a42a43c48bf70e6e10f436f872f0a46145428d870b03623f44046808700fe0dc41008f73038603cc0118301029110f60ac85270b0a13842ba84f10eaa07242f3853f087a18f41e286571f4a2132854c63120fe2f5a817c6310a4e15d42c2859b111a235c43a84e11f8f13d4775c6df0fd3420c39747dfa1fe02cc5fa8bef0a4e15d42c2859b111a235c43a84e121de13d2279c38f1e4904ae5f78be90a5213840598bf50aea001c09587df1566055403a8eeb17e618747e38fed11ae1fa443a888309e60ee41dd8beb0af240bc3c585a717ee162439b90a903722c7c0f782f2a15314fc0e784250172118a817c5790b1a16a426482f29fdb215c3ee819d0a1a05e42038b1f095242a27e3c00717d22fcc30e858d17de2fd44c1902f17d6407c1794eeb8f3e22ac77583bb17d53bae03a852909c213cc43a88d710ae1f740ce850d17ae101438b8fc68fbf2fbc0958be901662fd400387df1dd63f360fa82f2900f1cdc7e688069dd72fbc0038be901662fd409587df17e618742c68529130643e47758fed0f162fdc87d902f887619541dd867f1dce438c76b4eeb97d22fd45f787df17e643e430e852909c215d4775878b17ee1cdc81784f521ff052c87ec7b317ad43ee5f58579203e16ac52a84af00e62fb41f38689080e22ee35c8859917621627f6cbf50dbe2fcc2c68be90b5a43ac39985790e2a2fac33f86390caa0eec7f650f98b1a120c24d85ab0af22faa817c61d0b1a21d443d88d7112a215c46c87550caa2fac2bc901f0b56295425780731b122fb27c9c36d17893bae5f9858d17d22fbc5fa89830b5a15e45f5867f0caa0eec7738eeb1dae17cc1ed47df8aea1e7c3ef81f514aa01cc4558beb01a20eec24e80bf1f2623344328f5d1cc212ec5f64f938a52138442c8877081213c430c8b798dbe1cca455c58d16f11f7e3cf858d0a523df42d885790906134c25d8beb14aa2fb41dd8073017e0d4e1f38f5d080622ac431412b97d214a40598bf50aea001c5f8812b02aa01d41a98bf30c3a437c2528f9286a7001c03a81550b0a14a427080b317ea15d44bf89831f0a223444788d7119a21d43ef84f5033a1b7c0ba817917ae2c7c38b872f0c4618a4817412b81662fd45598353025643de3728bc5115a1e9c87ad0eb21071c5c5eb412b81662fd45f48bf115660d4c2ba852921be223446b8875000e138427a815b178a04ac456d09917ad224e2fb863882572fd42ba8be90a522fc45f990df111a235c43a84e109ea056c5e2814b112e211c3eb888f119a216444988951182222c46e8881094a16145fb87a70e6e07340e4853f084a04ac41390f5163d209e0c181e703622954400c069022904ae5f48bf3094a06d46be8ee51c8a04ac841435386a62fdc1dfc7130f1243b21a9cbf101662fa4559852917ea15d42c2859b111a235c46a88751116237444086af100243bc39b852909c215d427a84f10eaa0db40e483bf077614fc31e8657115a23444138352900302cc5fa8be9100243be37290ef178943d67098fcd86e22f5c38b8fcca1df2f5c457c187204d20060598bf50e6e2fc400385290aea16142cd8897108e1f5c44688d711aa21d444588dd11021abc270897d12fe13d4278875506da07240e6814b02b20ee41df83bb0ca22f1429f8beb0c7a195c45788cb1002088c87790f514aa08042538073021e164c0c181c301ae0e4c0f250f58996119409390f397ae43c60c381b0a1df3b3471c81b51d6a1bf401c8232a1db16443ffc7490ffd43ae36f872ca1d322d42004b778b0a2dda873c17502f23eac58f505785f6415a872d0b309122fb2871c5f507b543860c18faaa1bf16142cd50dd885a15e42578460a1b7138439b85890ed6201c46f88dd11ae21cc469888309e21d5429f83b9087a1944212846117d543662c5817903a940fe37b903e9e7f14c403a8f3ea1af052c0d750d58e821cfc2ec50a7919a216235ec7930d7a1cca42fd01303351f963f28403108e217a3f7c8470fdd40ce2bd90a69fa70e640c785930a9240cc7e950178a92405a869c57b1c99434603a8a56a19f16342bd87990b59236e46e858911b61daa7cdc58d1f3542de1a68bc49f27223c46688590fbe3e4a85ac52f00ea129420383e50a1a14940ce84e502aa2fba84ec717210f1be4396508397e62954255859517d2137429680730c3a101c08986b907ca035c34184809c27384c28285031e7541fe38b8730a0bf1be43995059a16e295282ac0bf1c793f5e38f85910d060e6c3c0497581de2fb22dcc4e109e513f62c9857b03d616b2059c0b303a213f42c6857b12ea1e542dc81fb027216a27c5c367155d3c2e27c8ff307a219f2726c58d0b5a16a46acc4d303f525d66ac84fd0b1a02cc00385b903ea3e2c179858d0b7207d42bd87950b5242b435784bb098e421c72683491e162f544b989751fad393606887431c9a) (ReplayFast.packedGroup 6 0x22fe0a586ff216e066a454c12b06aa2fc40598bf50aea2fcc5bb888d1122218c45e88a9117e2fcc24f8d5b17d6045c46548bf97e62fd445f8beb0cfe195476f48bf8252232a454c35517e222fc4548ee4917f127c2498beb17da0f2c1f5841c9153001c6fb88a91f9a22fa21bc4370246133c43bc8d103fd10de09580b3086e3c2c0ff859310ee04cc31884e517ea260c21088d90a42147c1f683ef213625d637f8f9290ef04ac21b8f0b03fe2fc40598bf517e625d443b812711962fac33f8c249e1715dc2d4497597e602cc5fa857502562acc5f881ff10ee2ddc446889110c622f445486190d76195409688cb17d510de170843691bb25fc4c1876d06e2222446bc18f17ad23467f58bd6919f19443aa4437826610da466c18b0045232e2be83cb1fe6119423185f9085e19ea21bcbf3119602cc5fa8575025613944bf89830b1a15dc3c58bf717ae1c5c466862b0c4a1ca47fa8ff107a63de40c8818b02d6008c7ba82fb038e1b742af84370bb12336210842311b20f941dc83cb17da2fac213868909121954224846f10d22182465cbf301662fd42ba812b15662fc40ff887716ee22344488863117a22a430c88bf8e523fcc5f586550d7522a621188d907720f2c43a464d8dda193244fc58712e9226e2728f0a83931e7c0e448998b0a405244ac5852009082e2c28fe4800b082c00248898b263dca443c4e11ecd167e2c28f608513161481a420984120a221e4c20b1edd075e2c581d68477082411d42f98b0a167a106c20d05f10bde10682f6851b082c14643c587620f121e3c3b1078d088e1d883c8840f081c11144718b0e11c227ac4e109e913c627084f08b3b16142ce476b8b121daa0e9c58b03a507662c581d88edb16243b647698b121da23b8c5890ee111de2c3847688eb161c23a446f8b0e11ba239c58708e5088610382208437081c10d47d5912a1f5242ec89510b91ebe46587ae8f83232c3e04829919620a2441c8d11105212e468884a90cf22fc43347d3917e1f4a09fc8cd027d204646688108f6f235c3db486391ae218a3ecc8dd0fb120f641e88a890a720f442947c391121f0a2dfc8cf0b7d1ea646787a8906f233c41b45bf913216fa442c89f0b7d220e44d85be8a7f221c29f4881910a14fa3ecc8810a7d1ede441853e827f1f6409f40098f6e00223d7c7af0011416e3038241841209022cbc5850b2d07562c581d4a07b14bc2ccc5850b313fce2be8ff28edf16243b748278afe209a80fc58d203d3e762c88f9ca037163480d423f841608fa7a4c5911e913d6e2c78f5a846f083c11b4235841e08d21edc3b307b50f861d983e08dbb13a436e414989d60522118c20f046108ce1078232845f083c11742538422094a2d7c58d0b5d16b62c685ac8b5716342d545a98b1a16a227dc4e509f513fe27284fe88730edc21c43dd87660f72055c0ab1e410f7e1d983de88f7163c23d45b18b1a16c21fac3b507e911f62c7847c88f3163c23c447f8b1e11fa240c58f09011e062c887808ef316443bc477d8b221df2184c21506113c8e10a8f22a05f061c0d941e38b26078a0eec59303b9077e2c981de83c3164c0f0477b8b221dea3bfc5910efd3fae1c790649fc71cf483b4787870a1e1a38cc7191fd53ce62c98f389f9b186413284231f1e3ada7e3c03f012d3e960068100948f1cb4399909f0e22291a7c2c6310e5d07962c981e4813716441b8809a9e4f0fb42924e2797d619fc32a8e269e1f127c612c6551e3125d60e9853b08e123661f584b90841235633f887b8caa3bb243bc49312ea356a43acbeb17da19542138448834314bc2c281a120263c9a426c42d08cd211e01c8090904f1394380907c8fff04ac2bb8c248fe3163c1f585248faf1b7c397459b825613942cd8bc50dfe059c82d46578c3210222cdc0b306da2fd227cc73717ed0f8e2c887130ffd07262bb84e50e521c9c27c8f810bea40f2072c59301c904ae0598bf512fe2fbc09581c907c62fcc3eb8ab30b361e2c5fb85890e6e0db45e286570b4a169c3f886df17ae1c5c397862b21991fc6295836d178a0554270857509ea21cc43d887711ba2254466888111b21fac3aa86510caa2fac5eb871705f61fc40dc8b1f100f0e3c0c783408fe314fc0e784250172119a2cdcbef0fae2acc059812b03920f8c2c68bf50b360bcc0f784cf163e16a42a3854921ea14ac0dc836d178a05e42c5815509c215d427a887511ae2f5c3f982fb03aa0dc41af47df9f262fd23ebc12b03920f8c7e68657816604ac0e483e317e62fd431e8beb0cfe0bcc32a8f83099e15148728ede87c7260c3cf86311156133439987310a3e106c21085ff007e0f8a31ec58d0af213042d5459b8256072421e858d0b62133c179443d8b1a1e7c26685b0839304ac5f784e101662fd42ba897f13062fc42c2852703922acc0aa843d0c6218943158f85111a235c43a84f50dbe1b947ba8bc517ae1c5c17d872d0f4e16441c88feb1fc61e0221ec1550a4e161427085751f0a223446b88751f8d07260598bf517de04ac5f885270b0a15d44bf89830b36222c46e87f1087a18f40a5815b178a07242c887130cae1f5c36f872f0c4a18ac7fe87df163e08040dc808d036205d428b81d506e21e0435090ba8fbf079c17947d782562fc42c280b317ea2fbc29385750b3610f431e814b0cae2fcc44b88470fae)) (q (ReplayFast.packedGroup 6 0x459e3af875d0abe17e4323867ca2bf1cd439e915f17ed42e636f90b8a2cb13d40ce86df0a1a458439951638e6e1da28b0c619080d457e3448768a2bb00fc01c8464a2b744cc88c913ca2b31da47e78854a2af15cc2de8863039e14ec225462f8c5e3e42405c80b033545561cc8fcca2a73cdc3b051518e360bfc36e514f8a721da28a6c53d0ed5452e14a8360811302241e9841ca2931e1439e871f07361dea89ec8bf227a07ea8a3cf691fd945160e181e4a28700ec049514197e629545f584a317e62fd452a8beb01a219fc05f86551cb544f689e8bf4a27f006c0b5513d86da2f145eb84f38e2e063c279513b8072118a89cc409116b22d427851378fea21b444f48b990c622e435b513587ca3dea899c8bf040944c618b86f7029644be7f8819d07721434201512d87d611ea895d09f21aa1d7285ac3e507d642d2894c7330e5e1e243858fd117ed447e36f911ea24f10c4231512587ce11c221bc43708420ee428f87d709e142d685a8beca24700fc1ee51219ec2024a88fc3b909e14476217855ea2371e7c2d851198af64452466c1911199445e3cf85a8a22b1e542d4511382f206e40e94f6b9ed613c2888c56921be06e4887c88b1f0e074a886c7690a1e0672885c15517de15f46f951098b72441e7b4888d21bd44161dd85b90892440e4338878a2031a248458bf6a1ff16e47b4888d0b3143a62b583bb21d216e287dc189004543e62ad8480a1eb195435b50ef8bfe0f7a872c19d02f2438e5eb9021163d43368108bd6a1771a0c85bc42d08f142d62138470a15314ec238509b8b323dac27a507d8312052283bc8a506714196328875aa06b3da42dc50158f6a22127b7c3711edd40162fa83de9fcb1ac42374fd3901606727e6c245068911ae124846a9f8f012c30182369f6f1cf43bd4f79884e11ba7b9c56920793dbe1228f6785f60cf246bc63711ae108278bcff11fea05a41ef4ee78dfe1bdc3ef4e2780920f7a6f9c14b02a621dc7fa48258f5220926f8c2450679371e31b841f11af147c39748cb8f1642f245fc2d9023514fe212842d0a7e2fb443788a98d1211ba21bc637084507262fa83da823704ac08d8a55039210dc241835517e2129c82c84ab092a2fa41e58bf317da18c443ac3eb083510de0e480071566046c52a806f01662fd42ba812b086e21d44548be9013222fc5f580d1017e375a45fc5310afa131c2588bf117da40f41f3888f214e404420183b9117d22a652a806f099a130c5f88beb207a1ffe05f88972162045221bc1c9000e2acc08d8a5500de02cc5fa857502560d546fb8bf1013240f482c90131195072608d812b040a10dc24181c8886f04ac08d82050aee001c5598a5500de02cc5fa8575086e169c3ff8be90a6221d426384bb17d62fb405f83530772371a43ac11b05e510de095811b03933c2c3cf82f2823702cc5fa8575000e2acc21b8be900ea14c40e48483023612fc2698bed17e20f9c81e888f17ae429c38b84070c321cc40e486d30237046c0598ab3000e04ac5fa8575086e2fa403a81c90a622fcc30e88750772235c33f8beb0caa3b9c6fd8d6f09ca2f5c77687171ab61ca404b803b09fd072608d843717d202cc5fa812b06aa2fc40e4849917d615f44548dc792ea3fc2454c11b02560d545f8843717d207242468bed09322fac21684a517e6001c55980751f1e0f646e388a91bfd371e04b805700ba11ea454cdf11be6098c3678df88393046c0958007156610dc5f4807509ca359c6fb8bd70e2e356c04b803b007e22a4749411b956610dc5f48531000e01d40598bf50aea04ac08d8483039212fc2698bed17e207fc1f3903d111e429c8088403077222fc7e98bd68393046c09a8ab3086e2fa4298800700ea02cc5fa857502562fcc30e81c910ea0ee471388d7890615f426488bf17e24044447903c90eb120c2048857214e218c447859917e2132425e88748393001c5f9861d09062acc0598bf50aea169c5f881ff0f4e40f42c98713111e429c80888d72169046e0038ab3086e2fa403a812b01662fd408d81c91b8e3c2c5f881ff091a12645f68beb01de15f4216847d08f61a0c34c83f317ee1cdc5bb888b111e3f3c80888dd07b222fa6e3c1c90236001c559843717d201d40598bf502561e243cf8bf717e207fc39b8b77091a1264445888f17da2fac7e7901101de15f421688bf08fa11ec1ec868307e623720e4cab3086e2fa40038133039122fe7f888bf09f522a60a984ff10ef1bfc5e241c980ea000a08dc007156610dc5f4807502562fcc454811b024e0724247849b094a2fb45f58bf11ef615f4216805d1f8e118a0e4c437000e2acc5f480751152046c09581c91e1621da0e4c437000e2acc5f48075115204ac0598dc70e52072404b803b007e13fa0e4c72709ca016402e81c90a4a16443d34dc7800e10dc5f48bf30c3a02cc5fa812b1b8e15f45f5867f0caa3c5a6e3c007086e2fa45f9861d156601d44548dc7025613945eb87171ab6025c7b0c03b007e13ea6adc191184b017429248a997d22fcc09580b30006123c24d8bed11522faa468c3d71fe122a62be842d025a0484233846308fa0f5c7db443781662fd42ba8ab3086e22a424184d1098a133c5f98beb0cfe2fc432a903d112222f409b88d111b3186435d48d19bf6001c77382671d9522a621b8ab305c222a2465c2871fe6) (q (ReplayFast.packedGroup 6 0xc1c36e4fed97de2fc42b181a117d22fcc25285270b3222347b488dd029613d408690f717e93f5e05f8e5691bb04340958f7d0116080403e8085035223744bf89831fda2fc40d08be917e612945f785270ac61664445886912fe260c5f683e7220211d406b8fd6a09b14840d848dd825604344bf89831efa06a4045808500fa080446e8bed1fdb03fc7ebc393111123765f88bf317ea06845f484a517de149c2b1859911163f3c434897f13060f9c7eb8bf70e6e187c34480d711b93f5e38983971ff6222434180d708e93df6879810c9c1b186435c48bf8c5a176244fc3e701ba227c45f850f22bd37ce216848096f3180c7c84ab38a4606ca4c0c86f112125f6286847091b3121c7bc41a197e22fbc095810d011e158c293863721be22347b481a1029613d42dc86df0772371a45fc86517ee11d47eb8bd690ef194446c48658d1211d4239850d104b14ec0e947d1877216e230fcfcf10d21cdc34487690a1611d20d0d11f0361046e321867c821b3fb408681a10236433c5fa411b834204347f6811b17de0d542bb86d30b59046e2ba861f17d22acc0aa81a1021a22fc52a8fed023618cc7be911b0f3e15e424184bb16f22fac5f68865017e413230fc1a1021a3fb421e41a1821a3fb445f8a5517e6068425484a317d218f45f541a1821a3fb471181a0886f16f40e741a1821a3fb40d085790c7a2fa421b8bef06aa12bc5f683e7156614c445f8a5500e237cc4168b1f1fda433221bcab302aa3fb4086863d17d214c445f8a5500e215e42d584af17da0f9c41690e2821b04345f784370c3e046c3c986330dee1cca21bcbf5156622fc52a8bf10c3e14bc8948f73111e40447f6843717d201c48728ab3117e29545f88be900e204345f7861f023618cc7b9889721623fb488581531be62fac82c80d1178a151405f84d70dfe3914087872f0d86035c28f8480886f04345f7836d10ee10da30fc10d17de187c2bf8ab3117e29545f88bf309563dcc447888d0a5e1bdc6f98ff1077218d45f58ff317d201c48984635817e455a30fcab3117e29545f88bf309562fd40d087d117d201c40868bef0afa15a4297861f0c6a0ee47f847d1821a2fbc7f9861f821a25d45f741a197ea2fcc45f8a551fda2fac0688e0c821b2fc40d0861f156605542b488bf14aa3fb408d87930c662de43e8888f1ee60a24241849517d241645f6866b0b020fac7ab842d08ce108406b80b900d2043230fcab302aa2fc429788bf14aa2fcc255861f036e167c05e80bb156614bc0aa8569117e29547b9888d1ed213d436f888f2022046c12a898112fa10dc5f48071033a066c0bb817b063a20941a8461f95662fc429781550ad222fc52a8bf309563dcc4468f6909ea1b7c44790111fda10dc5f48071033a05d40bc918117ad10de8c1811a83432acc0aa8bf10ad214bc5fa90e722523dcc4468f6902ae13d45e2861f03862c7c21b81a08c3f2acc45f8a55230a2fa403881a10c3e2c7a873cab302aa2fc42b4852f117e29547f6811b17e612ac7b9888d111e3da4853901109ea1b7c8ac8be900e206748ad90e70c321e9c5bc518b8ab21d828c4c3b90895461e43788e10edd46068c08b1e9c070eec2b58e030b7144c68539011226144de3418768a253120c45f8a55094e128424a8be917d62fb41f5842d216b1a7423c483d88de411c3b4482d82f203740ce8657a02244da31acbf10b32223c89e90a70cad187e7f6811b0dbe18cc399879f17e244a439783710adb148c0ef41a1956605e418586af0ada046c12a86df0dc646145f486330e661e7c3c48bf117ee16640d0888f06a22f5c8539011105a3dbc8ad883d1fa21c3c30f44378ada2acc45f8a5500e22fa48c2811b156622fc52a807117d218d40348fed087a2fc42cc888b111a21a47b484f1086e0ee425b84c3083e2fb45f580dd2169461608d86df23073ef45eb51818732077a7e9cfd309e9456e204840709de2e028acc637227b1ccc39787130f4d447e2908523083e447c39741578ada055c37284f49fdb22fc52a8ab322b6120c7f6915917d201c4298913d040a168c26384bb17d62fb405f857306a60ee41dd8bef22ff1bdc7f847df8dfe1f7a8bec55908d145667f6915b117e13341025147807e024a899c6fb07a23fc27f6d14722b2456c89985a70b46046c7f68bef062e1bdc7f880490e66459e31b862d07bd3fb645f8a55228e2fac89980bf0ae645648ad85a70b46163455981551fda1cc428a8b790fd6073c0db874322cd2de6559852b10462de427a4feda2662acc0aa852b117e29548a38beb017e2fcc8ad84830236186431b8be900e20eec8ab8feca28f45648ad91330b4e168c8a38bef22f71bdc7f8917988ae1d6a8a3d083226615bc559910b22b613045f488bf14aa01c42d3914717e545de06e889ea2b32fd48ad91330b4e2fcc45f8a5522b22fac33f917581a245b632a916ca2df14c41dd8155220a14ec4435159a2de2fa4899915b095e2fb41f38ab30a6222fc52a807117ea169c2d18bf3090645d45f787df0dfe0bd47f8870b0e260ee45fb84030e6e1a248ac5175a2de2fa4899915b1566442c5fa8575117e295403885a717e6420c8a3c5310e5a1cc436f8619228e13d28b9c39d22e31d243bd516fa2b644cc2608beb17ea2fcc32a867f0b4e22fc52a80d122db02fc732516b90de1fda8b4c7430abd) (ReplayFast.packedGroup 6 0x2fd47c98bef0fbe2fd4452812b02960684086816309f22fb43178be907ba2fac5fa827703421b343cf8bf28d9b0eec35786550cfe3b5a317c4b5011e0fac20e862f084113e60dc8beb04ee0434213897f09f214a43668be892ff2fac244848b17e60bbc52a44f98b1615ac27081a112fe2fa41dd91050b7219544398bf30fb21e3c27c497f84ee0434366c08f0d9a06ca4bec0dd2249233e278910308a122963ef8277104f2fac5f7810d025606d4045808f010a29540688be907ba02fc1dd8e3a8fbf09dc0d08e2304ee04345fa86130fbe2c7c0c188271f2621b6086897f130605740b18023025601f40d94827821a060c13b81c101e607723efcbf5034204ac0dc836d178a1f7c3c58bf68fbf068413b85790b5612bc5f6901f14aa037431e8be907ce131c5f984830d122f5c23a8f6f0c5b21c43fd81d68c27438c13bc827034204340fa8a550fbe2fac05f80d10c5a09dc30990c9178a15ec72886f71fe239a4452831f1c91209e0d0810d03ea29543ef8beb017e15cc06886130c5a3c2c241827721922f142bd81eb163e06e441384b517da0374213886d0296073c3f38f8710d2227e4be81d290db13ec71a83d3046e0c8c72447df8c2606843168f0b04ee15ec8bd476b87e603f47bd4613834209dc2bd810d03d62c7c0fa8a5517de184c819879917d222ac2d48beb01a212ec05f83bb17da396406e83dd1c5a002c7d246138ed6052c08681a117de07d452a8bf30c5a1f7c5f580bf01a209dc0598bd70e2e41fc39686370c251f7e0d082770af616a4241856f12fe260c7a384af17d22fb429487df10e613d436f875b0ce23c7a3b5c62d17e62fbc08681a103ea29543b58beb01a202fc71a81a104ee2fbc0ad8bc50fd315ec856476b834209dc2bd810d0b5207ac58f81f514aa3d1c2578be917da14a406e876a8fbf09dc08681a103d62c7c0fa8a551f0e21a47e7889e8ed70f9c0d0857b0b52120c879847510da429c7be8bd700d2458483f462d83421e5413bc62d0fbe09da316c1a104ee15dc5fa810d21ca3fd2309cbeb17de2fa41dd8e590a7f17fc1ed4277834204ac13b879f21061d9a13bc7e90dbe2fd408681a102562fbc2ba81eb163e06e43168bf70e6e2f5c0c3871704ee06c40a5853f06da13d45e28873065e3dbc7c38fcf0c261daa29fc10d030e06840f58b1f037214142818f3b06e23f3213bc10d03422fd45f7812b0fd218b45fb8bd70e2e061c5f981f514aa023c0428be90a5212a41b68bc50dfa0f84467834304ee1cc42d385a50a7d233e17d8bd68a7f04340d0812b03d62c7c0dc8bf517ae2fbc1b68bc51ede1cdc5f987e90dbe13842ba858b03ea450486d850f0a16075429f87f308c23874467462d834225fc4c1878b0e261cc4313862d1ffa1de41b68bc50d423f723f4c10d0fd206945fa836d178a409c5eb47e997ea04340958ee703620db45e290f70fd125d67af90de8b37037473841a1834225d44c1897f0b36291e2bf86f7148d433605480cc9eb31d243c0497597ea43f42cd81a10c6625d43f44ee78d9a0432758c24505012fc61f584788b3704340d08eb10b3605942bf86f71fe22fc477383df0bf63d1278fc72d0e221c5479b8f11a1aa1d62773c1a10b3615fc37b90cd01652fc608681a10b3615fc37b8ff107723ac40598bf10ad2052c5f986370796023c3978beb0a46147c24f81b3084204e42ce8a550c6a2232758c1a1062e166e08681a117ea43942cd48ad8a72113a2cdc10d0b3622b45f88bf317ea06848ac8be9094a44f45f5867f0caa3b9c78f8eb11e323c4439684df0642148c0458f59178944f68c68bf4915b2fd408681a1115a43960b38f92915b1e9c5f88bf317ea159c086897f1306166c8c2915917d214b4252859711163e1c434913d115a06d40d78a55010a05d4290818303022c7c011911121ca035c5f686ab1eb544f65f98bf117ea159c8ac8be90b2e224445e888f214e223443184a50a5a06848c78beb0caa3b9c7fa84ff227a15141dc861908a2112420086b3017e109c1f2868314aa2fb4240812308f1463e5fa81a1231b25d44635159821a166c0d08ee722b1461603e81850361460e21387d8a3031c4436e5177808a0f728afc523035d456e2ff83e0a23f0f9c7bc47678c661cc20d0c76717e2447c0d051578ac6149c24c83bb21fd44c63198732a20f441c27a512987c217ec233511f97de3cb44468f69223d291e3c98a46a23f2fbc2b1814b0a4e13d436f812b0c661fa2885c1e5220303cc07c80228343068487150e587ce45da7a1d17d0ec13bae2588f4283432fc40d08be90ece439452a8bef021a43f43198201030606c4034807d010a04340c184a71e5a225c858888d0ac6149c4bf89830726222406b810f1dd63da40e684f4a1fb166c08650f784fa0ce246ecfd50b3122b604581b48ecf22b446e8bf103422fa45f98bef0ac6149c2cb888d1ed2438c0a585b909ea0eec3b386df17d6433409550f38d061a245fb87830e7a439e3898778a1cb0434095808b1ef922b65f881a117d22fcc46e8bf517de158c2cb888d1ed2149c086908306da2f14871814b09ea43ac45687a6a1c743f40864fed811606ca46ecbef03422fa45f8852717e612942b18599111a3da446e814b0b720eec5f584f50dbe04ac7f68767219b25fc4c18bd70e2e1d0c3b0872f0cc219c431385d920b3))))) (q (q (q (ReplayFast.packedGroup 6 0xdb44468bd11ed213d436f86a517c509ce176800681ab04343cb810d0c5a028c06a833f075205542b787a11842309c796888d06da3da45e884f50dbe09ca06ac0a301aa043219fc7a1157d03563d08be28147043405180d50d6a2f7c3ce8abb0e2e406484e87311fee054c19f830502de3a9418c834d1d3e09ec00346b597be1e8c38b90190e6217cc19f811b860e0bec38440d5821a028c0f881f9183e035408d86b50f3a427455790190dbe1c5c39886190af644542418a31122e24543c38529156a3d1c31284b50e862adc068868115721d7c05f86430d12399a3c3c15b0ade13d443c88bd0e8621fc3af46b58f3a15ec2b781550a561e1c51e91150e2e1cc480c84830c321b7c27a8879117a1d0c3af86510d6a1a2459284af096a2c8c59080bf22dd1e1e3ce881f02f205543ce856f2032427436f8a51101a1b861a686cd85ae001a08dcc1f0f0e07c40fc86af1586298c08d8b2e81ab04340518c1f03e207e43668a9b01aa2b0c5608a310f461c5c39890e30c3215e42d48483095e2ae434480dd0c3e40c2366c10d0146307c0f881f90a56419451e87a30e2e1b8439886cd10ae18642bc8f470b522c8424184af00e236245925065983e07e483287a3103f1fbc36f90188fdf05e40dc852b02aa15bc7e984f510e621f47c387ef103e074a58fc06f163d4196530836d12fe2942601c6df20c91f7e2949104823705e40dc852b02aa1e742bd856f03f2445408d908d2182303c0e7888707761f9c6018f87096a1f7c0e9411b9fc6046c1b886df21cb07543f184f4983f307c55850e394622b04357867f22ea2ada60fc1f103f21e8c0cf8b1c8d9b28f459686af0cfe03448b68b22833f14ac0aa856f037205e45298c1f039e1fac8088823033e067427a806f00e21b7c3664c1f94a642fc2bc8f470b522f6424184af00e2307c5ee508d8af23d1c2d48c03090612bc0388c17183f0f9c41640a3821a028c60f8bdf0e860de4846897690a702fc05d8009878a214c0045095808603327e8c5f10eb5046e3cb87330eb617c43ad873d0e261d743bc85810235307e08680a30c5a307c38b8fd10706063c84a8344a1b715bc4468f6921b6420c36f86f909ea056c55750db911a3da438b87970ade055487584f4a12b0adc7f54fd1821a307c2b781fd1fa22af4594815502f2420c36f86f9101a2f3c175c34d05d6001a841c7170f2e1cb27e8c10d0f2e15bc796888d1ed23f4427a815502b642745574fd18e2e04343cb90ea983f25dc5f087970ade1abc796888d1ed23f4427a814b02aa056c55786f906721d6c2fe8c1e9fa31e5c35786df183e1d6c7d8c5f10e65307e3a181c306fa401c1b0875b0b0208a24bbc2dd03f922161c18fb08147420c08680a31576307460c8b2716ee07b44458a5b09562f7c3fc8feb183e035c30f80ff1821028e841810d01462b0454d8ab10e2e0e0c0c7834105f6220e1b68aae8f6b195422740a3a10618b408680a30f6a2ca461183830e2e063c1a082fb10730db45e747b58e2e04340aa856f16ee22344478f69202213d436f86e103da0e0c0c78341068a1ed4530883903360bec5f48bd2907301bc03880071f7a30023dac10d16ee22343708f691116055c38b8383031e0d043fc8feb05f6035c5288bd50956187c07f8bca8dc315bc0aa8f6909ea1b7c596815716361a961bc82728147420c31680a317c118be29186a4814704343178be5021a1fe42b7815516ee22347b484f50dc216e42f583b10b7a222c7e7858509c220e40e780310ea21f64051897714a62f9c84a850f02ee05ec3b487b50d0e1a1444248398ade05545bb888d1ed213d437085b90bd60ec44458fcf0a7a25dc5298be7212a143c7e887690d0e1a14441883906e942562b7815516ee22347b484f50dbe223c8088899033a01bc03886cd800e1b345ec508383a23e940fe42738e2e0bec397833d066e0cd402385f704e608ca7d2c2dd02193e6e8b584749f2715142d44f7d8f361be479dcf3b0eb53dbe808819c9ebf22344478f69214e40448b2484780b6211a79dc6c70e653c7e01f8f909e2b0edc2af4ee785e207f273dc69b1e912fde039811297eb225c858811297e71e847034bef8ac616625f6c69908f12fae122846b067a0c1401147458ef61dfc4c187310e8e1d1430585f30bb12fa6122834d000d2f5e0e190aa978b1be44094b1f848a001a409c2fb21560cdc19a81431025295632185d893071e3473d433f86f20cfa4bfc3792129209606e882508e5229629d844e90db0a5c1b0482781ba043a3efc0dd182d1f4606e81d28d9b01a40cc87d11b8d1a961d5872c8d3f05e4529862f83da2c72316c62d157614bc60c462d8a56149c55e46138d4a1a7c2ec42778bf60f7a0e0c3bb02b6221a0d0c7790ef61a0c1b8862d08e904ae01181c101ea0772086c2770342388c0958bf5021a439430944f9837207521fac3f50a490d4e2bb86ff1fe904ae13b81a102563e6c5fa8f9306a6068413b810d025616b42bc8beb1f362fd42d88bef02c613e426984cf17e619fc5f483dd0caa0eec78a44f9834209dc2d6857917d640ec52a4353834209dc09585ad0af2209a095c2770342388c3ef8beb04ee04345fa84f9163e060c3178f93025604340c18bef0ad621b40d980e5038201a40478a5503ba2fa405f849d01ea14a41dd835317d918be0d7810c89f3) (ReplayFast.packedGroup 6 0x29414651cb80a209028dcc54f0b2216342a091b90f4d4726320828ca38f040c067405580aa18228e2c2bd06c118263048240a38719942ec51c1815204028dfc1b90ad2073a8dec1b103fd468637f91a097df149c5f751bb86e20d828dcc6f90ec146de2c68593040146d606e8b949df70cac1b14e15805e086a700ce0104c6098470a4e019df6099c700421f8056087a728c3871ca146ce0a9834d113146c60fa901ea35f0f9c24684709ca307b472851ad81fe3faa8cbc6d9061144f601c81172279337624f8493094a3372321c6430cf1069e02c81a7232d45fe2bf917e8d2b1a541f88478a357105c2fa803f07c146860b388c7234213fa413c48b104d3d9627a8f6516f9233e29488cea35314b424685988163050c0588022a20f14b488351a78a5a0be27eac5010a1a16647ea81d4a34b124c34491a30ed2140c2858599130211ba8d1c8e111c621bc7f7846f0a021662041c08302ca06b28d0c717030e1cbc0d8919f807e17d420b83dea33b19242fe82a10cf9466e093813508c546662fd85ff0eb5465e01d809685cb0e7c17281f3014504c608c813108f5005e005801702d946560d58090a32717f4119509b8a4e426a8c8d0b1112d077e0f481de85d7149c175518f817e04528c6c4af0b5146160fb901aa2f7056c60151759fe205c28b7c04102e145b62bb85aca2cb11cc2998598a2c315942cc51598aca127c2cc5141808a44f605480cea273011c02584faa24b0dc4865511597a619545e4469f8d3e2232883c5670b3110de3f980bf0ae610da882c53908dd43ce7f890f31fe943f6798875ea1f7070c0fe50f79fea3fc40a290f3809205aa875c5470a920d82871c0bf093a043a825c43500453dc6020804509f503ae84f81e303c206347b840e781ce03ac01147b589461ed23bdc77b20961df286dc52f21bd43462ac8460a183070c0f050ab8a923d527e4c79b1f9140f67ea903ca13f06fc0c481de8dcb1b94410508d8ac6441a83ec1bf20f941960bc8404a0af05e444c4fe58b023f4633b875e9807149c2b784a1017e16642cf888d0a76218c7b4844f180613d2429c0bd10a5229e3e188a69efb00e40674f5f884e11ca718c0bf077638c279ec66d0ebd3cee147835a9dcf1a243b74ea3838a0c2236dc6db06113a760c690fa9153126c21383e71151396624d84271fca4412728c0ed03c1380e05f8e2e8adb1e442b64c1f86da33ca2b6c56d0b592ff61b68b688adb15242a3838b0ada0e2c3bd4bf382a63a6a5c0c4cf0b612c960aa8e9a957f06e486c4abd8cda1d6a4bcc4cd0b6124fe2e7867c919f15ac1dd88ce905b0f9c41647478e8e1e0248bc047122b180411b48db82f23cf486c485b80923e42416c0711059203629a90de881f103c29247638c1e183429246b58ac613d234fc863089d199e2f98fd085db0bb42cc4633877616e2316c0a51f5905ce1bd8f5281ab12ac2ce40a3821a028c06a8172880b054c44c419f817e39420b9c2df18350356051810d0ade03540fc8173157e067c518433f817e0eec72c42318cd63baa0cfc19f1561068e1bc9056833f1e9480c871711561b7c7038731156e2ad430c8633077612742948007034644e20b9c10d01aa07c40fc80a302e604340cf87a50a56055480c871711561b7c70387310c3218cc0038231147a2c8c590806f093a380a118c52b02aa15bc0bc87ef21a23f4a0cfcb1d0f4a067a0b9c1f103f2297c59587ef0dbe1e8c80c8be281ab028c08680d5067e05cc1188abe85ff1c5c5f942ed91b6222a118c2310dbe18b455e856f0df22abc0ad9106846318b455e856f0eb619443358ab71e5a2234431823103da28c406884a1017e114422783bb0a76109c55a84050b3d08c62b7862d157a2ac43ad86670cb619ac55b8f2d111a3da42de888b0b0a13840fe8a9b03720bfc27a85b9039e0eec221843f156a1f6426887350eba15241bc90ab05da2abc0078231064a3a7217fc917122a052c0ad8aaf066e0bfc84f85d8880b2ae427784b71cbd0bae7ea8bee82e70cfc06a862d021a0bac0b9869e84e701bc0cd417382e60554316856f0e2e2fcc5fe82730dea1be45e7800f0e863f241768c0907b6001c1dd834d1d4509ce4c5898d0e66186431986230c52001c86a8075214230241dd85b910f221f442d8763170210120b9c62d04e505be2c0866b08c1003e0b9800f02dd09ce0aa856f0e2e2fcc40681790d6a1c5c5f981550ade09cc0f68f3b0dbe13d443e876303360bb43c3c00700de4342139c71717e605542b78b210f0e1b7c27a887d0ec6066c03a82728f0f250449f87330c3218cc3118629000e435403a90a10f0e2c8a406c71717e605542b7880d0d6b3b9c0f68f7d0d6a0d3413946b594a21ad45e3480d82aa15bc40686df1e751a7e5f0869f021921fe25080bf0b3d207e0aa88988d3f05542b78ee703da21fc34f897912f61ad440f8bd90dbe1bd45f984f50e2a3da486a888d0b3212847e48bda90ff05542b78a530d6a207c36f8fd300de09ca40fc7330c622f623c3c4991c050bae19f80d50c5a028c0868c2117c605542b782eb03da436c52f85990d6a12542508bff1826302c07f8f5685d72f8c0aa856f03fa2cac0bc90190dbe1be440682eb17a10cfe051810d067e0b7c55f433f8c5a0b7c19f46b580e20a242538f5e875318c420d433f82aa15bc6108c271e5a)) (q (ReplayFast.packedGroup 6 0x36de34491050ed936ce39b83731c2536be23f847d07e6412a2cbc597094a365e44888bd0d7536560fb916c9b2707a48054d8f8942114467f8bee9b17070c2c987430b02157a6c2c1c303b9360e21391ae9aff139c1da87130a4935ce1c48fe29ac71e5c6afc6f90eb5355e4c98d53930e19544c74d458aee3fc269fc3b7076a12f4078847a9a6f0ecc1db85790992118269ac989132e1a244c74d338f4615e42d64cfd898a33f268ec2790465346e1d983b5083d345e28781d482df132c0b74d118e861d7a5a1c56f168534162c884e7076a2e5638f8b949a0312c40b7c3b3076e05ba67fc867112133f61d983b5011a107267cc3b3076e1604335846887530ecc1da83a89937139c1da8717172b061c29242eb85d607525a1c15b03724392524c29d0cf928f669f83191a8922fe37c8ec685c708dc171823490eb278c1dd89ea90b3284450483bb1441211e1128334900b123c6c488590d751d5e3c490e68d970f9c2b98531077605542dc90e910e621a472c4697894643d2348c4b710e9192e2bb84fa8b9702fc591451d848a0e341a243a78c4e22fa1d2c60b0c96176212dc2650e5d087629a853d205504ce02285fb1f4504b634b86910bb104a609683a5025104b667f804f021a47740278cff021a0dc42c885931fb204b45a6821d025a15442a7837106c20ac47ec82dd0b2204cc1d591e114fd04ce2a8854f06e20d8415682b11fb20b5c16e8cff0265087609683711fb2163c2c88c9a825b15442a7837106c20ab415882b31fb20b7c16b82dd19fe163c0968133075635cc10e8b951aba354c12e825704be33f46a782651ad508768f0868914f504ce2c78d371b2e36cc09991b5149104ce12e825704be3402096c58f0b262d0c2c98dd5169104a667f810d009f0e7c0968d7d009e04a40968d170266013c12a8d7d073e0c2c51e91cf0eae09d415782bb043904ce027812d1afa0e7c13d8133147a1d5c8e74133809e04b46be839f02530b6c67c404f825a35f4027839f19fe34440998a3d0b960e7c0968d7d19fe013c6888133100a28f428e821704b604a40d7832f1a0904ce2a8854f0d96358c1798757074e211c09945cb8086172a688ccff000d343610a821306c5341e32785d89a0b15442a785198a320d7a423c2b520a504a609488469a03363c68882651b9d08766968d531aae08746a74cf9a3a646e2402c6cf23711d5e28d87570e5d04ce09981291b26360c12c8d04825b0e7c096804e84b7096c4028d8b04ae3652402c25f04c635fa12dcd931b5e096c6c1412d825a46da2e5c60104651536021919287f304b410043a78bee0bbe0218232826704a41d3826104ae3402027c04f07f204cc69682bb1abd04ce1cf91b707f2013c67f8121026634d46998cf905de479c69743f9809e0e7c8ea91b702420e84699404f87f2013c1cf854d19fe36148db42ef8aa2153c8db813305de0cac28c454d873e33fc12a91b702660bbc2a6820f06620cac84885f71b6634441338dce8a9b47646d942658bee0992027c04f07f10bbe2c6851d0b2646f2132c27d007a08ca027c04f01ae0e7c2a8854f04ca0bbc28cc2af06c50bbe8db8139026616342c981ff042a153c28c851b0a3a15040d8832f028a058c3b086cb0e5e0ad403385f10aa2153428c82af05b202dc01185cd0766107431c4265873e16442c687a7073e0b848db42179a1a085c6c1404f809e34741d08d1a809f0e7c8db804f23d236ea10bcd0504ca36ba027c1390266040c18582ef042e00bc2e591eb1b6e36a46838db91a1a013c1ff8e1500ee1f0c40251eb99fe0e846828daf04ca36122e5c39f0b22163436785cb0f4d479e1308d8585b2001a2e5c39f19fe35ba177c13902660e7c67f854d0a32146c2a082ef0d96474c39785f11b0a09ec7c7841d08c618e42e5867c9b0b36141d08d8285df04cc67f91b9147a0bbc367800723ce34346c151e78b1a14742c98331237928f62a785410ec2473a1fcca3d1afa035c1cf8cff07f235be16c80b287f333fc2a685910b1a15043d38d6f1ac6473c1fc813b08ce1bf437f8f1ea39f146c2c8858d0f4e35de367872e9adf16442c686d30f4d358e2c8858d0d961e9a51eca3d1ae60af468bd1d51abd28f668b839f19fe35dc51e8f8f05e635f41fccd631a2e153428c85410d9e1b2c3698d6b083635bc2348d6707f2111c5fc4a3d8b1a14742c98279036633f46ae8105074228f452e90cb146135de67f830b1a9e35dc6ab91cf04aa38543fe8fa100aa0ab46a951cf873e001c17982ad1aa6096c6be86cf1ad535de6a7802f073e33fc185823f10323e3470a820704aa178c2f48d6b1ade1b1c1794cff85a60b448db91e7057634b416982d1236e479c15e82af1aae35cc11f82d305a20b548e791b9054e46dc152858d0b221e9c37c830b10323e3468b8d771a9e17b467f51e9874236ca8f3c5510a9e3d4a8e7cd7d05a2473a8f2c4270e6e4692128c5cd04a2008a8f1c61104a5478606e8d2ca3bf18fc1464cff805e081a1d3ccff04ba35fa1d2c3a5074e35f28eecdbb0756357a6eac6891baa0eac6b94fd98aa2153c7ec4d0d9a1a099c1308d8a9a1b34341318cfea3b700ec04a51d99a2209846c751d78be21cba8eac3a11ab9474e2c8858d0eae1e9a8e8c7371c25473e2c68593239b0b4c100460980a2182236bc13304010bde36b82f6814b) (q (ReplayFast.packedGroup 6 0x3e1c43486831049408e08d9022a59f18a439752cda35600fc1f085ff0e5d40361b9900ca5971254854450983ae076429e8508a34f129c8d352c9892a1674854888aa58f0e3428e8345049a0252890c6a90901345e00183f3224122561ca8f588d371a6c3ab48439f0e3f3c3b6876f0a7a345a406c373107e210c44a8fcf1fde203428452c587e23d6a961c7150e614b06445859c9fa31d0c3cb8fd0a57f004c2ec4bb1949a01c45d852bd8c4a1cc2809d01303394aee1828340a5731d2c3a683a71eea1c5439752a1876e0ecc23450738e8641ca7e4c7431f911b9e35592a08b7f16fc37352b78ede142c6db52b59eae0afc94c52b3885a4772958cfef0c2a436c29b90d8a55f1e5c85650c78a5e431a854c8691f0e03740ec81d70a1a42a2908c71f07360d1c90852ad81be1a2c80a5079808a41e2955c4ef1e554aa662e849318c53c562738f14a3ff47fc44552a7a54e2a042558cb4a54f129c2528a8a82930c140a452a5849a46ba8dbc215236d4a8e03f81b0a54303c4259905d885a11f2775c6770ec113c62b184f0900320040d84b838956125464b46958b1e4172334c3d909f519762c7842d09621a5477586690cba2e0a6f9c68307ca37ca94ec0dd10c9439e07b90e6904b4a7441248a39096228a412c49510494a7e06e8825253b143423a489d913a20ea94dc073080d4a6621684ad17e11dee1ca877aa52f0dec114529580e2044a5c1c5d91eea2e0a949c5370b314a46213889f81ba227a8b2c7f71f0e21bc445916497db10b42588bec92eb15a44ba91bea51f0fc429251878d12461c7bc528d8a4243fc024841ca2973ed48a5528b82aa13d2944c15518894a1e008801f02d54a163828f44a5070734226443f887e43a283ccf9120f24a062fd8f90a4ff011c0b8527d86ce2b4293dc7350eb949e627d90ef1fe949de1f391a7111621a446c4c6d86ce31b28c6c15d231949d61b38c3ca4e70b4c059404d82ca01321a3c21504220d1a938c7051f7d490e17d9242a4df1bc482c526d86ce2b4a935c21504260d6a934c6f1242141863829060a4cf01a40a581b4a4cb0734722526386da3132930c36d1889497e2fd85f91fe14976020816ca4b721c43fd81d2a313109c8c452599f3e11a2863c567218d495e02b8022a4ab05e45725253817e0eec443518d838a4632894d12908c5021604281630369231626483548b7f16fc462514ba296008a7c4cf8903ad49461ca922ea46b1d2491a524f8bc6081a614c6551851493625a8c96a49715e426385aaa49319545f152478bde081a922c71f20d30e4417d90691eb1490e1c68f3aa41711249058754809b0f4c7b08f712272013288fc485223d48467f09210a48301a40d6523f872a0d6c1478bd2a47b1aac62f523b895e16aa91cc4cf06a9476e0d981af068a09348ed52378ace437a91ac69b242148ce29c8448a4630dcc1c68ed2a45f0a3c87551f18e3e0e448f8487da16221f2916c427243548ae25a8cb49e4f1c84793522181ba109c91052299ec206c2913c71f07223d621edc5fb07b51c0e38186f30bb148960a58338a44712d42d4522183b245ac90d521f89163d7290ec6831eb116de06b85b6a437122c238497d893a109c4be4e7b8caa29823c7c78f072a39ea90cc3eb096a10723d6c3b50f59485e1c683609e7b1e6479e42298e860d847aa8228a42b1f3408952139d06169c73a4fdf848a46ba72cc49d1fbd356e7b891f48f8f356c72c47bf8f8e1efa420c8410745484638f839b0f013e267c48110a41f0b3c086520d9bb637742d38dd6a4170ee436f8d44a41312f41aa520786e632a2902c7010ce61d82361c4810d8611ea901c187068948065558073147147fe7e7876e96f3012c5bc51fd80e237fa8fdd19907b547e60238234844b089419c51f78e421c6c79851f59f7e43bc32551f3882a3d841ef493f87de3dfa228c5c5127d1136226853308a10dfe3c8837ea00b104c80246478bf6191c33c51f18d563d628f7c0dd08e13b2e02b80909d2b3a5476542ef8c020a8c1774e959d2a06646fd51ed854a19fa8f5c24d06891dfe38f877e8b9f17142e78678a3d31b7c27151e785260d828f0c28f179d47761f98480a3b31cf43af51d58b1e0fac7bf50e781fa008a1bfc37f075912de25b90e6a3a727344e88022a39f074c06b8480a37b0eec7894f6b80b6025224cc49907763dac2cc51b98d561e042ac847d09020fac26f47478c861d1c33c5161894245828dbc20f0665431e863901321b546d67b081ac915b109c06e81d322d611c229ac535115946be1c68f669f6f1e147db5195876a139c292519385720ad43c042ad855e0ab41a2518d860205260c08148a25b145c0d75105842a08441a150ff8842107487ac5f51f2143a6270856b0f6d22d645a8400a1cf1a745f84fed830e3fb27e6c39b0e3e061c7e64f5b81ee3d6a872c9471292008a84dc95d12be008a829c3932181412e0f085490b59410607884b9225940ae25a85aa965719545954fd9831e0e640f14fa38d12122435b46338ad618ca763c18d0282008a524c52921d119263248a4884a308441284e5980764652271c563213504fe271813e9aff16446bf4dd58af246320efc18303bd373e3d1901897af0e3c5eb41578a56055a6ddc5270ac643fa6c9c1831b2515b60f8856c922f0cc448b4db98e86410238cc3030e31) (ReplayFast.packedGroup 6 0x4cae0e29196a64f052c5be531f9e621d6a7acc28f24410dfe1bf931f244116ee2dd859c89e302e405f8be3191e19dc2c084650ec20ee436f84f09dfb0dac655437f9eb232944e689d106fe3bf4655437f86fe0dac63e532186261f9a1bfcf59194a07dc1bf4f5996921c4c99383890ad20b743a48f59264229ea3a2c3890e894c9e3898b4918fa4cac993932ca6570dac655932b0d56325c2b492c9265b4ca453d532b8e7a0e543c0532985a62f8a993c56906e23d643a49320a64b0d9c61c532381da414a420d01110814c8641286ab192d371e6e38b9aa63f0a3c5f1531d8bea1caa063c55b0a9213141e780c708c53d0e2c086771e8547e630091f8a6370854108833ca443070c3a4839706c1342e1b98179244111c62138d0b08e14c6633687931a21365e06a84ab1b2d4c5e1ce80ff0f0215642ae84810a420792452c0bf114a167a36cc71720fe1cb42f986d8811f023c0d95271830205740d7480b869e055403a880a90bf217c86f46e195361b843cb8db88cfb1c142bf879d24e23c2c6a2875b0eba05a42fd84570e8219f298ac743262919f61ef90490cf94c561cf903f01454c4e37b875c8dc32c6c370930f86ce0432370c6e1261e4c463cb92f0a61f4c3c58d46e1873e2c6c0a98195001e028c3708e8ca61f0db4596530d820a0672985c4db1fe6137243bc7971ac621dc39950098f2a4022984c21504260d92200c4490d6210028edc18723b54c1e0c181dc835b00e40d64b958b222e52982c185184938b605f8e2ca4771e8c7764b438a5605e40dc815b11b60c745a151e780fe021c8c0c0231f6a479a7f7c1e721c1379e2c086771e89306e2ec8f750dde0c0c8c048a38052177c1fe84ef078e228c3104a958d12125c39b8697116e2a1e4348fcf1ef229de285876894d31c5c1a04a5b8caa306a51cc187068124262bc923a920f127c2ce484f8f6640bc01d817082371c5c1bc81870682406483f85f302350e067f78a871212241c3d1838114d229dc0fb8a39001e054c6f38a950af61d0c803875f0dd6296c3318f310e2a1cc41d38625109d379e1c0836d14d129de1c08a691c460db454a4a4d8e223c8a1c0cfef150e25fc53b41e98f4a25e20efcfef150e0b4452d40b1870207a40ef80b103c51d163c68744909f29344278099069a379a7f7cfef14ed4c0e0e193029abf19b43c98d5e9fdf0d9c534924314b53ede389878b21d93bf61ca8fef0af61e143a1875f0bf23edc77e8f48a23b44742ec530387263d528a6c4af20b93c9638b8f24901b4294445420b907e20341058fcf0a064532980c75d0e661cb430690d4a5ff061403f81b2a4f319843af52018a2e06c28facf6124f13b362bb8f6123e93a6637e8fb09a0f031406580229763063c7974af989ce13a42a985551a0d2a465488e8d063a3a62548c31b064e3b3232fc5eb0cbd1b5636a87808dd31ba4427cbb100ea01bc54846e9a4022be2052c63f0149197e277865f109e1ba2337c66f08c94bf612b8220a5f7450489e841ca523133c2d4504383ea16b277ac53120851eb63d6802300fe107241ec7a50b61141e32a84270aea1a2439b858907ce22a441e886b0a0e218c3db81cb089d3a860fb85ac9017202c319431390d23e1c0dc929081d306140f380e903b90c461888e9f06263bd2188c32306223a8297cc4330901461e2449186a5ef1a24852510f8372443c2ce52f58ad246fc2de888d0b391a7e2b8869ea5ab0db461c469f884e121c32a869f0b39472e0f78f82a32314cc2ddd191022108367d087bb239616ec10640b1836606bc02b803b01614afe01e85f7046946d60b291b4a3f30cc48fc5295892a42a2949c5050a1a101a7a0c1c30e923d020cbc5310a1a065c203525b83ee028a171c20f257e0b8a8a7c7170a3942964348fcf08e50d761b987370eda0d7486c50478d321cf43ab427180b609c404b43f5847a0fd27f7c73d0af61e143ae489f90d23e1c44f45338aca12842ce4501916e23044348fef0b3a0be4299850108dd342e68590a48ee3050c0b54475894e4a52239c47508e6142c8a7453d892a4a7c44592d524b511de0ec81d70a1a143c29d853d08ee411c3b85165892a4b2c8b2888b25254bce06e81b903a61fdc3e990a48ef31d243bc45dd804e177422383fd07894a9e08192a7196612a466a52f18afe1bdc803511b89a6446a977c78b0b594bb60aa88daa5d707cc7f652e981a24072284c3730a114b9e0c3871725c5473e0ba8521239d03f607e92b2a5cb26e4882c1870e2e4412971cf5725320b2416583448dab18ac3128ffc8a133f3c7c385088cd7130c318866b0da94b863c98e06a52707640eb850525254a7e4348f87253d45963fb916510de140423a525b8b3a0be4299925aa153159c2ce5059892a14de854888b0a6d234637d88d08d6b149c35a4149838a0522278c52709e1191e38d905888a7114c32346338a5218ca5f5c38d17d53d962b78f649b67159c6d941c18a5207027e9c52b1fa53eee9358fba8d97122436552df8c4a1caa96ec42f0c9d4b6e31b841e8db31b6438451378c3a044c20380d707ca142c89b8480a5b31e5c37b9018a5af0dcc3448842a3df0dcc651453781ba125496482f90a6e14cc28081d722d647ba92dc50524b54b5629b859ca4b7037492d8472a5a71c4c968c6ab1129209606e8495259216741b8888b0f02)))) (q (q (ReplayFast.packedGroup 6 0x1fcc3f6829103a6219c64b80d7089610947a64107816a01ac5a481b900a62b8c0bc86df14f6041c64f81bb191e15cc05f82f71a8a3efc1dc814b0c6a2df43f988570fba1fb414881d3033a219c64b80d70a62112c1e08c85084a3d2a17bca7b0376323c05a805315c632943ff8f72837729ec0358b49016a041c64f805315c605e436f8ff3190a14c40dd819d029610e20ddca7b00d62d2405a8107193e1b7c7f981b900a62b8c0bc87db20223e1c44787d103a63dcc64b80d7194a3dec2578fbf07e6450c00141078372014c57181790ade0554295819d0fb61f748088f870b7a3da444787d100da2df42dc8f73192e02e464783b9194a10b42bc80f5895e118a05ac06b169206e40298ae302f21b7c53d80b501ea327c0aa852b033a1f6c3ee8f870b7a074c083806c81eb29ec36f806b0906014c0a78ca50aee16ac2d480e38f4607ea05ac1b900a62b8c0bc80710216042464281d30fe616f40368c9f029e3fcc6528c8f264e3efa036c56f02aa073a035c6df14f6014c571806b090601b4034807100de321446b8b9a80db01ac24180b5193e038c53d806d18fa03d465581bb194a15ec0f8879d0b5d06ee07f8b8281eb120c0298ae30a56055436f813f194a03d44c18cac827f07c4088c7a30b6103d639b848300a62b8c25384a1170648dc6428c8f085a222c4478bf11f9e4044341910c80db3bf41cf806b00a62b8c05a8c9f02aa038c53d806d194a08142508b83191e03d407d842d1b1613ac69c8cfb0076474a036c483223101ae0358ca500da31f436f90091df9005e00b914280db07c436f902880d7014c57180b5193e14ac0aa80e301ae074453d89cf139616545f78dbb111e225c2f59011216222946478009017202f405d8be300da0814088807100d60f144298849037605dc09f87bb210a0c3417b411180a62b8c0ce8175200501b60298ae317de223c80881551b760ee4295856f0dbe273c4e5839f1e8632ac3fc8cad0e6e01b40ce850f02ee05ec17687af10760dd2036c05302222b8a004c10f0b3e01b4038806b037606f400448a580a62b8c53d80b5193e2fbc446886302aa14ac2b788a50ea62f8c9818caa816b038c06b80b501fe360a0a7c4a70942053a6c1c05315c6329436f8a7b192e2e0c9858f73112e42c46c18c8f1fe611d46424d8380a62b8c7b9889721622234431888b10d202fc21381ad2436360c08783b907ca3214034841c88731b7c46340b581c61b7c4e689d10aee35147df8049016a31f46d98cab1b0a4b5205ac4e50b2627344e8836b06ce32ac61c8be303863d143a18de70cc6157c05a843901f6419a6d9c1f1203536160b091008fcb1f940cd462f83e22dca1e0c05315c60f941f58c850a623962148c7ed10ce1fac853805315c606b46478ff3190a14c40388491052106b62b980bf243d038e07181ad18fa4cec1e0461b8e261e2c8b943c181c606b463e83c109e31e5477e43c186d60d9c65590ad187106b60f881ad06ff1e8c2d641ad83e21b7c2a481dd0f46428a088c06900e201bc6e38c8481c7038c63e837d228a070c08881e0829f323c7f98c84826b419c7fa411198fa1b7c31740e380a60e7c102905280a74cb40299324813b06e46d9408b8af616a437b917f062e059439687330e2a40142fa84571e2101ee0fa8e2280a7014c652807b03ea4cb41b58e23195501ee0298ca5035a4cb41bf8cad139e272c53d807b16920dcc0dc836b1956432464f808b01b6036406e8c97095e12d46478c85017e14a41dd888702b2053c3d78819193e323c64283bb0e8615ec5f1862d051e02742d391fb1e0d027671b90791d81022e0dc848303ae1fdc3e98111017e2f8c6d78c8e80f7014c7ff8ca480a70dfc65681ad09064cb42b4859d1116014c06b8509169203b42ca80ff01f203cc26e837f195a06b4241932d0ad21674445805301ae14245a48183231a474c0b180870361014e996837f195a13c453d8d8516920dcc0dc80531b6632aa029d0c9193e13c453d837f195a4cb42b481ad090616744468f6911163e1c4e789cb231a36145a481b91faa142480681d51086014c39d873902ea05f403d81350116052c0d8408b8a4e15a441089750b7200c404f85eb255a1ebc3e580e280f70dfc65681b9265a15a40d684830b3a222c80687390e76149c44790a7139a273c4e889cb036641440d78069011601ec642814b173602742018407104217ac1e0861b202936160c181e71b0913c62788b492593060c1c991449b5f1be46f344f182060dfc656932d0ad206b4241859d111a3da42de888b1f0e16541cf81d106e606e40ea82011b6605d42828cab2192327c86b932d06fe32b40dc8db3195615a4410897516fa16e436f80b9191e0ee47a18be2835b4cb41cf837f195a27344e8933d194a15a49948a7b267e2d24100837303724b247098db3192e1cd4655918d2192327c796888b111a3e1c28488431ed2075406b868309e205d49988daf1c7a058c0d6533fa65229ec99e8ca5268203fc99f9331a662129c6425341a65229ec99e8ca517064cfe1c9933d194a15a42ce88972162060c9948a7b139a27448c6914501ae4404844c16321114cf6996836b223232aa99dc57b1df94ce63cb8b7ea66f1bfc8365335a12645fc18b8c8f26670ee40a58634a66312845c18f57191d4cbe1ad932b06c14cb663e82d117c5) (ReplayFast.packedGroup 6 0xeb20c9c0190042064c8ca47458e261d124e5c04907b9260e22b827692f307d488d48d789ca45fc37b831707a61d6c3b886451135229e0688c0d15822f4c53088a582a6380a444c979209215dc0514887837214ac9764857a2fe1bdc2bf91992255209e0a988268dc30e7c05181f10dc1214e06e8837a53e4852413c155179920360dc88da8feb45b46ac8f0a8fdb0d9c5e947598c8a1d623f2cef5180108368af8730827b04f410647d384ea2c42336c03d1a39188631088a700f104ae3368d10810b4404444407d8306021404781b3035e136403e815d02551eee1a584048f533e3c27f451d830e1472317c3731085167e76f8edd0d623b8227ad06321f20d7a239c7fb11ca1fdc43780dd0d1211ca278c4b51f262fc20e9c1d30c6510e6102820103064512201c71720fe342439643f3901a2fba1e0c73f22a10ef62c086771a210c360aa85b8852707bc991429186e6432a111c1ed264508868ff8b7683a721cc434911e83771e2c0cbc71322e105ee0fc837e82ef15dc37f8d45263a3c5a0a7d32900d502262b7928a80d702240358a7b00a62b8c0bb8ca50ad214bc25384a116ee3214647888d1ed24a2c64f814f212608820bbc089090601ac53d805315c64464655836b18fa1e8c09f8f0b16921fbc64f408982ee022463e84f1001105de0448c7d264a022463e800906d61fa465541078a621bfc17b8ff102960ee43f240b582aa14ac7b240898112002405a8b49032e041c53d805315c601c40bd410794f6014c571806b0fde327c00481070fea1fdc85390110fa605da0cbc05315c614c40bdcc850f463d1a0bbc05315c605e40ce814b039a192c143810f0772321406b80dd080644d464b4107801229ec0298ae300d61fbc64f8577037205e43e881d3192e035c2578f571a2e3dea044ca7b00a62b8c03580b516921fbc64f81b902f2002464780bf01123214298807120d615dc0a58ecd1ab64832044c0b5169229ec647805315c601ac3f78c9f001215dc04480bb192e12d43d185a8817702fc18987cd104d022605a8b490176041c0298ae314f601bc5cd8069191e01ac3f78c9f001206ec05f81b916fa1f9c1898c97096a090c90c83eb0112033c27b8e32820f014c5718a7b191e02d45a4806b0fde327c0048107037502ee53d8c8f017e15cc0298ae300d61fbc64f81b902f2002406b81d30fe61fdc2de88630fa62df4087814b0332192c1dc91411eba493472740b5801201ac0298ae314f607c40e1837d201607840ba80d71b6632ac2ba80b5193e055429584f51fa621e403887d3190a18f47998c8e816b18bc004c06b00a62b8c53d89cf139632942b4852f1ee622347b4928b193e02d464782910526088c61c815303860df40048c851fe60a1c96a8cab0de21d0c791835e80133dcc44b90b1111e4044853852f00e206740cd81750a1a05dc0bd8197228a100c2f080d701760022111c06b00a62b8c65285690a5e3dcc4468f692516327c05a8c8f061a088c0a582f6861b01ac0298ae3194a15a42978f73111a3da494586ff193d088e035805315c632942b4852f1ee622347b4928b193e02d4647857d111e40448538a7b1fe63214038912e817702f405d87a91092088a17bc6ff118d0a4e05a8c8f00d6014c5718ca50ad214bc7b9888d1ed24a2c64f8c7d06ce30e463e857d06d632ac5f1867725090a4605a8c8f00a62b8c6528f73112e42c4447901111163e1c2978a7b169205e40dc87d103a6325c06b8f57190a01c40ce80e3839a045205ac06b00a62b8c65285690a5e3dcc4468f692516327c2de8a7b017e02d40718107237d038e035805315c632942b4852f1ee622347b4928b193e038c53d9335016a01ac0298ae3194a15a42978f73111a3da49458c9f044332ac37f92d4820f054c37f8c3881c72d2421d805315c629ec64284df00e2038c08380390005041e5a480e3004a014c5718a7b190a01c421d84df017e38f46ed8205013200ec01f803d073e09547198e571c8e054c1de822106fa1ff4729883706e9038e53d80bf0876137c0298ae3194a3dcc44b90b1190a01c487180e301ae27344e880cf1d3a38f4102837d2289038e53d805315c632140388015001a024c00140b594f602fc21d8ca500d6014c57180b51692038c64284df00e2397c71080fb8072024c00a80ce81c701ac0298ae30ad214bc7b9888d1ed24a2c64f8a7b01c632ac2bf8ff526663fc2071c06b00a62b8c2b4852f1ee622347b4928b193e29ec05f843b10c616f44e689d101c614ec79583b917c613fc7f8836b25aa31f40b4837d21d60a4c76380cf20160eac73440e3817e070c4e689d116fa052c1b592d517c63fd427f8c7d0a8e0ee41e9837d06c20d7c7ae82930602325c74e91d301f6451205aca7b017e10ec035805315c632942b4852f1ee622347b4928b193e16f44458f8703a206e486c91bf03fa0dc40a58e4301a248bc7fa406b80a62b8c53d86df00d62d240bc81b9016a041c0388c8501c632942b48f73111622347c385bd10c61f440e98c9701ae04147ab806d039e323c64f814b1fea13fc2bf83b919561d4c22640e394f6014c571810700e2321403480b500d62d2436f8291191e18f40718f46852306e40298ae3017e06ec64f81550a56221c03683b90fce48641898c96837702fc2b981b900a62b8c0bc8d451f7e0ee40a5863516fa)) (q (ReplayFast.packedGroup 6 0x172c5964111821a04445f28841071a01f2088ca61021a2f941c6807d0efa2b040bc81110fc91df638b851d05e5172e1c981d9074620fc0f48c15235a2f920f4cfcf10d21a2424b92b683770dc40dd8c2b03d21e8c08683730b43168459641e983d20dc40dd8c2b0b1a298425b85cb165a0dcc0868be503ee1c5c6e78ac10146139437f8bd302a60b5c003834d00de3a943e38e108b9712dc0f885c3821a16865f284f30fd912de53084058b5a15e481d8c0c83d30dc40dd8c2b03d24c8c59683731f4907a60f781f9165a04341b98be5119630aa0f0c1e126462cb48328bd303d230ac389889517ca0e2615c91ae83d34c8c5968373021a25fc5f241e183c22cb40bc81e9080a2f4a0f4cb2d0b2a06540f48c2b06e604340518be50dfe1a920f4c7f903fd07867fc8be483b301f45f241319e8e12d468b8c0c82233e1c42181d90d06035c06e8f51182901f603e818715820d3c1a5808f8262001a03ed14f1e4a001c1a48bd2808301040f0807d0c7a170c068918503d219fc04781110b42303c3c8856d0b5a16c45918547096a12dc06e8e7707120afc3be45a1817e391471f8791185230aa088c67f14b2298c52f87911655023e31e85c3230a07a433f808f14b2297c73d923a811f18f48c2808f1b26172a047c63d03d246140478187036601a42d08111096d16862d08c0b0177122c05d45a181ba1a2424b8836896f19fc60288d51825023e31e8b2080fb0784020810d00fa023c3d28e2306d618f40688a611a1212dc81585ab182a120c266887b184d12de530863d181a02fc2a285a110b638f424584b718291e960868511011a15ec1b5843da05e2f92047c43d0f4a0434047818306d6388c596408f811e0bca42dcc2714c23474606443d821a40cc1b59001165901f60f0804100fa10f43d2d00110b501f602081e1087a043431e87a50af6433c7ce85ab132e265459780b300fa41c23d2c1e1008210f40868a7b021a0dac8708b2c887b043431e843d181e3e741b58c0c887b043431e88890af610f433f87a514ae2e043c58a7b86d630aa52bca6314be39ec3c58eec8f4b0434444857b087a151431e87a5096a0fac23d82bf17e11e9633f87a5114e235653d8c14914f122c28648898b5a40ac28885ab09061e2c5318c170a1b0374979850d08e121ee1b9847690b714442bd88a7165920f6430844e8b8748e42e14111896a04422e1c63d099e02340d9928d0369167e0c180ed03b911de344847301ba11da0f0ce231802167c086837f0f4615e45fc81e111aa2ffa2cfce2306d630020f0c79f2236492c43d8a56827f070c7d583970a463d040f040418082388c600813f114d087e07f9052808304fc086863d107a010455b88890af63e748158f8315862ae40688a310d1202fc72082bf1c56037454d8fd9156105060bc80dd06e611cc0ec4041907a18f409f810d00823e0c711836b01a21abc0868c0d14c202fc1798e3906962f94098cfdf17a5034e7ca821e808320f409f863d0af6229c68485a11ab215dc60e8155181a15140a08131182a1224749804101a605b2098c3eb026105062bd88a71a121e2c31e85a11ab230342bb85450a86050424490b31829050660e8155181a1abc33f8edf1c7a3a4c2238ed510b601242e085c30c5605b42cf814117ca1ab46c1c7170fe1356660680d114c2347625190549a1318f46068b8101a240e453048a786d6043241ec13f107922261b58ac0907b10f40868e230f4b0dac613413f907a18f445387a51112302c09f87a3099e034481c8a5e9113229c4448d1d1a12406c31e80d114c202fc3d18e449a3b22243d28655203618f433f923a9a1334248e54889914e15b431e8c0f027e1e8c25a8c050d123bbc1c382bf20951e961cf87a5111129ee32a8a7a9a2f4bcc60a48a7a0360e7c45387a30c7a22245c0867f14be2964595ce7b1dd9229e80d863d0b96229c590cbe5020603445ed90bf1c8a1e9433f924914f5172e08180d1165a172c5918e450f4a19fc5958e3e914f040c80d863d037225fc5908c0d114e052c0078b7d0aee0d543f3902b0906342e1898c14964318f480d8b209957003c74d4b21964202fc5fdc36d17912c8608180d11c8a1e941b6867f17a22f2488a8a7a956b2df4606483d956a388c6558a57107a2c846858b7317f5342e3f786df1b9e2f6241eccab107a342c09f837f0af21362685ca5724961e9443dd03b17f120f643d8bff097620f243dcc010d5e04fc3d184af10f534262a48e50995b1a2432a8f1c9957388c3d1911b203e30045ff887b8cfe21ec5fc4ca582f24bca64fc1550c65325e0c7871722a9323e1f3868901ba3e6c3e84c8582f22ac496c8ac098fb2b046138c1d18021b2c60a4c399c460c5c5cd4be383724c845be4b9b83f60e7c05143f5a09213343188e070aee1ccc28f83f496f714c45bd4b8387ce342a32bc0dd09220f9c0bc86571de92d264e5912303692c4605f8e2a922b44e448a43f5883610842ff8f1e80cb01941fa48b58a520eec24283e711692b8e3998169200921f60aa80710c6621f48c74a7b82064ba2263cf0b1f7e35142fa8049200a104c26386388463160411846238e2a188c39849d18b1e14923acc29706c9146e2bf84e522fe1bdc18b87330e5a0ecc2fa8049250e146c38a87110ee2176486a875888a31cfc7d78450939f129c8f449cd86f2) (q (ReplayFast.packedGroup 6 0x2f0a28dc57b0e861e5498944f58af61e6472644718f0a4762202ce23002d0f0600b83c1229215ec711879508e204348c2817b03e21012238d09d20e10f0600b847109ea04342d0834b069e001c1e08795213a146c64b8b1b104e003c1b9838d1d4d16be3ca909c8b431e5423883c1213a146c413800f1d4913d6711839f07824b6405144f183f619f45cd44b79e4e2e1a252cc9703f511c61e08471021a02cc7ef8f8a88e30f042bd817b146211c43708e2288e307441e08103080910f62d78f0b1735101671192d917350f060c39185229e02ca178c6f3078108be0c3914e83c31e5427e41d98bd616fa083c717020d06ee38b876681630adc1a2401780fa005a04dc55b08c101f6058807d1582026c596817917ca25fc5e991b30d9902c603e8ac101362cb4865837117ca043414881bb18561a0c35581d9182a078429e8a6081372f941c79021031e01f456085690a5e1c5c2798bd302a6170c0f6834501362fa442f409b94c201f45f28b1f1581005e00b8c2281071bfc27f407d97ca01f459681830106043438b809b06820bec3f6409b80fa0e64596408380fa2cb40c18993132202c203ec0171846026c276808314c23cb44458f8710d22f9403e8c15092a14f49658683037604341178c2b253a046c61342698e360c1c1a0411b8f42046a117cbe50136005c611808314c23cb4445807d182a4b2c29e8683037604341b8878d0efd06ee1b99227185501f65f2807d06f2026c00b8c231e5a06ec4478811111a3da41178bd302b61ad418e83250dbe1c5c8a7872f068a001c30c823904d108be1bc8f6705f60d6c83182c3058212042ac84f480fb026c00b8c231e5a225c422810d23e230ac1b9838d00fa0e8a04dc08314c2005c611822f165a0bc460684a10a66222c6858c1d013630042728be5030e360a178c22f165a307404d8c01002e308c2b4828702be05940a5857d0796020c5308993132210142ce92f5111602e47c3886905e2130c2568c27182a14f406e88650d0630ac9138be4880b020c53080171846264c4c88483095612543d68c27182a071c32e422f9b26043460e822f0fd90bc689387ac845f005c611808314c2060c04d8c0102ce0a1c0d88c0d00d212843ff85328137020c53080171846469c04d8b2d1b26060c00b8c230106298444b90b1094e08bc0d88069261e2f4c17b8a61231e3032117c10d02ce1fb2089c16709fd026e00b8c230106298444790a7094e14b427281d10376026c1008be50e2e453c00380730226186430e907f0f42309a089c4071b120f944e88c148137026c08941bb830e2f92089c7b317c9026e04183f702ca2f940c3902f0e2e4b1a041c083013604345f2811312fe0de40d0c187109e0c145344083813604345f2811312fe2f4c0c3801718460684600808325d640bc11782f1026e309c2528ec906323ada0d0c113011a10f2098c62f1f71044e0f9809b021904460b382f681a7060c0f3900281372f940c3838d1e4a1fb2047c08f0e261e2404d808f0f121c4c00b8c23219645cc596408f97ca30ac00b8c23032a0e7c148845f1659005e0888131021a034c53081f51582005c1a7834b011e2f92083c79f0ecd034e098810d0222040c0838b2d03f6034c3c5879f1856309c0cf8c15022612a42518c01181a4b9c5f241138206041c59680d3026204343c58c2b037606843f387cd022207ec0dc879f184e067c60a85a70226303406880bf1e6a463c5be8e5301ae01a40a582bd209a11fa089c103020e2cb40698131021a1e2c61581bb034222dc3e681110f3e309c0fd836717a646340cf8c150b4e16944c98991085a044c34186a30d521adc35c8fdd0ca21864397846108ce147c02290cd1ef5044e8a680fd216e035c07b8113004601a40b1904c83431e2c615879f0206172a0cfc49710f5034e0818107165a06e4098810d033e30040698c1507ce124406e8405181a22ac613887b18561c4c3a481a0880b037423840d3833e300408181311baa3034068849d017e398425d8c270cfe399432982f304aa101473386b11cc609d413d827f1c9639246ee80d30c11101615e81bb1ca9067e0818107165a067c60a84b509e216a42a282bf1e99067e7a388a7181904c608887a303e207e40fb8b2d173629845608c851e161e940cf81311801067e24181b90a622dec41687dd182a16f42578ab48223067c5308111096e1e8c086419f8082446c613901f181a126c1fb819f0f1630ac0dd8405182a12f41aa8c1d07763b544e591771d26073471e440587ce22a48c3887117ca143c3fd84f920422cb20cfd01f181a446c02083f722da16c460e84bd077631f45a48eda8223040c0888c270f3e12da088c103008212a43be86af073e041c25b8b2d0f1606e461581bb10f6305408884af0f9a1f9c606918f16fa01a4038814b036a2b02083c107021a067c0f58ac1002e0d3c5f28c97000d067e083810d096e1e2c3cf8c2b0376172c41f8790820f29843d181f10809005e2d080170f1630ac0dc817906e616d200bc7a50fda3b3c00b81ef165a06e40dd888711b6307429885772522300200bc7a51d4a0654530819f0af23d1c6ea85a918023054241807107ce041c00b8e10833f298460680d1033d1e960a5815302aa2f4c1a98c1c8f230e8c1c981d88efb29842d58579181a034482a45cb8f4604346138a610222) (ReplayFast.packedGroup 6 0x674034806f083e18dc4b1416f811e16541718013004224143e681fd02da05bc10b848d12aa055474d88371a761e0c389895f14b2064a246c52f092a1654482859911163e1c246416f8a5e12542cc888b1f0e004c010816d0b2a07f400c809302de12360bc81b90fa105be4a7895500e205ba10bc4c3075105be0aa8de4811f05bc047848d0cde326c2a0818719fa1c5c2ca83b300260edc01085c7071a14747928345046a0b74265919b036205c48bf84d1042e0b843e944d192e2259c04e896e8997326c1d980211afa213c8bf82e10f4d023e047859509960b740ff44cb802619bc01087cd02da1654246890502de0b8c2e885cd09a2120c265859d0d5a222c4468f6910ee26a449a8a1d0a5e05e4148881f02aa02244f9831d1d2e25fc4e549a98d124b5c74b89a9126224a40ad897f123926a60aa815313d625fc4d44877927628848658179147a2ada268c0130cde00843e6816d0b2a123448282e30ba2173417086ad10ee223444785bd202213442498e931dc21a244a9893a89a324d450e8527037205e403681552222067405c80d700d204ea246c595011e19bc482816f05c6004c0108a5f14f62b0448887cd12aa05b40aa883709a2132c4a7848d1d2520de4b082e30ba21734356883712b52b061d983b719fa326c8178fed129e1504034893d0a5a12348d48463111e132c853895b156b18746c44a7b811e03244a04a5f811e05bc55a808f0cde05bc009802114f607cc48887cd0a5e25540b6836d02aa423452f8944956b16544a681ff1936013c1b3894482df2ad433782e30ba2173456089db13b205bc35683b3029e2764561868922fe26ec09889c495870ecc0098021029e2764344917f0f2e160495789c502e2298c4cf4ac1956a19bc4ed809d05ba26ea55bc2dd13fd2ad604780130042007400c90e494f7258417183b30026174401085cd12be24bc8bf87970b0205bc95786ad12b625140b8868914c7056c759466f811e1fe41f187830cde257c530c36b129929661b6894124862512337c3e30f061fe42c8866f19361f3452c8a6106d627aa530c7cd14b2004c010816d0a4e3cb44468f6906d624a41b680891346297e36f8b8494b327ec49c8a1f14af432c0bc8a3c8f9b0ecc00980210afa3fc43e68a1a947b0e8440f4a1b8afa13ea337c7f907c61e0c33749b7872a1d242c883b709ce48bc2af466f93b2048e1b589ba811f4c8c04787490efe3fe4928897a811f023c0f68595076e139c6c582e30ba2173435687a70cde27fc4f984930d123c6c0918feb137519be1db84e71b1607b42ca87a70cde0dac51584930d123c6c0918feb13b119be1db84e71b160dac517408f876619bc0f6810d076619bc0f383b709ce362c1b5808f127121de5bb887692a7054c4a989b694330dac4ec4a1787660edc264857908c528563a4877f072e48ba509ceb31d2e279e2d38eae8cf7032433d49958afe0ecc0098021132a13ea2cdc48b0b3527460098019012600848b6816d13a2077c7078a0293a30ecc0aa8e911c5e0eec05f8900939726bc34489b693871254249890a932b26547f849a7a2b2260488f440189262fbc44790a7111a218c2b1852d07ce109c1dd840124ed2656382816a922725a4489466f89960324337499382aa39ba4c8c3b3076a01a403892db13bd25a6038806f12d126263c889d88933149c24c498385c617442e686af0d121ab426d8f1a92a70ecc0a581550106288246ec8dd09f124be1d980130042007400c895522fe426a482c5690aea15bc41348db81ba2c4246bc3bb02aa3aaa46aca21145a1b2c50448ab8fca27aa444c9e303f2240a43dc78b0f3e28b2422c845236225e45064877a3521674495848309260ea449a4867830635fa432c3b3143a45fc515485b899a0ea242bc8431e8e2812422c9031216210e3cf88aa89a313441d44841876628848bf8a2e904f0ecc41348378d123a5a413ca2722fe286a3f6c7130f123fa23f2c3b3002600843258d450f9b1bfc0b542e38f9a0b8a3d6c717104d1e963a1877e8b7f1c5c8ca42e38b7e28643d2892f05c6279c50a829112a6070c4e1838f176116fe50a87a5125e16fc4a987ad142e44947f145bf8e921dfc1cb85be8f9b0b8c4f387ad142e15ec3ca8367215a269a3d6c2e306d6279a3d2c7a51385044e37f81128f4b0b8c4f38c9b009e0d9c4d3477f8b26070c78a45bfa1d60a3c4c442e393861dfc3cb82e321461b7c0c3892f0fca254c3d28a130fde0b7448242e38fca1f342df89c30e2e1eb44d387a5142617442e985cd0b8e209c50a82e305ba1fb2413c58d23291fb62ca81fd02b628f464d47e58f22270a3e6c77f0f2e27344e145bf8f5a1e9400985be8f8f09f495f477f8efe1eb64bf89c28f4b0ecc3d286ff1fe2151c2a4817313111e4638b87908f4b0ecc8bf877f8efe285a3c8c593031e46523bfc36d134d10de0dc843709f11df62aa854f0a491d9e2bf8ff08de739f473c82611bc11b862bc85a88d6b15ec2d4467d8f161caa32ec6f910ed112e433844a8ca7215c1d9917e8bd7054c74645cba0ea42422dfc02102e113c61e19014880b1a2454343f389261a241f943c1802e10141e0879d230a4c5221ec1f9230a13c42bd879d087a0e7c051858d187245fc37b804911ae260c3ad43c1878216fc00b45c3817e233a2dfc10d0af61e5485685a186ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260494a41e98d060b8c24a853d12a2257c4b0873702dd033624a80cd12be0dd451782df13f60dcc29b40cd83d203321bac7130f121de2066c3bf019907a624a81e90a6e42a41b9888b10d20dd416a897d130a25ec17f810c86eb125429b837305be278a11bc0dd03d30b544a0416f8aca109c8d18a870ed2222c28185988247023c00c801d0202014c2ca82e307660ed409184d70c62107c034816f01ba1d3c4978951092a1ffc5f7416f8e9e12540b78951125e15942938599017e225c858810e82df0ecc8bf849502de02ec505416f97ea2fba091c4950752048c06e816f1ce1048e3a783b3002600744a8892f129e0eec0678fd6811f0b8c02984950b2a0ecc1da84db02461d3c04780dd12a2256c497909708022fbc4b0894f11221a2420d88bd1c19023e091808f0b2a136c00c801d02020b8c02984950ba2173411b8e850f061ab4741868912c207a450842378b2a256c50681e98402166a091c08f0b2a136c00c801d02020b8c02984950ba2171c33c81230e261d240f48e81046e256c5068565104908de24a82170a6e14f41b8921c842f254432a895e83d3125406e895112b6257c44a86830a021a5a091c5c70ba219e42ca84db0032007408082e3092a085c1ba87a71e1e3a1406e895a811f165426d8019003a0404171805302461fe40f480dd12a2256c4b0808f12bd07a62e385d10cf2125474082d11aad048e3cb859509b6006400e810105c6014c24a87f9024603744ad898312c1048e24a8e8480fb002417181e9038608dc09182df00fa1d0c0e1837d06c20d7c2e980210b8e08a46b1907b061101f65178a0f1456109c2b291a50e6a05cc03e43778872414a091c3770b2a048c981897a86ef00240f4898886eb28bc3d38983145508de0f482e300a612542ca83b3076a1c4c3f6908b10ce3fec26d8a2b141e24e4341852f134e140435c8a070c32106a11ac637012107a63a785c70ba2055c33c859509b60b8c029849503d23b7c6a982d1142a1e9c77241e98b2a055c26d82e300a61254009801d03d21fe40678235141a28441d58982846b125405f8219875639820f4c1e90b2a081210bca0d0f4e260c50841e98e9e171c2e881570cf2165426d859305c6014c24a83b3002600744338d9319361e9c7898f19019e398422389c082af1e4416a897a819b0b544cb405380a6242c16f88ff019a23b40ab890d013a0efc487415791f623c41c690ab2631033647f80cd121a4c0c47841238b26408464d8204819b0da447d84f311e5014e1718903090e16542e885c70d5e136c029890d0cf21954047890f0ff23b7c10088670409023e2b291e480a70b8c48184870b2a0ecc8bf81df212e243c4c180530f2e23fa029c689026223c498188ec80130b8c1d9808f0012014c4768123121a45fc0ef85630a4e055c47f80cd1386242c2cc888b25ae425c48740cd8b02004c00e8cf9263203320abc08f0766048c486917f03be160417180130ba217342e387f91f921e5c9579007121e270c48586ad077a23cc36f8689046e138c1918efe8247023c091836b11fd048e2b3808f00a6165417185d10b9a1fe448788fb0246222c0ab82df0d5a242c476801300421f340fe816d1351055e0c38c9b0aa20ed438b877d02e623c2091c08f05c646a4480821713861672029c08f076e139c6c5890d00a623ac2979237111a3da409188f302ae1f340ef412389e623ea029c593193623ea004c2e3092a023c2ca83af002600742e380190012048c080805303d20dd406e890504020e7c21488e9037214f416f85370b3a443c1bd888b02ea05f40bf889f13b60ddc2158c9b1e4a453c41d89cb12e208d43d782191a5d10a604780530b2a048c1ba820103d20b7c2ca890505c6037424a83b50a7a1a248878175029e1c5c64d877d0aa205cc69a43758b2a023c091805303d20b8c24a80130ba2008400e85cd003225840b7895b0d5a1a242808375120a167444b90b1085213746e58c9b21c910a635c86b70c32194468d8069022a02e495089410a8e15240b943758b2a08020f4c7f9040105be2ca82df0401014e09182e3092a023c0098021003a006402980dd21ca004c2e387171936061c817914f071a476c6ae8d67083224f47928d6b046a098c6a740538032023c00e812302020b8c6968c9b02de07a44ed8d2d1936125429b8e770a7a0dcc34489bb0f42014a0f4c5950e261d24482882482df0064047801d024604046968c9b002600848724123876e139c6c5879113b2364c3c8812280130edc273800902de362c49c836d123a13cc492416f85c612543e6893117de222c7c38013004205b40478595003a0064080891103fa037496581b91cd60dc43e8815b02ea24747928924801307a404780130032024c0b782e3092a16540049021040a325c4b4800305be1372004c2e3092a165400980210f9a05b404780190126002435784dd137a271403881551bd50026009802102da006404984950b2a00244de89c500e205546f78de50f4208120f4c16f042e1e440a7852f05c612542ca816f0f2212344828599111a3da44458fcf011e08143fc839f0f9a0edc2738d8b03a2276c0f489890d1214bc1d7873722c64694387870d11ce27141ba842901121b8c44e448d82de1e4429782e3092a165448287cd0b32223c808848d099705544e2448d8f220ecc1da900302ea) (ReplayFast.packedGroup 6 0x27cc4ef86cb13c5088604b80e1020f0b8c02988ff01ba0064035801d020200241d981071086216c4ef88751cfd038602980e10011041e3b282e30ba217344f986ad0d123a22070c3b31a8a1bfc4d1917f06da27ea04bc00900d60b8c00e80190f4605ec75085a902021f942418097070224c40dc817901c2210c7a38a1d191e280a070c0dd002600740678e2d1415025e004806b012e05ec3d18ea10fca0dfc2e985c711f6373c16f897f05a210f43844097802600243d18ea100421f940b685a909060064035801d02f6040417180dd012e033c71680dd132624b204bc2e303721d9400485d10b9a210c7a386ad012e24d44958c8f02ea1eb4492409781ba14ac0aa882d1cda1a2442b405380a600242c680e119360e7c03582e30ba200742e38019012e1abc0eb81070202243c1a480dd092e28bc1108a110cf219547408e870b4e39ca110c90f1276004c00c82210982282404980711bbe169c6f1422183f639c2083c6af0ba2171c0838a11099234dc50b91190cf5041e49d8489020e133c3f286af11a9041e21d893b0d5e004c2e880210b8e446451786790fca05b432a89531d59025e2c68c9b0766004c00c887b217a24ec516884310b6041c5088a0912e2025c242834f00ea195c48784d31e16216470b4053801216340708c9b00d60b8c1b9822106d6014c5158865126a1e5484e8b43135d014e2c68c9b073e1e7c42d810706ba040c269805322323c2c49c8a0712de202c50f435d90b6210c1cf8349121a24e45078b83140d088600480e10b1a326c1cf806b05c6067c1108349121a0da4479924311e10d260fd8e2284430b8c1b9800901c21eb40ba822106e613e219fc58d076e139c2bd916884431a241d983b7076a1fdc3fd886f11ca3b9c3b6850b0e6e36dc2418489091e44645078a07203e15e40c9d19b08390386004806b05c6004c2e88021003a173400c80e123a6075c4ed86ad03261e5450c420b892e11da0c9c3730b1a082c492819302f21c2c77388e30c2a13e2105c6891dde067c0fa88fa83af3edc00440e181c21e3c4ed40e19086270442d89bd090a075c07088fa83af216c4de884313821e7c4bc84d307661f948de89c481c30dcc06e897d10e21fec066c1b903ad027e2bd931880a7210c3cf86af108a434c50740098012014c51483950012014c5148fe3144e1fe41b589ee80a7002402989c906da26b4921898c80a7002402989ef00d6004c0108827144e13b406680e1135a05c40ad809f19362722070c797213a2722066c797139225dc4e6409f8f2e352a029c00900a6272203ec49708e5014e004806b12b2027c1b982e3071a3b4c03e868914461e4c029407d813e0024035895906e60e3403e89331da606e43b285d10b9a3b441ae86ad0f26289a04fc00900d625641b9839f03fe272403ec717071a326c28e804f1b5225ac1a489ac80d7002404f806b06d6289c981898c80d701f406680e10f2207ac47d87e50766004c00e806b126a24c43cf884310b6033c496833f125501ae3c888fb002600843f2816d0766007403589c51086216c0aa80cf138238c44de40e1819a07ac3f28791013e01f417185d10b9a1abc30d86ad01c223ec344801303d600840b6849702de132c492416f93ce3aca070c36b145e15ec3d240cd813e1e447118a18813f01f417185d10b9a171c06680e102de07c42b687a31b660dfc35685790cf2027c481890f121a32b4485409f802600740b781f106fe15e40678b7301c2008404f8a0d143a364c05f893502da0554717409f82de36cc2e385d101c207c41bf85790cf2004c00e80cf0ada082c04f8e0b145d082e17186891b66171c2e881f106fe15e433c85cd0ada1ab41688d571dd105be3c889ba81c30ecc009801d00321e7c421885b019e0b7c47f89e313be02fc07081eb12521f94049807110ea3762070c8ff13c602fc1d9916d10ea38ea066c00913de0024168898c813f28442b689e2811f22dc7d1407da64600240f78ff91391014e1b58a2680130024029807d019a023c3f6820a811f023c0b781c305c6121c2b2842703a2040c2ca820b0e26422c7fd8749136e1a0c3bf8d5724ee14042c1859d09da222c446886910c63d7c46c8449089e0fa404f803101c21f2c7cc83c70bc21acc1b5886484173fe44ed416f838605bc0e187f9136e04320b7ce5113fd0336004805300fa023c171816f1ff2034c492820b019a08820b7cff906e2070c24383b301a639440768925137607940ba820b02de1cdc51e89d922fe2712105c68905c2053a091d0a52581033624385650a06142c2cc89811ef1023e7fc89c080fb014c00482e3011e033403e8a0d0246284410582dd13c5082e344849307664b5c098888b141642a48bf8a0e8247425c50789871382490c1b689a480fb014c047820b00fa1c4c1719097112a1a0c11b8655024508de1698016841701f484b8a2b0e261644105819306da263c92189ae8417139c1da8b95029d01f60668237145a01f416e89f280fb15941b9820b029e0dd449a807d05b225b21bac38d0e2e326c28e804f1b5225b41a489ae846f0b8c06682dd090e15942ce888b03d24b5c169899683d30b4c0864123890e140435b40cd85a62502047c2e100a501f61a783a280a70024171805300fa023c0918237019a1a0c171849503d21c4c3c4917106e245944a8895f1ebe)) (q (ReplayFast.packedGroup 6 0x1e4151813d1a3108ce0198d8100f20a946cd825b1a06083c12e82671b22367c30885f705722be20ccc0331b0201e41518d1923f204f60e68d4080f300cc6c08199122e350403c82ef0cbd01e612d8d03006636040cc89171a8200a412a826f04f636446cd8d9f00a2181c09e8d9d07fa01e43de8fa1048104f602880331b02245c6a0802909ca22847e383f706160cb403c813d1b3106660198d810a2a36940cc823304f61cba119c0331b02011c28a82330bee1cba0cccd9b04b6340c6a08029006636042728517033206c4132825504de09ec6c88d9f00a2181c2ef88a31b3a22841fb862084cb096c68181990066360410785550aa6139428985151f1e36742778aab04ba099c6c88d9f0bee0adc30882b9232617c46d1848116122c143448b0084b7096c15d864084b700cc6c082790a2a09948fc825b0066360413c826523f236946cd803d041e155c2aa855309ce1394275854305460a9405b87611b42008c18e875300b6194c6d08d19006636042a985150a2e150c6ce8469088e31641958343192109960198d811a820994151865f839a3462132c0331b02145433682650caf1804397465396f2228420a84668c8f00fc940461b87ee02622f8c6c70d822be22f7c60b0bdd00ce0198d9a8bdf13a427385f114a900ce0198d91056a190202ac5150e5d00ce18c825700661ff47d080548267154c272854302650f7608282bb1a6104ce89483dc806700cc12b84e50bde17a46ce8da10266385468c4033a5fa009401580331a06350430d8d548c83155c55340558aae15541b082bb057a34c402a8da2815300e427384eb0152495a30dc4e509d606ac0b6413d827a1ef230ac6d309bd18262238dbc8b9b1f6c0cd45b1888a36fa2d1c529209d166e284888a8b07127470b456d89523e2211dc23b0f560f222b0c6410c121eac146410b804e042c03b454d80e238622a0c0350cbd14de3a4877a8a070e5c7a040b58a4e02d2280c7930ca5135e2b588b4832714c40c943f58f3e0fd2186c52b061913462c08fd089971e4c33544918aca1262246c7950fd111de389867c811314ac0444271807a09c21e3c74b078d11ce69f8008887b0aa42a644398afa2342215cd01001110a624b929c880315946c743e98ad61f7a1e3c71b24dd0ebe2bd8f3c875315dc6ad43818e2a184439843758ad223721aec4a123210cfe79891f705c7093c1a242c58e96191a03cc19900f1094e31f80a110920a2c14642358afa19a2110ce1104b23be210bc6ab262d02f62b780bd02b2073a0ebd243021905360a687ae83271244416410780e23772070c0130032024c00e80cf1252278c47f8e0f13bd02d60aa908c812f15fc3d2406b858a4882004c09705be0022029c7a31b2a1f92004c05300d6002404b87f912c21e8c17180130ba200842e6801912b61ab434480b50af23d1c0bd8ea1129e024c47689110fca05b4038895502aa37b205ac95b0f4617442e3895101c21e8c3a78e23230a15ec19f9007125e07e448881b70dbe02d4476409780d6014c00482e30ba2173404b81d70d5a258404b895b0d120ecc009802114c2257c497917f0f2a1fa44a2817114c5038633c82171e39025e1d9801300421e7c421885b12a2253c04b84d312f23c2c488895502da235a04bc84312a2216c3cf8013003a033c04b891103f6274204bc94d0b1a326c1b5895f013e2c72029c053012e03840eb89fe81c3025c029800905c61fe40dc819304420384421885b1422041c50483e7115a243c0fc911a84431fe43d1874f1c4646142bd9007108207e449d86df0fde243a070c0970ff20024070819382ea1eb44ed40e18ff2025c00487a300d60b8c0098021003a0064070817b1d420404487893b0fca03744a9816d1cdd03865178a2d076617442e385770af2284433c865525e6243c0fc8b8110b23b5a04bc05300120b8c2e885cd0b8e00643b280970aee15e407087a3020e064c110823503ee168c1c083750d5a0b5c31c82530e661b7c1ae8689143a242c3f7893486bb004c00c80931c3e3c34782825d06b90e062bb857b0ba6171c6e781a30e110dd616f80e086bb244c47742358012025c2bc8221032603843d185b105be1362110c193001203843d180970af215dc2bd85490a8e1d9417185d10b9a07e488d86ad1dde171c2e8867907661a2450e8a0d140a05cc1dd8d571dad064e00480e10f46064c0fc8b808327002404b857b0b8e17442bc885b0cf21d942e686ad01c201ac1718013003a006408080cf032608843448a0d11b6242a110c3b31cea3ba476c8e4101ba111c48141938766004c1da801903ee168c0c941078f460ecc00983b50032120c2d881f903ee041c0c9c41b046a1072083c1071112124450041078916121448040e18012025c2bc805305c6278c0708489090a27cc42d89de81c3014c00480970aee27ac270856103720b8c2c3857b13f61cdc2bc89e3084e220441190e911be21ac07089f30f3e216c08389df12f221d4294830d125103863448f790a16458a04bc76500a6002403582e30ba200742e68019012e03843cf89f30d5a1a240c9810111fe037424b9212832716340c98221193626ea0c9c3b3076e0ed42418489091e16ac4f1819313bd088634488ab125213b4009802102aa05b450940e1812e014c00482e30b5203844f582212086134c26784c91252) (ReplayFast.packedGroup 6 0xc1442781e9040111361b4811b18f211343e4445f99460274650444d8f221e3a1a5c36718c509ae1b38bcc84730d9c1b68cd08237054408d8368844f0db400b41f38902002208dc7c506f2061c6c98f2514d20c14427811b03e62cd41138bfc83e7046c0c383791e4a1fe40f98c67044e307a0f9c11b03e6077c0c383790e2e0d1411c8f250ad21474113834b09561674445888f112e3e1c4348fcf214e42c4214826b0e6e0db42558b8f18ba10b49718c4f0a5a09b6039913684d715a4255859d111e20446328ced17724b8c67180730c3a09b418c826a869733c41b68c62844f061c1bc8717068a093c28e8a69060e4c6c2c087971a22100c79b92b50011046e7e4811a83af2da41b68b3482a30544268859508be13443df8151044e1c5c2ca81ff089a0d2c3fb81d720d21e9c7678fdf069e2eea3fbd23519a61fa61b58cf286970d2c0eb444d82a213443df8227089a1c361b3836b18c911369308cd086970a44178c36b16d1089e2ca836908be16041a582fb05e21be42268f451bce204c19a867106e2089c86589551e6d0d2e2ca81ff1b4e003c3868cd30696319a386c70d05220d2c59a470d8a5e31145aa870d02a60d340928ba705b2077a39fc36716691c36622906516a90e0e24990a482a30e0c3df84d102a2221438687f90e7d1c368108feb03da46b40ef80d7192e1c34297923711160b7c1b68c6318ba4aa430f470d8a5e15a46328bb902a60d34386415189a225fc0a847e3a4862c9a0a8c7bf07061eb20a6c15102991eb63d687e317fa054c297812506da077c16c8bb88e7f1cfc67947e3a36605e45fe438389a21f8c1c1908e8fc716543efc3790f2e25dc1d647cb81463a6a3dfc4d10f7e2bbc3bd92431575134626887c50f951f3638987808f9731e43e4c36b19411f161688bde8f8714848a247c185a22c9a3dfc2d115751ef6650836d18691eb61688bcc8f572c1c3d2c36d159d13461b484d10f231be46f38bde89a3134463c878f86ce30d23bfd30315751dee1b38ace89a313441b4477981463eea268d339073e1344051473f86da319a387cd7316111c36037885e86d3301c1b482d119791c1e147837b21d60d6c3a187970eba4cac7aa43698e7e0da45b09303180d0ab60c382ac86d3322c3868ce506d233a41488afd030e0e34792870686d31c3c1b48c8a8e1b1c34645473f86d6339a387cce7117e1c1a386c36919ce16bc383c36718a91b8e95d884e86d30da462a9243180d15c634487370ae219542138a8710c2234c90541f983f22dca36ec53100ea2ad236dc5790d291b1e10982151f651b061b58ad48d674a2456346ad8e860d8a34bc3b5076e11e400444bf876a0edc00484bf216915ae2b585a28cfb15fc39f86f10eb90c4610a831112e504b634e800902591136008801f02da46da125c0890fc62afa113c7210b960cdc113824b02da062c1a140eba20203aa194c49b07761132190c17923650c7e194831f06423a7a194cea506523be233dc42707d119be0bc852f06e919ae2558bf51e5119a62bc85aa8bdf0d6c36d83608ac3158475a83231d19158618c831b1d1511162c08eea87ff156c2a482a324b10fee0c292a287b70bec126833c86cb1d0c8a542e186061b720ccc57d1fe104960bc8b77222225d444781051edd04867b48088823b13bc3aa41198f463752085c74906c903060c78399221501de6a28e271f7d00c62f38031078900ce2fe82a50cda115c060402d8a4a19a417081210a4a047403b802d009206cc019402d89ca049408e81190aa6150c233802d01830a944508f8f04f61082016c2b70242047467d802d0242150c08c81250aa6119c1588027014210ec0818199021604cc1fb8d5100a2048409281031aca353412c80c0821700b41588027014210ec00885ef1aa201446b28d4d1ad209641ff80c181821efc0854199887600b405080c10f8a0a2c8e48d7080ef0b840908525024a046408e84e516f20f6c008807719f635946a684451ada0ac40cc8027056e17bc0508d5107f635c203bc52505c20ac403b43db89ca43fc09940778206047409081250232009c2728b790772150c2d580770556302460385690a4e437c44681cd206901de05084e516f24a041ed8199002200941fb82b70bde03043e487c50f820a2c6a891c91a1e3634028825900ed0b8609081250a4a0b846b2444381420fee12c856085c314941708669023204942a9854308c6047420e81210b5633ec6b083fb0886338466f80f119b919a608c81211a2917ae37586dc86970d2c2f5465f8bee09ec31c46538e0e3fd2320c15b02a62bba310c00d227d182630386fb0e55104e20990188c0f17d42f98ff08be315742a3872d0e62182c32645dfa20a27522eec2d1002d16c60f585ac882717cc3984311a50e0c421fed29103f50f761b583c085df0e4c8854265863a0c6c410413d827a18246e4425b882a448a120cd471ba213bc6df42338aa613942a18b791142104c233402d805e00b469e419989ca144c94083db007e108209ec4430b6101e62f6820680671394275816c804f096c68180331b0204f41378d9100a209ec6cf807904aa0a8c68c8027054a36842ab855509ca0d841ee905b1012203c42587c30bba01dc6ce83f7114104f60198d8100f20a946d085570aaa150c6cd81991b4a1d8418e875304662e4477d80331b02))) (q (q (ReplayFast.packedGroup 6 0x1b7c044439d8af212bc4264397873e02ca10bcf390611078e1ce81e3213e002407541e3873a085c07f852303c505ee245817a86ef2c5459f880b1681065e1df8fb7032d0d7e35580091fc1065e1af870f032e0ddc1cf8397040213b42d9814e86ef0d7c3bf81978d4e1c3c1af83770d42065a2d9c84f07220c142d94197873e08040cb8713112a12ac293856f21be224445e87130d061aac35c86190daa1f5c41046d58296056c3d98c330a7a2cc20cbc71309da43b43c186d506ce0dac0cb923e8d43149c2b790df112222f43899099072a225435580090f0212ac93586a08f031c4c44a86ab001223dc53a84930d411b5653283e314f901ae3a4839d00d61e021bbc70f072d01ae03583768d4f1a9c38990ed0f06113a353c70f073e0d7c1cb82010e2616443538187220a326c1cd87b31f9a16cc1a291db065e0ae436a46a7917e1972350c7130d061a9c35086b91fba40da1cbc397073e0ddc281c7130a051dfe84c814e8eb3052c40b46e586ce30ea0eec54903b90f8e0ad86e486bf3edc38783e30efe1d643c6839b1fc60d7a36ac7130daa1cba1afd2270d061aac3ce87a50a7a2c0c1af8ab88f4b2a941b68a9d24862a6a3ceca3b06da28c49218a328eb31c3c1f1877f0f1a0e6c3ac478d8e2615bc3a490ed112a1e0c35586e9146a2a7c4128adc8eff1c3c3bf43e38e1e0f8c3bf878d0f0649142278a570d3d1e363c1878d14ae1b023c6c7830cb91dfe3a4839f040a1c4c1ce878100d643023accfe30dd11b7624786dc8e1f425c11b470782b62b12374c36b161508de1b582368dc3132437046c186d62d2a34fc36706d62cea33fc36b16d919761b58ca6889f0d9c1b58c6a889b0d9c56243fd86ce1b021c2c36b15490dfe1b38ad486bf0db49218acc84731d3c04f83c084534c0c5ef41f78e920e547aa81c5229507b61b38c6083af0dac67741b7872e0dda0b9c3fd0b5903ee3a793030781023e16f808f1b261f0422681b702e603ec3838bde81f711341b480fb05ba077c250808f036e1d0c0c383790f2e1c5c83f8413068a1f4c16882ad21d60d8468885570ca21fc40bd8c10836f06dc3de808f030e11341b480fb05ba077c29980bf1b2606dc0eb84a125ea052c44b90b1100106de3e2808f0343061c1bc8f2482e70dec3cb92af0f1a43aa07dc0fb011e46141c240fb811e05cc07d8c9d0f462dfa0b9c08f030e0de479281a103ee08e207dc1f7193902ae7ba87590bb1023e16f844d0156023c0f681f11b6603ec0f881c302e6151c1bf40fb83be0da433f80d10782296c80e40ab8446023e05580fb1546023c582417b817e15cc21383131079023e226836903da1e742bd870f05ba077c25180bf0e861d7c328869f24462c04189808e815703ec0f6879d06f60b5c3a1857b0ebe1d742fc844d04520da40bd81df017e06dc5b38bb700de02ec67592230132377406882a90156053c7028def06be0c8c63141b783da1e7416b81b7089a0da40ef80bf0e8615ec3af86511ae615cc251869f244619745b58b65084e1a2445c844e8d3f07b43ce82d70e8615ec3af844d0dd202646ee82a701a119760bc92f309462ecc037918f0f9e12342de8c5d02a62df207dc0fb160e0db4567897f15bd03ee3fb80fb05ba077c226836903da0dec32e8b6919c60f040bc828f25e643ac8158cec8cbb0b7434f40fb85ba0fdc0f687f7089a1e8c07d45078912141a0bdc57b02f50d3624e800281f70da40ef80bf00e2391407d8dfe81630df47f5818f0e2e02c2139c34d04e507b60f6865d0efe1e921aec0bf06b91e9632e81ed0fbe2b7a3c6cd631d32192232ec78d16ee225c85881ed0cba070c22683691ca2077c05f84a10f4a070c72881df05ae04540378b968f4b4c0c1cf80a320411e360f6878d0cbb0b7c32e47038f2e273232ec44d06d21eac16e81df094207f45bb8897216207b43d2865d001e1c0a32ec14f16ee224445e865c8e0711341b481df017e0b4416b811501a201bc4528b8e86bf1b1c1bd82fb1fb63d9c831835f10260a5c12782c10586120400487028f5732743d2c7df03db07b465082df0f4a070c728869f85a2077c2268369073e19fc52d80a325d107b63d288850f5611343d28369204207b40ef80bf1fd6035c40784a10a66225c858810f00de1a7c64b8bb88d3f40840f681df1fd6035c25080bf0a66225c858810f00de0b7c8d6902103da077c05f818f229e2ecc34f8bb68f4b1eb456f87ad160e25fc3d247ad8f5a1f121afc5590ab60d7a3d6c81112fe1eb2408cc9d101f33bc1b687e318c11fee037918e889b11343fd8d329013054c5bd47ff8ab2156c0b947fb889a07dc3fbc39f05a2028a11cc23918c11f8e9218c188f1b4c0c60c444d8876031c1c2c2d1183108e61b68cee81ab15a406a4197860a213a0a8c38502371e340cb40c782a2046c063844d0fc608e4164cfeb071a061c2ca914f0e2e3c9440383450592489c3fb87a70db11fde98180b284731f8c2798369047241cc386423986d2311483982388fc72d543f1873e8f7f0dac00b46e7a60609aa268c6df1bcd031e08d815106d21134268838d030e07442ca91050e2e3c941a08345060a093442782010f221efc2c88749244e341437382c322960d84063855700c9195e2fb86568f7f0d9c633809d18c91e460c3914f24e513462ca81d1030e0e3479287170682) (ReplayFast.packedGroup 6 0x379c1cf8103040246345a389c7139232340cf8c95059e2e641d18c8325fe0fac1d0444d873e040c10086f90ade2f842938f2d1116223444b889110c642c445e87d7089a034458e8bdb217e06e41b98e1310fe390c29c92aa889b12ac37c85811e8a19446cb86190e5e1adc28f8ab3085a1a0c2db84808743008c1b282bd1eb505be1cf81030f8a080445786f9169a32a45f381b90a4e3cb42558de7112e324c858887f24ce463a05ec5b3020603dc1cf80bd1c4603ec0fd40bd8b66065c0b7856d074249f4796888d0b7a222c2558103073e0814226838d06ce2a7456b891b12322abc0dc83730a120bac14780bd01b603640be8ebf0f5e206431643a18ada05bc2d9819702060e7c10284ed001e05542d28a570bd60e3474783a11d1917ae1b38b308b4b0554276800f02060e7c1028397071a3a3c63683730bd515b60b785b301ee040c1cf8205260640842d0439786ce30da0b7c5b301ee065c0b784ed072e13c61c68bc4872f1be42b783970ada3cb4255888b111a16f443185a51562248c48f8a9f1bce06e41b981311c2614241758adb017a1a1434385390e72036c06c817d017e13c479545a59e5a225c85886f914ae16946f382cf16821fec58a456d8df22b840aa8b470b4a481c0bc8de7086e32321cbc56d15cd05be07b85b302060e7c10290532006070c981839301fe148c004816f072d16ce07b862f0b6612343ca807b223216341cf87e105e71c5c0c3838d045e41fc1a2824f0806103c2ab8f5505e51f861b38a648f7b0e641a0834505fa0934042479182c61ef22d9c62f01ee16cc1b387e109da0e7c3c882010f5a29923c8c367073e1e441698bc28b67065c07b862f0fe222bc1b387e10e9e15bc1cf88011e5a222c7c385b3040229040dc83730262403427c86850d0e23e447a880d8e7205d486b81d88b6716cc07b4801915e16cc53c47f1915e29fc1698be68fc3034c98187c514a117ae1b38b3686071d0c38883030bd51f5e58e92d717b91f1696480ff001203e43a1839303864c240c1918d0df242041b247bd84560ce2317c0f7073e18bc711911907ba4c0c371c13903f518be1b384ed074e16cc317838d178a28cc51f8a5714d518be51a8a4114ae29e22d9c39f05b249ca2d2cb1d14ae2f822b6cca914ae2d321d3c39f03864c0c1c987810166148c1d38a5111e205ba1d3d303073e35ba0b7c74326121be417083610e5e0a5c1d340f782de0dac07b85b3041322bc0a740f786d605bc1048237032e1ef43e280f71ffe13b4317869f03720dcc0cf83dd06ce26c44d98c3b1722317c38b8187071a0d141a086e30f3a093c18385a50b4e1f8462c86a725c61f5c4268c5101ae02e42b647e189460e8c6da87f118a11f5e1a282b920b918be11786e481ef065c11b820902de0dac3e287bd1ffe463427687d7115e2d2c5ce81b906e6067c1ee8c99051e03dc64880bf09463e2406b83a3190e3d347a884098ab2156c8e243a3894614a4039861d0776463c6d6840881ef067c64c837313b227542bc876b1baa12bc216862f01ae03dc06680231f0e058c11580cb107e0ce495a82bb08c60e8c3918729259a3802317c19f19323d5c8a68c870d0612a430e862f20611f5e16783dc8f8b1f7c4578cae8f7b1f5c4578a7c8b9b42e4199452b895e42da0b7c209046e065c3e2836b02de33dc5868a970a5616ce1b38c6e8a5714ac0aa84f305f62dbc1b9880d0fde0d3c36f83dd108e2efa0b7c2090f8a0dac0b7837f24860f020b7c197046e08243e2836b09da0e7c0aa87c10b661ef4007816f03f60d9c34f837302f2067c21b8c5f121231620b7c3671fd6035c8d6816f18be0d3c03784970d1242942e647bd84121ef43e245b38b661f5e1b38a6e8b6714ac0aa84f305f629141b9880d157e0d3c1ee87f30b66293a0b7cfeb2042325c8d68b8d092e1a2415f816e8f8b053c1b58ae5046e0dac0cb8209195e29f41b383dd0f8a30ea3e7d00f0e5d1f1629581550f8a2d2c1b9880d069e0b3c5ce47c582aa1f1464882cf09462e741a7806f215e463a3e2c3931e760c044088559245e070c14789d913aa05542b784ed059e16e45ce82b5069e01bc328819b0fba1f847b488bd061a0ee42318483095e1f1435b45b9818a032c74e910a856b15e4155846908ce13044504209832e13b41cf87a70f9e082438b907f203217cc0c39022841308240a741d99e5a22347b4852703b108261b586e50f9e20040cb823706d60e7c3d3856f14fa329c796888b111a3e1c2de85b90402274c4eb8b4b03720dcc709850909f202f4769873b01b603640be82b5055e1ebc75e8ec5103208222dccf2d112e42c453e84ab13aa1f5a0ecc82103b216e2408c1c307263d4a3ebc9d90fad203e07f92c89003065c3fbc36b195d1f7e1b38c708faf46340c181c325920bbc06b90888f9f065c11b87cf073e1e9c1b5839f040a1f5c92180168faf13b40078e9b02b6055456a47d3961e33d452b8b708f9f08dc0cb87cf06d62b945a58a57194d1f3e1cf82050f4e0dac657814f20a603fc15f8eef0f8b1a2464c47c186ce1ef463845b39ed216cc42347bda4860f723d6c38d0dc7061c38b8f250dc51eae16983dc8f4b2a941a78b188f3b1c5c0c386d906811e3604e8ae48f03070c1c98f2e8eff12a45fb470f8c3a102236ac52924a51a9e33a91c28d430f9c2428a488b67)) (q (ReplayFast.packedGroup 6 0x13940799133096d03e637287e507261bfc7df816102d213cc2bb81c307ba49ac408828f059e4404177874b0a460634397860723c60e9416640778f3e15dc824884300ee181c39940f38e2e139412540e5895e10b4060c39301fe1f0c23d409781ca02f406080f303061d0c07c8097062e057c0b2838481f303cc98187c504d503ce1cf80f3073e0814810822881e7025c18b917f03364a1c310804906c90306079836b0bbe02f424880f306d6142406086e481e702f407281e709220dac1cf820520422b944ea8a7d0f0205d407987bb187503ce82980ff0012035c07c80f3204215a437f813520ce0bdc27e90bf0b75079e248851f0931030640780090e2e060c1c78341060a0d1427285930a4a3fac0e1880f0182079c03280872099147e227850983061bfc0b38113231a41b40d883b30a8e00fc1c2c1c307260e1224cc491089e0e7c10286ff06d61efc5128a27026b0e4c82980f301f248bc09a44918e1a13cc3e444878dfe059c08981110362467c399444d8d321d5a1e9d19f0e5d0e16984910a86cb3a743c0423d847a0a4e27284390afa3dd488e41e782be059488040e987a613fa072c293017a113411b8365062e45fc02481c30e86025c0c181e701d2057c0728d0d00450d9611b831722fe01241cf80970e86070c07683930f023ce4984818d06c9066e04b86ff038613942c98743070a15fc0cd444d889a1b9c11b444d846e2f5c11443c383ce167a1d8c4e524be20aa1c2c743038634342c9857f0386139418b917f00921bdc1818f4504ee191492f900f0bb20dde312872e85e71e0c39e903e85d711ec00442c9869e2e62125c065068907762c087831f81066e8bf881d1e89065e38b82f482ff3fcc31c417d83ba16aa073c00901cd05662c3918281bf173419a40bd817a066c0ac80df06ce1134276838502630dac61d40df832e02f4179819b02b2092c1b982eb06ee3cb44458f8709f205d4098836701bd04c63c984ed073e406436f82db10420c140a582c9109d037e0cb83731e5a222c7c384f902fa05fc28480d70ade06e470987390e7604c434180bd0f261d3c0ac899d13323f2c5e18c31157a037c36f8c33092241bc617437786ce0b545e742eb8496113c04e83730dca3cb44458f8709f205d41cf82eb0dbe20840a582c90f650bae38b8d7720310b6e0c3902484970b6c1b5824b04aa0e7c16a80b285b70b6c1b38b1284970d9c59d41d98402476a0acc0bd07420baa06fcf2d111a218c2b784870d16037c0ec8159039a40541e18f5c832f066c05e819706ee11341bb83a10f2615bc125871720324b8436f8c6d06ce3f2c629849918b5092e125837687431d0c3c986f9210e417c85686290d7a1d6c2a4865b0d8a343434b900e870b1e7c1c6879c86ef143445787f6833702f417984ed073e066c3c984f503fe0dd400783770e2e4b8459283b106ce2b44564849120e62b2a1bbc4ed001e0e7c0ff8b2524fa1c1c1d0424b86ea49d20cdc0bd05e6065c28f85a504963cb44458f870ada066c0dc829106e607540ba902707f9066e1c287171e5a223c8088155016a1b7c7c2836b0f4a2d7c58c80750335092e0cb80bd05e6147c2d2856f073e0ddc38b85b310861e7c1fa8e4d0c461cc439685450c321b7c2db837306d6092c49c8afb126e2bfc2d1836709ae21cc56a8b031f0e3f7425d80cd0d1e035c23e45b7870a0dac5af8b1910162d8a2d9c67f06e61ba41b58887069e2ef21bbc197017a0bcc28f85a50cba210c1fa837706e616cc1b58ae48b670dac443834f17390dde1bb8a9e8b4b16941b587d28b4b1fdc1b587c08b4302741488ae48adb15b43c68a9e8adb0a44360451f85b602f2179c0bd05e60e7c98182db016514361b587de89fb128424a8c88889b027c1ee43b18dbe44c455e80b2874f18c434843a190421b7c55e8f8a86eb0e7c6af87930df244c405942f3817a0bae16a87be85931b5c0d8419f8e2e28e20b7c3030df216047a286711e6e198480786270e5d03de3ca90190dea163464d907f220a061c38b9119071a08bc1a2824f0806103c2ab8b86817b03dc0b791190f2a163405e839f033e01ec179814e833f03dc0b791191c460e7c07d86e282df02f407b839f033e040c0b782c9040213b43d6814e85930824164416f817a03dc0b782c906ce49b46348a5716710b2698190c482df02f40b780f6833f02f41b3819f14da0b4c5e8419f817a082405e80f706ce05bc9368c6914ae0e9c59c416f89da13c40a740bd8b6603dc05e816f091a4464241879509fa15ec2c68103073e1d0c179836707ba1d743af83bd0dbe19446188b31017e14344678c33096a30ba0b7c16f017a16cc08180f70e9e065c2b784ed073e067c16482010f5a0dd425583671332267459881b906e604c470982eb0d0a1a1c406437589da0e7c08182010f5a0e5a164c4ed073e4c0c1ba82c90b410dd61b38bce833f040c276839f033e08043d69274833f4c0c838416f817a03dc37c830b0b66040c3a781970ade0e7c45787c5040205bc2268de70f22067c2938f2d0956225c44890b1117a0b3c1d081b906e604c470983750d0a1a1c39c8175035e052c6dd887f076226fc0ec43a1873e040c10084ed128e2d044a48b15231e3cd41d1806901ae2cfc55981b30e5e148430c86250c5643fc35c8c1b09b61a0c97c419f8df222bc3e2844d0f22) (q (ReplayFast.packedGroup 6 0x1e5488c86f7062e45fc399816522f2401207dc76b1f6a1b6a063c1f5241102ce02780810aee025c1cf87e5016604c43ca8e230dee0c5c8bf817303f64a1c02486e107be17042e281348167053c040804f012e031c1cf80b306aa1eac0fd40b38dfe3efc0a580fb0f2a0e7c0598483024a0dac92a8caf15ca29f41b98141086e32642578c90824b1e540dc84bd099e13241b58caf15ca321c64c8c9106e643648b588a8818f013c0408097018e1e5407dc39f01ef45b43718f0a818f025c36040b38dfe3efc0b48d450aee1e2c97784771e1607ec37090048103013c04b80bd010202cc3ca8e23223216bc07b857b073e07ec0b986e1097a0da439f834b22920d9c5678c6718ba313c0bc8373115245ac27c40b3817a013c040848d0f1d0276457870c810302f4027808107ba490c3864081817a1f22027c097013a013c04086f70afe1e4c06380fb016643240b78367024905be0dc856906e649ec709412585e626d428040fb816643241b389430a01031e05990c906ce26ac28040b3862e02cc943850081671e4c6dc408186ce027402780bd012e02cc040879320320dd41cf82db060a213c10082e91fed0206063808101660dd46d380fa818f0dd439f40b386ea1e3a040c37503d9013e04e8097017a013c0598081018e04940b0c717062e057c882818722fe01241d98743071a0d14126914a824b04941b38717062e1bdc2bf90f7250e45fc1d980490c4223340b08771155e3d1414e86ac82c3432c1b88340824b0d9c18b917f00921dc437b857f21ee1ab41478b1a818f020402780c706ce2f3c079c57f0dee1c5c3978607220a45fc1d98317078e379c7a28e270c4a3cc2063c31722fe01243b886f70afe43dc0634081809e02040798da701f60d9c1cf8bcd239a1eb207dc0fb05221dea079c04f0e7d02ce04b809d017a013c05983970bd606e42b4917f07721bdc2bf80f306e6384c29c814f06ce1d0c5e18de718621d8424f86510b3a33fc22440f385e649d2063c36723c21ab2059c04f0f1d02060f6804f8df2013c040857f062e45fc8d08f97132a181c0b480b30df20bec0eb85ca81670c5c0b486f91f2e46844ca917f22ce1be417d907502dd020602788af09e2013e07988bf018e02040278317029643240928373037215a4709873505220c5c0b490c9132a45fc2bf86f9073e02cc222906104ee497c331892106063cc48078376824b2e7c573834f20ad013e864804f153e2c545bb834f1f85013e8648317029605840b489950afe15a437c804f06e21d0c7a28947153e2c548a5925f0a5e0d3c42f889900ea05d459f893f163a198c8074081a192020418b814b024a432c18b8169219226548bf857f0df224845588f4502de198c92f91670f9d04961b98ae70a5e049416c8a7e810343244ca8081169a053c18b917f077205a486489950afe15a437c8947153e05bc2978b771e8a459c5a0888d0ca21cbc24f88630e1648cc1764081862e05a48bf857f0df20dc43a18f4524d6497c0b78f1722ce19241ad836106563ed404082470501031e45f80f303aa2d148f78197029e47bc2b480c7073e127c2ce80b31116225c7c390b109f205d48e681b300d2463c16981de83ab0b3c5ef4197a1962b7a079c6f90e9e0e7c41380f3032e15fc18b917f1f2e181c0b481d503ae02ca114c179069e16d20ebc6f905f63d146f383350cc609dc10786251835075618b81690df23e5c2bf860722fe189c8b381d5131605ba0eac847088a085486a41978fc603ce3a78827212e32740799207037243240cb82c915c205e42da419781e6481c86482d915c206e418b814b21b21fcc2de8a7916fa271c0b78c8c81e70c5c0b4917f0afe1be44ab8b2906063d146f38f3104ee1c541bb409d812e02f41cf8237040203cc0ea819703ae08a491a809d04960dac19e87b3205e05940c3871706ce14341b9905918be4754963424b812e092c079409d832e075c91a824b06ce0272125c1970d3d08a60cb870c83af065c22740ab85f646bc1c68211015507560798097046e07540eb839f040208a43d3869f24621432114c5690e2e1d2434f836706d629bc91388252479075e22781d581e6065e92187be82171e9c0cb409d94e2027453740f38262025c1cf8237040202f4085838506d6092c36081b906e649540ea8f87111603cc37f865d0ad20a4486f859d147614b4250822915f503ce3b280f303ad092e1b58391074a0c3c587824b19e90e961b583bf19e50e465b8830f16d108a67f98afe8217025c1cf8237040202f4085838504520dac2d08ca684531d9411487c88217025c1cf8237040202f408583858f921bfc0b38111022606d48af83d2821702f408587c90f7e0dac65383850e261bfc38c872f072a494444a926b0c0e0d7a1c2c24b161d042e04b80bd0f920dac0858b7086ff00242c785be86cb1bec96741e78dfe079a164c2c915c10c3e3c4830e82630d9c098423582ca08d21a3c35b1d460d8219ec37f052205e43dd8c7084d71bb437d818c84970a446574229873e1e9c0cb86c082171c4c37f86c11f2e0bec1c89227067a4c6c0cd82c30c0e152408541e7a146121a0cdc719031b0d7c44a40fb9612319c0bc87ba81e7117c5a24097812e03ec0794135a63e0f7207cc21520e903ce05e80971ffe12441b58593038603e48d683930e2e063c1a387e50aee) (ReplayFast.packedGroup 6 0x1c5c06b829326360d14059835d06da24e40538f7f047a0f9457f8533111621a491684fc814f02cc1ae836d0e2e0df40c78345004a023c007815b10421b7c2848b0d0f420bfc898831f014e09c455680731bdd142604780b306da2c3c7f580d707e613f68d68b0286bb02cc0f4836d147502ce38b837d031e0d1498d82931fd6035c0e181e9004a164c48e8a330166023c11e835d159502ce01280b305ce2aba059c0251fd6035c8d680b28927422c111438b8caa312a08dc38b0235088e1b68c7e83d3088c02781e8837b4c0c0864189987a092461941238d12124c09140b395a62b5c1f98acc814f2b241b68afa804b13f498184fd1eb213f416a859501661424102850d16ee223470e888b09fa0c2c2b48585009e1e9c6bc839303122044147905324d61cd476284b7004a08ac75c851d1f5a06f405387d88a3b206440d8f8d1066081c1b785e90bda1d52286c0b3009e13cc56c450985a613f602780b3021913d6027810c81670b7c05944f18dbe4892059c0b3094313cc0a744058912101212dd1f304b50bf63cb905e822f045c17e433fa6360cfa248c54f0be10c46107831088ef1c547a7403380662de21ffc2a507fd02ce24884a105a211dc1c388850d9a12ac5bb88972162223c808852f00de19ac8c780d701662f6a250c2d1094112de07f800922011286111888514a512663a6886c8897035c124844a89230b444428ab0890f052c0aa83390dfe023a059d145059202ca23bc6df0dfe11be05a808e88d7013c4f7445f809e2d72228c04f16ad113e0278cda889703fc5494449809e2bca21bc0d3151d066e389818d0dde066a074c16901d1104e43c853b0895072629f81c90e65085e7f582168817052c18b86408807370c6e984471a510e5e1cb8fea86af13b4027815506ad06b60d591f482b3056443081ac87fb1c5c0c3822f071a0b8c1a243f5809e332a1efc04f19b10f760278b5a87b7451c89d405d80ba3dea1e9cf610126016602c805d1f010ebe3ca8af4875315dc99b43a5809e2d3a1cfc61d11761b72075d09f01d50e5e06b8391892e4bda084c109020a39721c2c1790a5e4442186d1b71fb90bae1868b56834f0ed41db82ea8267105c01f86390266069c3b140978dd6025a1c1c5f91f61049e0938f7c815b02b414f909486ef0fdc26f4375809e2a2a1b5c0591849026e2a4809a862700f4189841909ba025408f92b286cf151c8be43578c822b1a1a7c04f19a907ce26e92b309bd04062e983b706be07ca030c1a90a49017e080805f00c10d2e04a93050131017e02f810083b7076c101434387ee13620f9c3b503e50d061fb83de823f015c08f431388321afc189433d8bfa0a94336411f823e0252189c60b04fa224a187c13709bd0c369038c7a85fb00e476542f196a219545ad42ef9a8a115c1aa42ed884e1a2424485890f6e21ac46f8a7708dd0ba60dc82da85c70e0420142e18e420b8a0c5d0f721e6062c53442db80fa1a243e884290a1e21bc4709162815f3dd405742c982960554463808e847b139411e42c583aa3772156c4890ae10a7625790ba85271c6c1838806852302fc5d141bf8e0249a20c4c189037e3cba140c15d05fa41f2125c1c305dd09263448382848f15bc2b98368846f1e6425d86b48453156c5f841eda312192a057c0af06c1075e06b905283ab15dc7b880cf0c420ea20ddc48b17c5065e38b82ac82e71c5c209416f89160c4a018c447006105063a582e0826315bc18640f78d261a3434c80090bb102f693591e6813f125c647409da4d6452a04bc4510eb5022e06e8f888103057c0a440778b1e1c849474065876a0edc0f9404f817a025c02780650f3e02040458f0b208a01dc37b879f03ce04c2045c0810f3e16340459105193641fc311862907ba027486a83ae81170f7404f87c881030e7c3cf87f5108613d404581bb01020bc41b983f506d62c1c5dc8ce302f22afc1a78f3e81170e7c3cf87f509ea1f22040c39f0f3e39342a3869b0fea13d43f440658102050437d808b0e2e013c07b858d193644140c38f81071a14741a28341049e09341828f7500ca05bc0b2914a82df15dc325816f036101962bb84e50b1a1444063806482df3d8420680948283022c027808101ee163438b872f0aee181c6a281871f02102c27287630c723efc0b281d707bd03de04b804f0102022c1b581410dee1bfc0cb81b902de0dcc07b836707fa08a45c840f7873e0e3498d80f682df1bfc46586f70a1905060278081011615dc0a090f7071a3cec1ee4141809e02047df8d4500921f9404585771f2e181c055c38d263602aa07bc38d0dda1bfc3f287170aee1634122846b01ee192c0a0816f059e24540b9828082df189c09a9166828315dc0b7872905b207ec8b640f78dfe1f9438b857702821ca407b4197832e46840f681972342075480c41d7993644140c38717058a0a4c7da846b04920d5c1a1419786d6065c0eb81ed8dee1a7a0ebc717073e3efc6a2804903ae45b4785872b03f6132480241d7832e07563ca869e832f1bfc7df81690aee1c5c39786070b5e25743f280aa82e70b640fd809307ee01020b7cf6100963ac20a0c62117d63d840238eb081570b141c691af07b6093c7da80aa816705d40ce408b809e02040598577266e0dac0a083671876267c4cd808a828315dc99b87950dc904d67da8292824b))))) (q (q (q (ReplayFast.packedGroup 6 0x3bca160c627258509b61da83b3083507a637f82f50e661c5426341bd8e2a4af20dbc2571c09065e3a48fb506c1062629081b28227198c798900f25bd007600e8015001a006c0c44111a1ee3ea487940e9832e016c1bd918d02ce1bfc99b8113022203a42a383b307f602720cbc2d705a2065c034805b12fe15a437f8ab1023a052c3d48486832f0b4416b8595004a0b740fe897f032e2ac20d0cdfd0ea637ea0cbc05b0dfe15a40cb82c91fe61e1c08e4197800e0344529806f217e375a0c4d26b2301047629781792026436a080c00901e20402069c863029613fc1dc9282812f05e4404405b85be02cc3cb808f0e86016c185815b06f61b1c168809701a620840c483470dbe047414b81a0823b004c0f4405b81661d0c3cb805b011e04741bd86c7036e0b4404b8bc30e2e40640c38345032e052436f82e1056e0ae4875814b09c601946888c0309563cdc62b41a18e5a1ccc333900e82931c5c0c3907f02920ff41a281b107f6106415c80870d2e027208ec0b30f2e016c08180250b2a07f45bf40b3811e02cc1f185dc81670b7c05981a1023a30ec1bd82c0823b1fe40d081bd023a0b445e8411d83420bfc17e811d05a22f5208ec08f00b606e408e84ab0a4e15a486f88972162223c853888b1f9e1cdc5e18c310ffe0924617826d059e2e22186c26d178d0bfe04785270ad2016c0d082fd187a437c44588691f0e10a461942fd81660dec0d082c18f5a0eac3ce41bd8342009416041a18bba0b7c3fc81a0823b12ac293856921be2234431811c834302cc0d081bd05a22f9a08ec0bf0caa14d408e41bd8ad2023c293805b0166437c0d081bd111621a47c381b90e6e053c214811d05fe023c293856921be222c7e7873705fa09241688bda85ff02cc0de808f00b606e439b85690a4e437c44681a1029e222c7e784e10b0a1edc21284ab112e42c444790a705fe0b445ec826d0d990bfe047805b0ad2149c0a790df11163e1c434842905fb0b445ee4249a5323d5c34180d705fa1da208ec5270ad2437c4468e1d017e1954200811d10fd06f605981a1037902ce124805b011e149c79682c301660b44047852700b63cb44bf82c315610bf628791108587223c808888d0b7a222c7c381b902aa05e4889930d00d90926012824905830b4458d424992fe06f616880251639048e2c0915280b706f43cb82dd0246023c012805b02b6208413286df062a034c3968ea5149a3c2202dc7970e8616544798a6506f21c5c4e681fd01a6061c0cf814b068a0c140d8805b05be027404383fc837b0b7409182d10235034e3cb80d28203171c0804123811e0b742b485271e5a048c1688a52824722347b480df024506de37c82fd1ac61e5c95790170cce160494b412386f63d9c9218fdb049e0b0c35282c1052e01947ee40df842a083c06f40d3902e4062035c36d198500960de80a7004a013c03580d30fda27fc4fe81230e860e843c98a47189a334c0ad917b198a0bfc85089cf1971034e0358103014e16540698503036d034e05381bd009e27f412480d285cf01cc55a406b804a06f4053804f00d6422c21b406b804a029c2ca82e70e263fbc03542ffa5920afc26541bd814e013c0de876505cf048c1c9926a852701cc38742718cae0ce2124c0a7009e06f2111c36d1519048e06982d5014e13d2069c0a7009e034c0918223047b498c66d4223814e013c1118c49044f0db466c4223804a4b2406b880f014e013c06a84ab11164bdc621836d1995048e053804f004a15a40e192c9101e0f0c06b8a85151e048c54540d3814e16543d3804f004a060c2c980d3044646340e192c90726203c25b84990012058c0d88087007a4a9c26e83391b9a11dc1864223809e009405380d30b2a1e9c0f381df151e2a2c964880f01ae0fcc542411182ce1bfc089811120ed07a601083b322fe05c2095d1f91f3e011c8ba411b844e2942058d2651d35029e6c980258162009408d804f014e124a012c0b10256046c2ca81e9009e029c1028025047a26e44dd8249148e088a124c04f001e2fcc1b6879318fd08f6095811b0b2a07a402780a7040a009411e8af50f26102c9788caa847b0db408d412b8162046c095815303d2013c0538b77111a053c53984ab021a08f41b68c7f0e861bdc8bf8445077218d463a423d809e029c08d812b0b2a07a40868025040a003c5f993030f4d04ae2ca81e9009e029c1028a3715ee2bcc06a888b20a6035c07f839115d9046e01280a7009e30b4058c0a703d216541029020814f046c01280b1014e08f409593110f36013c047800f02aa1f2a11ec0b1260602c4012837d0e86013c3cb9311012e1de20c4c2651d4904ae3cd8abd02561b7c2bf846e81630b7c0538b77111e40440c481530162070c1c3888b03d2009411e8273002e0a3c1388caf029e17bc79c80d701fe092464c42719fd646b406b8c97177e2f041248bb4847b2a6454b8a7d08963faa0c4c0b1014e07a40128a6f18e230ec5bb888b1fd646b406b8c5f072208f463740b185be0db405880a716ee009444581c3070e053c5e1828f0bde3ce406b80ff0311029e08d837d0386009402780a726221e5c3a1808f001e0d84138815b10423a6c36f83250146379c3ad8e9f157a4672138c02501670b4455740a7814e02cc572423d85ce005a059c36d014e009456240a786fa070c2c9818f1fd6) (ReplayFast.packedGroup 6 0x6da00fc10d009e26841098215003e252c1b689f703861ab200fc10d009e039c972810d1342007c008816b124e0db45a189f7062e27a2074c2cf000d039e109821506e20d6a070cde7000d01b6086804f189100862a390d0803300243ad83830af64c02009c2d3000d00260868019001201b425985d700260084073406d809e01b2041d303000d01b61d980e122fe020c235806d003200242c783b713e6278c4f5849f17de22347b489bb193641044948c9f13bd039e07381a681c3013c041806d01c21e9c2e385d10cf211ac00c800913e6278c4fd86551e1e009425c8eed13760ff40ff40e182020062041c473003101b625f801880cb01b43f9401980ca0064086846a8033038408d80130032020c0ba80930232043400483b3108612ec3cf8f0b009e277c4f1887505f90386086814880cb020c08c810d01ee019447f815902ae23b2032c08302ae020c0ba810d00ca277c253811900e2165408d80130032024c00482031bee12c4070406581ee04342ca811b002600640418175012604640ac806502ae080c8fe894e80cb0464297806501ee48dc0ac88972162020c0ba810d0236055c00483b7076a1b0c06b85950026006404983b30406253c03884a701d220540878df512a21b242238dfa81ef019407b808302ea046400483b7076a282448784a7220e225c85881730d86035c23a4173821a03dc487808302ea282408c85950236004c00c8093033a47f207bc08300121d242264065810600240b98065121e411c486406582e61654041819f0236004c00c81750126046400483b300ca45fc823879310b2153450440658236004c00c808302ea024c08c810d0ba6175c2e38a2f140e1e2407b91fd00ca076c7a4419f80120ecc1da823117da28ba0b9c04f02e506760ab820282eb00241d983a682e705cc041810d02ae25320b9c1190a5e020c08683b302b223fc4fd917f085627ac4f182c322c10566297837325620874471876d0d061a5c032848301ae166c17c4119821a046c08c4083821a046c0418119809e24a2041c10d029204640a583b3009e05540a989eb0106268a0a4c04f11fd046600c801302360464048810d009e27cc4b3806f02910466086811b0012163c00984e7076a00640ac8069012618dc1368483096a11ac482852f0b32223c808819d02ea149438b811882b3043402789f3132205260a4846b120a009408e894c8293043408d80090766004c01087e5243205b44ef8de9095221d42578dea82370434004858f1936046602789ba821b0b440034107851e001a074c00909621a7434b40d18556001a051c19b01031bf4138405b871a3f6a029c7430dee45fc3b08fbd04ed01061c682e1170d005e354852a800f01040038017179e0104003811a802f001c040804f021a0c2c02993110e861e5c0d1870306f2028c80c819f05be0c143928148800f001c027810d00b64c440838016800f013c0868007004a03a2040c041009e043408c805b131a262c0ac80530f2e068c38b870306f2028c172818720fe406452e82df02e60d146108381048a0b8c0408b87181203442ab8551017e128c207821883470104027810d00b62f820acc119009e043402d804102372f84027897f021904668bf811900a61bfc7f88041009e04340d18be08233013c0868025000e0464074c0e9163904668bf801700a6013c0868107800e0db45e14053802e20e4020c04f021a014c42181190f4601045b981f103f20f04083811b03d2013c16b810c82371d3c1b6811b16362f545e882e91795041e02787f90219014e027810d0082014c3d18d95037e05641888745020d05663d18f0b06a61bfc5714107837e0ee4027810d008207e40688b7303e21e8c7858d950aee0f042ba874f06da07f408d8b1b17922f5405f81b90e6e349c0ac8bc3179605cc911825b020e2f1a0dfc04f021a01045b981f10f4636540fc8577078215d43a78d450c961bfc0a581bf06da07f408d8b1b02f202fc0dd81b9039e2f2c3f5922320222dec5e341bf878201046a286ff17f501060278249021a1e8c02083f71a6607241d681bf1db60eec1bc8bda8493496c08642118d06489a0fec883078106fe04784f482a334140c3873d02a2061c682873d037e1cf42bf83c72422497c3b0417f8afe48120a8c5d50b924842096c04f13e1034e0278964816704b430b40a78272169c30a40818b021bd41088381062a49e4340400785ba0b7c0538595010207f47f580070e860de487d8b74814f020400383ab0e860de4988908302921d6404740818e06001e2ee80070e9e02ca003c2df014e25fc003817f12fe0b440a881b90e9e0de438b8187068a093413482e106fe08bc040931b05a20db4124872f02622f2488a849f2152223416e85bd01a62df452842498df617647ba829721d602740c5c1652451001e4bf800702ff0b441b68b1a800f25fc168800702a30db45e8400792fe0db40dc874f02a2159c1688aaf17aa14bc5bb87371116223444788971f9e387485390b102fe1b7c3aa911505ba294425582db05ae2f2c0038249085a0c320bfc2d1155e2ddc44888bd0e9e0de438b872f031618642be8bc9222a127c35d4131887205fa036cf690b7a01b421f813081cf03c407341018bae040218ac5550a9e1d8c86a42ffa1aa43f217ec0710b050bd62b584f122ad0b267818e0904c2)) (q (ReplayFast.packedGroup 6 0xa412984e516f246ac0258603041e08cc062862515f20b2c163806684a70a7c1508232806b03a47cf4029806a00a419582418aae155414c836280530aa401a8029065a155c2aa828306c500c6129803080530a8c01484e504820da418e8dc11a4a111c1528dd0863b090427280350a260cf420e841f0da200a41b4830b07ee0c740548139017e077a18ecd131a3e0c748f6874f0a810c762728543011e15543b08d230ea609f60278cd084830fdc18e827d07ee00d418e830b054a090414c8753004e02848ef881b1066082218ec2a5063a090219ec33d0052155427285430ec20434027814f064e1d4c6688cc304fa15542a18761009e02fc09e813715190c9e69181cd1a8d0c766e08d250062094c154c299004d09f668984ef1a3d053e6a481cd1a4902b627280a5009e0e8462240a5814a352418d8db0814b0c741938d42806b1394275927f0546144c01a841f083a17dc15280a92402043409c855509d2139428a8543040a169c3af87090e5900d615185130f8e106c0868137006a0294054cd15039a34e2052c515040a169c3984035807a155c14c85530546083c275807f004602dc2aa82bb013900a62a9854300520a942344029841e13ac28b8245005201fc0d8829f0aae155427284eb1df645ba014c29f004e0aa408683b30982130c262843b07ee13942758513040a497401a8d6d1ac234e467d841f0bce00a41e288511162053c3a98d750e5235ea01ac2051ac210ec10784e509d600f413e816d1ad234e42f08035078a212414583b5055202b40548d6d004e029469543b5839a34521d9c5530a8611841548462875b023c0278aee8757013c56343a782ce13ea1d0cd611a7213bc6ba40678a2e144c2758066873f023c622439183d62cca032c1b900ca2afa1c7c107071a43aa194c63322060ca21c3c2d300d90e0e2b2890683b703e40ed435d8baa0d721bfc57707a5010698d804084b703e412d40198f2a0062149c4a905250b9e24782e684e30644138437d890a19ea06fc0df003d00de01b924681f303e400f437ba36e007a189c48f073d09f613e8312815f49ac057436f809e0dba049c42d0af2024a14ac29500450de60278cb680cf019c011437586da2eb21b9c6031a890dbe1b68b3286bb069c0a0434d80e60d32113c521209a062c113434f821a483c5d64345804a31ea099c5f50265024e02e83db0125017602b805c84d71c4c13542d183be2a041dd8a828557067444a422782be008a104c04f06dd053e2f387b0825b070c3568361071e465a088c10d089103ce086804f05a23124113814f009e03cc579812d004a04448928b58825b013c09682aa8223013c16880f30e8600945ac82090afe1bdc088420995e605e46248ccf04ca207a079c04f05a2312407986df0dee333c0ad820881e70b4407990188413013c667882104110aae1558113041102ae38b80aa85f71c5c37c80ab85f602aa0decf7101a1044e3ca8112800f06f4003433f9b5e001a0bfc17f000d09161228006803b007400340af815e001a15ac2b5000d08861108006843b087400343379022001a0fbc1f7000d0cd67ac8006863f3f94003431587fe001a112c225000d07e60fc800686230ef400340bd817a001a186d22f000d0bfe928800685d33d54003415982b2001a16fc665000d0b56331800685530aa400342a5854a001a115c22b000d0a7e14f800685470a8c00342a7854e001a065c0cb000d0a86150800685330a64003429b8536001a062c0c5000d0b4e16a8006851f19d4003424b8ce6001a116c22d000d030e061800684130aac125810d05ae0b4c17483df051e0824081857908920b7c2d584a103f50bf6083835a85bf055425784c1199232d40c982de85f319dc00342e984960aac13bc0070f2a0ef2125c2d3021a0aac13b83df009e33042bd82d7000e1d0c88c87950eba1d7c36f865104964c0c5ac42df89422d6213bc2d1051d092e05f848302f6233c9158cc8837b41fc80c81bd0be61bac12541139e1615dc18b86f722fe19f416f8fe70eb601243a0845704ee044c44d42e58496001a16fd1990e02351216ec24f034d0b5e0278cce85a70434009837481570cd419b8657008e02aa168c2cf029d03260648006859f490c00342c9871a0274138c38d23d503ce08680f30f2a0a3c1ef40f3821a01b4079878306da0f7a079c10d04e21e9c00382d3000e0d3c0368375009e06e40798ccf0a4e056c43f882109a23302079c0f3029d09c6027827104da0094155c10d069d09c67ff8270851f0db40364271809e09b60868b5884b7086439740418e2e07241a2400980120102126c0090629092e00482fe8227002408942498012439a122c0091a0d048e0048122846300243de40eb801203aa057c009015d02ae00480aa826b002409a40fb801203ea042c0090109088600486a6843b00242dc41f7801207da10cc009201d080e004824a83fb002424841f980120cfa05ec009017907c60048536813b002404e41e98012306a0edc0092571072600488cc837f00247da41b78012184a0d3c0091fb9068e0048680833f0024326419d80121c720cbc0091ff905d60048f7482e700247bb415980123cc20abc0090bb1008e00480228293145c0d9411b8012065a08cc16b001e01243b3410f87ee18e2080cf391fd6465a07bc2a31f1d039e164822104ba) (q (ReplayFast.packedGroup 6 0xaec3ca81f2826303ec18b412d8e8604b207dc0e105f2034407d80cb0df21bdc0b8410b809e009462340fb8286051435640dba3560bdc8cf40d98e9215ec3c28fe708e217e40f840d587ee43ba067c4a900e6176a00cc79520fe199c00c40c7845e129205bc393213d02d650d81990dfe22ca056c215060a072416440a9804a2bc2053c2911495023e63f808f07ea0f7c66b802507ba14f43448211089d023e66b83df095600941ee85690206023c65b82890a5a222c4478f87202231fc0538af502f219bc1619113012e2dec1b88cd101ae312c0a5810b0e3e0bdc8dc40a799ae009410080a70e3e0e6c7e691da814f1e9c1fe408f99ae0f7c255802507ba06e40818201011e2bd496987a701aa3b9463f888d112e12b40c385bd2162330c5be80bf0296490408a408f99ae0f7c255802507ba06e44fa89f91ee6222c4468f870b7a444c06b80d901b63d5c6618b7d02a60534418820880bb122c02e406d9886125c5334059803e008c8cb871704e100ce01980d080ab013c5d4404d817e15cc36a86330776104a014c04f08161aca00cc57b0582006437582e4800f01540ef8a73000e01345334007800e01540ef81610445001e185805503be01645218007151200a4865832106da29cc1b88a4b151a37c42bf86f721ed01560038a8909da0154533806d00523e9c36f80590402003c548406d800e13b402c82010f5a29ca02aca73000e2a2402a802901561b7c05a4055800e2a248c688fd004a08043d98163254a0a5402d4007800e0152026c6ff0155001e47e800703be1404026400791fa1e540368a81000e29ca036c06d150a016471181fb0f2a23f4539901920fe061c36f86f50c32093426b831f150501b602c8237009a15ec2c688fd0f2a388c9118dd503f647ec1688dc314e6406483f81870dd61bd43b182e480cf09248ee802280ab2a341b6805514cd016653984f314ce0db40418a8c80ab0b3c539404d91fa044a025c57705a601b402a8c4300b214440268a67092e019c0478c4100ba2ccc0f58e2318960ab40258c4c811f18f4260828707963fcc0d587290845019e169806d00aa310c2bb80590a22299c24b85b11e8e2ccc620805d8ae602fc0dd816f029621840f6405985a6007c0898055188630fc169806d189601640fa88c51882141c02e4059989601542bb806700b230b2033ca6718860b4c0368c4109b219542d5817b0721016611a8a671896015462182d300da01640f58b3303720b6c02ecfb718990166817871700b208bc04a4055803e0b4c0898055003e13942c68067046a023c0d581a900ba3efc61680770dda04d2047c08f21e230b2047c0c714ce0154033808f046a12bc2c681a5014e0f5c27b80a909ca007c0ed80fa81530b4c0368c3f095213945c5861d00e6386c3b18130814f10b4257857721ba0a9c231408f850e0f2c0d5921880cf312c0638a670aee0b4c036858d1882128c05f865500ce12d41f5804d011e396c06792fb0485023e272925f1056190c1144067818e299c62080550aee06b461f82d3185a08bc1fe8b8b0b4e0d3202ac0c70aee40ac61681870e2e40bc8da92c68097007c0f1404784260a5c1554043840200d60128ba8805b013c4fb4029821a013c51b40078af6001a013c4e5004e023c15182a5004e139401488a10aa6150c234836900960154033802d05ae00d490083ad0086169c74a86550f2a09f2021c4e50aa6150c234840306d100d62a1802d09ca00a44508027054a154c2348369009609e409b8099225a029c201402d805a145401a827923f21cba01ac04709ca00a44508027054a01542a9854308d20da4025820f09d6010c09c84d90492154c152854309ca00a44508469004e0da4025805509b2083c289848105720acc01a402d89ca00a44508027054a01542a9854308d20da402580a909b204dc09c802d008e010a016c4e50052228401382a500aa150c033855308d20da402580a909b204e42d68729026e144c28a85170a9600b432f8611041e02b414c822b006902a62aa84e50052228401382a500aa17dc13d88c90aa6155c2898481014b0ac415d836080cf139401488a1004e0a9402a85530a8611a41b4804b0a96144c28a851709be1354016848100ce182c32f40678a2e144c28a854b0052139445082a5004e154c2a1846906d2012c02a84df005a04e4187814909aa120410784e900ce195c39781b70f4e1be41d6800f1d2a35842238d1480cf00a427288a10805015627285530a8611a41b4804b0da6100a025c13d1a3e348c2208d20804f0a94013404389ca13ac0a4816c806b155c2a98042804f13942758241006a009a021c0b700cd009e02582410aaa150c021832d0ec20a8c14c8027065a0c2c0a7863f021a139401488a10ea617941048379105e20d414587b923be196405083bb1a3d010e120855509d213ac28a85170612015402182c880ab13ac27482410612012c27280291142083c2ab851700aa180400440558a86154c23485550ec2043405282d3009e01b41c58c408097090402582a3064d012e27284eb006b011c1958170806703a48fc4029805200cc02584e500522de426084c5082a116428b8035066206c40868205015100d601a8028806713945bc85530a26150c01982a308cd012e01485570aaa0154129836109ca00a45bc820f09d2012c31282208097) (ReplayFast.packedGroup 6 0x93204cc007009e076405f8093009206dc0fd8071017a375c0748098817b013c024800703d6076c0ea82cf0499024e02782d30586012400384a9013e0aac07f809303b202fc7ff821f072606dc0f5914500e2076c291837f0006169c0bb82c48127001c0248579095e04340db80930675027e16982c300be01f60278fb7077e023c188405f80be013c126405f859e013c0098171013e017c0db834f02a6001c24b82d70d1201bc13988530fb60e5c154405f871a0bf41828107071e004c003849705ae1a242c6846d005a061c7ff82a9037201f406e84290fa221bc28788e10ed21cd400e8361017a155c38b914f205e149402f8035036209c4113812b0db2169c379409f809e05c40098007092e0b5c344804907ce0c4c0db8fff055206e494f809f10aa1414029822f00690c4e00382d70d12054c0c982a9192e0c4c01a40aba35e02ac02d431b896a01220fac1f5000d0c46009800685bb09141ce4297802607ea055c0ab052e0b72187c31906363a7a0cbc04f058e065c65282428613183c305847e829b013c0a642d98ac6442203ac07100ea001c16c8034852b107c02441118222074c32a81b684db0a541364079864a01e217dc3eb0091001e027800685f3066c1868652813b1d2404e42f18dfe1c4c8eb874685d7013c0e941eb83b204b40db410d83d616aa045c10d0115042e086810a811f043404740c7821a031a172c10d05d502a608680a8805304340144007821a001a025c10d009500b6086802c85c704341a2406b821a01aa16bc10d089d0b46086836e847b043411e42cb821a1142163c10d08bd0b0e08683de855704341fa42a9821a0f72150c10d06ad0a7e08683ae852b04341784291821a1902144c10d25c908060868200850f04344f24283821a252a13ec10d13d907fe08681fe83f704340fd4253821a3202126c10d18fd090e0868cc48483043465d4239821a310211bc10d16a108d60868c748467043465f4229821a2782111c10d1885084e0868aec842304345a9420b821a31da102c10d198d07ce0868cd283e3043457741ed821a31e20f1c10d1999077e0868cca83b7043466841d9821a330a0e9c10d15d506de0868af4835f04345784199821a2b620cbc10d15ed05c60868c4a82df0434623416d821a30b20afc10d158d053e08687a6829b043459e4149821a2d520a1c10d16b904f60868b32826f04345504135821a3132098c10d18f504b624e887c811b0234024412386fa074c35886a08243108c024411f8c7a012207dc5a71c49034e30b819681730e4c17e4049809e012204bc0e9006901962c58abf00ca1fcc3a881208093004c086804901f608e47118795010607ec1fe8c72809304346398717017201241c6822f0026034a02ac22f00a901260868ae9012e02e41d28c7301f605e44ee82fb187e46cc8328ba10092099465840fb821a32dc1b68c3f059e31ca069c10d03b1025e086804f196501ee086820480a71874254929a80931d0c18b917f00921bdc2bf8717078e1cbc0298627024500d602780130069010e086854702ea0d943d38608806b043403d80351552034c0218b9300ab061c3d98717071a1eb4170815f02ca476c1648547226605d201ac10d00f6015401a80971746043458b81b9172604d4086852f02a621fc08f4097821a03ec03d8035162e06e402a842d16ee432c1c2888b111e0dc406b8f8720223d5c5d08b93025a2e2c04b811e825b3c941c491ce81f704345d2807b006a2c5c02a8569037203ec086811f8026292a07dc179092a40f43e840a7866e1564060407b821a013c09e810d009e047c086807b014e06540e88348814f043402780a7175603ec11c8bac81f704340278136814f029c08680fb009e0b3c5c940fb821a013c03d8a4b171604b407d84b509822e945d1813100ba047a098c10d009e2e945c5807b14962e9c0ad81bb023f020c58b40fb821a013c5c591190259029e053810d009e446409e40a7821a013c03d8a4b174212a43578aa9023e029c09885a707fa03ea098c10d009e2e8c5d08e23175a19541b68b8b07522e9c5a483bb119e0ca476b8e3b0dbe052c21e8338823f0434027813102861e545d6836d1716169c2578ba500f616345c9810d149640bc3d9871723b6058c1b8834b023e082c2ab9307162d050e0868131009e12bc5d285790d5e01ec52585b1162e2e4c105871705c60dc4901407b821a013c0a1814900f62aa20a4c10d009e050c2bd81491756134c88b4149821a013c0a48ba3028615ec06986af0f2a44640899291097a2e9c5d086cb174905260a184c92231050e086804f027b2eb409bc36d01f604d61678b8a826304340278fb7175d02e608680b8825b0434027837481471c4c051401787e2005a07dc10d009e2e4a064c18102ba06c205cc0251965022e0278025198d01b619f874301f60be406880c9017204342c0812d09d607141b0869506e2022c05b806c81170be4068810d0622020c3ca83f880db15841c3804f14ce2ccc621806d0372022a096c0e10dbe03ec17c80d1019204340968131026a07ec2b083ab009e299c59987ef188904d609880e1025a0be4068801f048a0c4407d80cb021a04d41fd915b0e86485c0c2809b035e169c1fc41358262038417c80d1003e09143a180fb232e4cbc35683fb0622038406580c905f2456c04d86d3057a)))) (q (q (ReplayFast.packedGroup 6 0xb41b6810702de016c098407996ee225c8588569095601bc071811c806f00dc111836d03be020c14b8e22806f0a1c055820a80630ad4068832b05ed00be0f780ed20a500ae003828703a204ec71181df06da088c055810c800f0a1c003822300560b4c1b681df0e8615ec88c87950ebe0c7c3ae82d50552068c0cd907f021900ae045820503f600743d6820a800f22bc0864005826a1a2411140019d9200043fe828b012e041c0188eb71d86095c75d82b91dc20adc11f8e70800300c475b80011daa0c3401b400180020964083803100023adc761800704aa09fc13a8df71d923aec015831904361ff47d0828b0009001e0838031005e01b40008007054e3b7c01687531dca1ca47714007800200c475b8d671c7a073401a8e93026637dc00381051ce100be00080311d6e467c06d8df7005600bc76f85e9040e1ff4145810707923b0a017c001233e37dc08380311d6e3b0c1538e3d000e39c415b8ebb08860afc770400180623adc76e85e3020e3b0c169800101a238f42fd80a1005e01e406d82070ffa200c1458833051a082431d874f0cf101e60008031020e034476e82d301e601446b28d6700da116c0ec82ed1dca053c3898009072a041c08d40019dba0b4c0798051020e00c46b28d67008a0a9c76f86b11dc23b94000806d018a117422a82ed029e1dcc3bb87750abe0d6c0a38215004600260bb836b0091000616982a71dbe3b7403c80451f22036c1aa8ee5020e00c475b8ec300021d3c3a9814f1dc6488437f800881b700c475b832506463b8c7b68e9280030824418882f1f1a0a2c000924e80f3041c0188eb71d8617fc7718753064a0824418882f1f1a0a2c03c80018002477a028c61d012d00c60838ec31aca359c15182a51c7a3b7c0288279007a08ec76e85f70f8e097435780db1daa00c4087860d06d6025418840db8266036a12ec23b1dba03cc12cc6cf1dc908ee0288279006a0a9476f8ec904be3aec15c830b1dc101461528edf054638f40838ec31bee001c7388ec904b23b74133803504de3aec028823a84b309ec15b8ebb04ba00d2082c259056e3aea003c0d7020a001a186c3191d910c2e358801285ff1a2446c42c583360b12179c0fb1bf1014e357861d00a608c46f986b885e3017c2d442ed80be16aa081c42d020504862bb806900e2017c0ed8f0b1fe21ca409040fb80e612a407d8002810b01fc04242e186d6149404a81ca85b307d416bc2690cd10b360bb8524859308b40db8604858b05c40fe42c385f611fa155c04921ea07aa081c2fb08f5025608180948553040c1a1427182060dda118c10304610246081809084d7040c26d42018206186a0fdc103040101ee081807a8277040c0fd40078276001a046c08d000d09a6264800684c312f4003412f825e001a09cc139000d03c6078800681db03b400341ef83de001a077c0ef000d028e1bd80a2849f12742e1404d893a0132059c7170165093629382d884871c441ae411ba4d6046a00ec0250039044e2808112812b0fdc04a423187ee1372113c3f707c10126210804883fb106c02441eb883a01220edc3cb009107661e7804883ab104402441cb881a01220e4c631009107061e88048836f0f3402441ad87aa01220cdc625009106463158048831f105c024418b8832012203fc07f0091021e043804882ef0fbc024417187da0122095c04f0469049602781988233013c109410d809e082a063c04f0485030e02782528167063c11840ad87e24482004c02d06da013c0b78009070d010e8e88252803b0024009c2d301e50026004804f002645fc18b86f70772052c07082350706127c44686350621004e021801303721abc00485950ad2013c016814f003a0c2c0f386ff03fe041c7628253033247441c283710c5a0bf418688191fea20a40a5832b218e047475c826106a100760168009009e0db40b6401385e61c4c016801306da4b443a48569009e088c412831080270e54935826b05e61abc0cd843905e20e543a4810705fe007411680d11fea004c7904043801216540474009871a49ac063802d0b2a013c167810705fa43ac182804303fe43cc13580091ec20b4c009814f01d2001c6ff836d006a01bc0af4009871a0bf438b8009003a02b2004c2cf020e0e3417e8305008605ac87590f30df649ac13581ff0e2e0c1c0ba824f001214840c881c901861ca4059814e818707f405892c5059a030c8e04009871a49ac2ae800880871c5c1c690eb24d6061c0c582e1059209c408d804281eb004c10040cf859e04f2063c38d05fa0c141678161062e1bdc08c40bd8ab6152407a40a586da00b204fc049099e001a00cc0190b5e007a04cc6550912109c2b9873705da10140e5883c81271334024408f809e0b8c0a6407d809e04941d4802d06da012a02fc4c10091015602a8ef104ba3bda02ac26104b23c02016c311009e00b4169808e805b01f416982c300aa041c016805f057e10247a6405f805a12d47a88bf10ab2156c052405580be0aaa016c013009e0934049809f0556015448481fb095e013c00b800700920b4c161802d018e0e3438b88af030e00d4901826902e2033c7b5822122b90156027809305520b4c1618049000e076405f809900aa02f42bb83a9035a05c412683fd018e169c0678034817b06e4024804f03b607040b888af04990156027802d00aa) (ReplayFast.packedGroup 6 0xb4000809301e6065c3da8737080a2182020c2d3063603cc2518000807f0c4400481950276002c027803f00da210c48480f3006e010c00583110012065409d8e23005a3edc02781b903260b6c020404380120b3c0a64041829605541a981f2807f00240058311032a04ec08f806c807b1234016403b885a21341478463007e089a017c2fb05550026004802f001500e60f785ab0a8a03bc23d852102f9003600581ef05ad0026004800b001a13cc01e801d066e1d341c980b924d60cbc6a281c104b6066c0ba401d86a6002a009cfb700150026004801309e604aa009c33500261384006801d09e6002c0278083066e00b42ac8039006e0264061403986360302006c013001a1b7c01c8009003a13cc01e803b009a04aa01ec04f03d900ee027814b02aa08940e983a3006900e600686df0026002400e800b0aee3fd46a281690063002c2bb83410c0e03a401a82010c3a01cc1794025891a002a006c3370ab203a41c9926b0386126400984a900120074357800b006a08040398003055203fc10f80ad0b4e069c7144009803a004c0058025001212a401c80e9006a080430e807303860e4c19b8107017203ec001926b0ab20c042d3821d1c5200c415286fd001a039a01cc013003a009419f802d001200e40a584f301d200d43a984a9009e187403986bb1182018c42e929316f6066201cc6df001612a411280350402187403987530d7623043ea8115039a37ac2d38dee8013002c02f801d0b1a00e40db81c307260cdc24c926b0e9605d410c819b001100e601c81c30016017c162857900420b7c1478243072602ba010c02108c2343421781e903220b2201cc00b0af20bc402f801d0b1a1bf437787230e5200260e18393066e02bc2aa82c502e200240ec80e901220122012c00b1c46002c00e804f0cd212bc01b813f001615e4176802d00260074279812500a2030c25483e70a6201c4203885503ae187a00ecfff0015005615880d08017013c01d800b0512007401282e3002a05bc05981630071007601d801d09da010401e8047005a00740278052808300ec02782890016011c016801d0ade02ac047813103720104051804306e2015c046808700fe07ec0df915f0932020416981e9029e066c106405781ea00ec027902f036a0104098405382da0f8c0984041803a052c023803b0016009441086df049a0ee418881fb00820b4c07984ab0002062c3998285029d010607c818903662acc14a90a3028207240c8818d029d00e60c190f105020e640438084802b011c052400b801600747968891117a225c858888f214e009429482d3062203cc25581fb01d2000401a82710efe035c029400b808e00b41b6803b009e09f40b7800b062207ec0c1801502c605741014015809e0c4400e82d301e603a401a83a3046600ec00581fb0306011c016836d02de04a413e84ed0362005415282990456009c151809506d608b4113836708ca086496e86a30461005601d804f003a14a4023802d06da05bc005831103f6060c0d882d301e603a401a83a3046601cc30e827d06720ccc3778015007203443288221100a081421680ff015900e60c182af05620d640f24015807600e404a8057259100363628611021d002e00683110076013c00e8047005a0db40b7927104fa0b4c07480f3006a12a41d18001046608c400a800b01fa1aac15e82b9029e03ac02082e51da50056023803b004609140b180b122be4b440a7400d862200ec0278047005a0db40b79271002a00340748035012a01cc1698dff029e0e5404e405ba38e0c42023d097008e1be402d80e100db0b3c095405b803a01b42938f2d111a3da42b7804701be0b4c07986f90606016c32882d50496056412d819b0c32165a02dc04700da00742938f2d11163f3c4468f690ade037c16980f3093e01bc0dc8303059e041c3a186f910d23e1c027902d00b60ba41b884f9019a3f5428780d704a61dbc17f8683021a193c056848102ae0bec11682f480df0b3c047406d809e04c402388af0075016e2a2918a808f00ec00e804f008e052c0ad810b02da03d43d94047808e020c07a404780760074276804f008e00ec00e84ed10421b7c3d680e10256016c0dc808e80b70074293887f0621011e3d6813080770074276803b009e06bc05481ff024a0b3c007815f05420994746401d8076013c02381af003a07c2023c04f00b609f40f182d300da01bc3a4807902a205fc04586f106be0e540238346811705fc2bf859109ca3f140ee87610ece05941a082d5033a07dc03dc185059901e6037804f014a05ba037c16700da013c13e839505f101b6036804f02de0db40168161026101b6864814f03cd016e012804f003a07b401ec0f50f5900ee01d802501d200d416980f316ee225c858888f2022013c03683110956045403c81cd011e09cc067403b8116016c165819500760c4403d80e9006a01bc1698dff027e053a01dc31101d2022c02d82cb032a01ec829804f00f60b4c07980b7040209f415882bf05760adc07f8117096e081401d803d092e02c40688001029e07540c5826b0e261f3414780d28117016c04182ca80db01bc188405b80b60b4c079831101d200d403c81b9009e041c045816f02a609cc3ed87dd1f0e16f455f8b7d06e208cc174831500d9022e02782cf0261016e18880e9006a0b4c0798079009e)) (q (ReplayFast.packedGroup 6 0x497c1d886430ab6071c0e181c500ce3dc47b0831100ea02fc09d8dd6800f002c001831b005a001c004400f86da08e2004c00b06360d5417d85770002007c2c680f103ea0b0c23d86a90ab2156c28c819f21ed001e00583550002013c1b6804b014e04ea001c0010016013c16980f300061d3c003839f0472138432a8013026a02641118009001e0a840af801106360bec00a84a300823ab409d85cf072602e407f8216802b041c000800b01e200e423d82d10ab2156c8dd80648023001c027800105a603cc001874f0472004c1cf84e1026a026411186550012057c150800f001604b424d83bb07d209840788ead1d52109423e85fb0c850026000804f073e002c004816d045e1eb401a83a303e900260058001020e163402782fb02da061c1c687170efa14942ab8360800f0db4001c02d0002002c0278003073e08e4003800905420134008801504450046000804f0376020c09e400985a603cc01680010006013c11c80070012088c005839f002200d41d1801586364462008c04f000600040b6801900150026000804f001204f40dd80bb029601a4878816c801307840054007809e000411c839f05a603cc005857b0002013c3ca9119000e027c1308029024600da001c003039a00240418743001615ec000801f0f2a388c3ae8d1102761bac0ac82c1006a0a94008830f1d4900460d5838101cd002600591190272388a001c7430016000c3ca8fe68007002c2bd804f00061e543758e2301063444004813b03da0e340c381f88013002c3ca857b0002013c0038009001e0a4471a4009a23204bc711400380060a9c005857b0f2a3442001c00b00061e540ad800b0af60004003800f1c69001e0fa85ac8007056c36f800b0af60b4c07982470002007c027800301b2020c063823703721fbc0e782eb0fce1e543758e231f0e21a46888d291c6a05642148235034a01dc120400380161e5436f800b0af6000400f8d110ca20b54125824f034608640cd873080030004001801106220024005804f1f6e1234003802d008e00ac0a182d3152a03ca000c0030002013c01d81d280070084005801d062200242c6857905da017c0db813b0006072c0d581a906f6005401382a505461494233842f043100561888009003a002c2bc82ed0276000c0d481ab0042063c0748035108603cc0ec82f100be00442c6804f0672001c391849705c2361c6d582631b89000e0748021004603dc14d80c5054e00d41888009003a002c2bc82ed0276210c07981d9036e0bc402f80110b1a013c0648007002a125c1418003048a01540bb8185057209440248af90e4e1492011c31100120074005857905da04ec01081d9036e017c2c680c9004a083c01382a508ce10bc2188023043201ea012c0e9006a0c44004801d0016210c079805f0022013c0128211092e000c02a8fb7056e0ae40a186f30d120422012c31100120074005857905da04ec0748035108603cc02f8011002b013c003849701ba000c37982b700a90046005801d004a00840188b79003a0bec005831b05a600540178049002201140d6803d08f60b0c184854508660acc0ab85a901a21e542e7403d80160b4c15f82b108f2034488c8452802b2de4323803d227a005201ec2fb00160c6c23d82c30a8a10d415985ab024e0342010c00b003a00042c6804f007a008418d82fb03d607f401282eb0452021c021847b0a8a154c2d585a90e4e0182021c58d057e092423c84eb0302151429287270b51009617d831b02060afc2954021807a0b4c079801d06220024005804f004a00b4023857905da04ec0038043007a013c004801d0016009401680470af2017c162828300a20a9c04d8461085e069c0104051803a002c02f82c508ca0b7c14781e880870c440dc82db0085011e16980f306220024005804f046e09040dc82db1f6e031a01ec009009e011c169803d04220c440798009001600940168a951f6e0b1a01ec31105a603cc251800b003a0c6c17d81eb007a07f2023c00b003a0c4401582d306360bec07981eb03fa128c01ec069231e42c4461800b05a60c4430c80f309461aec32a803c80570c44453800b009e00aa01dc01d00020c44004800b009e04ec09b88a700820462018c01d00020c44004800b009e15dc01883a71a8a04ec09b870506aa047c169811106360bac0bd82128063007400083110012002c02781db006204ec09b82eb06aa017418d811880630ea4005401d81d20c4401a8073001600ec2bb80010012013c00e816702d204ec10085ad05a61bfc079829f1a8a06841778030803b007401dc2d3012e002c01e80f30c3a0c44254804f001200ec0a48529000204dc005874f1f6e050c02388b711823f3c42e82e725360a4c00383e50a160eec8b1829d046d011e0058fb70012013c0a180f30622187403982550952000409b86bb0d7219441368689000e12bc1ce876b0006032c04a403b801600f40748043006a011c188803b00d9011e188804f05a603cc1d18046807700d403981b90016013c421857901e612a416d802b095e1dac01d404380163edc16780c2807f1dac16e403b80060254065803a80030c44027803f000204b40218047859e07b2021c04300020c4401f80bf0ae6002c0dc817906a6052c7b18b7a80030c4401f80bf0ae610ec00481950276002c0278041006e3edc711848b084e) (q (ReplayFast.packedGroup 4 0xc1c1828005000f005c110803e800b013c000800b0006210c079874f047a001416881b9002100160058003108603cc0278001000e0db41cf815f0e9e08f400680e5066e0e4c01b80050e96085c24b80d70c3e21cc45b80890ea61ada003c00b0006210c07985790002013c003802d1f6e01f41b6823d02be003c87b8015027a003407283930202048401b80d7092e187c90a4015801e001c000800b005a000c1b6810700fa013c0af857902da0e34182801506c2156c00c864b016a052c23180bd04d2017c0c980368033139400580030af216340038001005a0db400a90c3001e013c03e816d060a43dc1ec8058802b0004003802d0016000c4218fb7009e08f4079807d037210e400f8175002e004601b82db0621003e0278001000e00b4004c36d05fa0e340b640078a36002a001c001003e002c0018113000600b4003800905a603cc000800b009e3edc03e803706da0ab409a40098002013c0358238800f00b4000804f001e001c00580030aee000400f804f014a012c08380090022005400d81c5003200741a0864b1a8a00cc0a291c70a3205cc07885590159007600586fb06e50066001800b0aee004402d80d0802b002c0018577000243cc0b580d50c95004689c81bc8013000400582d30006013c052804b02be001c2bb801f0b1a) (ReplayFast.packedGroup 2 0x2c001800d000a00040278008800b002c001884301e6000400f804f000a0b640098fff001e00b411e836d05a206e416d816d04460c1c1828006801f002c13b8002800b002c7db800b00060014006c2770059001600580030002007c027836d02da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34887 : (runProg 6 (evenMask 217) (s34887,get4 s34887 0) p34887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h30 h64 h78 h87 h88 h92 h93 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34887 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),Z4592,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1858,(R Z5479 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6785,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨(R Z1039 u92 92),Z4859,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2048,(R Z5671 u27 27),Z2048,Z2048⟩,⟨Z2786,Z7159,Z2786,Z2786⟩⟩,⟨⟨Z348,Z4016,Z348,Z348⟩,⟨(R u93 Z1286 93),Z5036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2212 43),Z5976,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2989,(R Z7525 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z542 107),(R Z4331 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1603 87),(R Z5322 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2363 109),Z6298,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4692,Z907,Z907⟩,⟨(R Z1888 u108 108),(R Z5499 u22 22),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R Z2652 u60 60),Z6872,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,Z4927,Z1128,Z1128⟩,⟨Z2064,(R Z5696 u27 27),Z2064,Z2064⟩,⟨(R u87 Z2828 87),(R Z7247 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4074 u27 27),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1323,(R Z5213 u22 22),Z1323,Z1323⟩,⟨(R u107 Z2239 107),Z6078,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z590 u16 16),Z4430,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1626 30),Z5373,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2475,Z6434,Z2475,Z2475⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u27 27),(R Z4772 u27 27),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z6929 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3831,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1186 87),(R Z4964 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2086,Z5764,Z2086,Z2086⟩,⟨(R u88 Z2873 88),(R Z7325 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),(R Z5250 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),Z6182,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z659 109),(R Z4484 u27 27),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,Z5417,Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z6646,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z4811 u22 22),Z1003,Z1003⟩,⟨Z1990,Z5638,Z1990,Z1990⟩,⟨Z2768,(R Z7026 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z321 u23 23),Z3884,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4997 u27 27),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5792,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2952,(R Z7385 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z495,Z4252,Z495,Z495⟩,⟨(R (R u93 Z1516 93) u94 94),Z5286,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2329,(R Z6266 u16 16),Z2329,Z2329⟩,(R Z3209 u94 94)⟩,⟨⟨Z774,Z4558,Z774,Z774⟩,⟨Z1781,(R (R Z5449 u22 22) u27 27),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6742,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R Z5483 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z183,Z3756,Z183,Z183⟩,⟨(R (R Z1065 u22 22) u23 23),Z4863,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2052,(R Z5680 u27 27),Z2052,Z2052⟩,⟨Z2795,(R Z7171 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z360,Z4028,Z360,Z360⟩,⟨Z1304,Z5046,Z1304,Z1304⟩,⟨(R u43 Z2221 43),Z6006,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2997,(R (R Z7696 u64 64) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z551 107),(R Z4344 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1607 87),(R Z5340 u27 27),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6328,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z4708,Z924,Z924⟩,⟨(R u45 Z1904 45),(R Z5505 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2665 124),(R Z6883 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨Z2068,(R Z5701 u27 27),Z2068,Z2068⟩,⟨(R u87 Z2832 87),Z7272,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u88 Z391 88),Z4084,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1327,(R Z5217 u22 22),Z1327,Z1327⟩,⟨(R u43 Z2244 43),(R Z6098 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3089 124)⟩,⟨⟨Z596,Z4448,Z596,Z596⟩,⟨Z1661,Z5377,Z1661,Z1661⟩,⟨(R Z2482 u108 108),(R Z6540 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z4787 u27 27),Z970,Z970⟩,⟨Z1964,Z5613,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z6945 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z3847,Z289,Z289⟩,⟨(R u87 Z1193 87),Z4982,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2090,Z5770,Z2090,Z2090⟩,⟨Z2880,(R (R Z7356 u16 16) u92 92),Z2880,Z2880⟩⟩,⟨⟨Z455,(R Z4208 u27 27),Z455,Z455⟩,⟨Z1424,(R Z5254 u27 27),Z1424,Z1424⟩,⟨(R u109 Z2317 109),Z6226,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z4496 u27 27),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1756,(R Z5435 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6658,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R Z1011 u24 24),Z4832,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1994,Z5643,Z1994,Z1994⟩,⟨Z2772,(R Z7036 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z331,Z3970,Z331,Z331⟩,⟨(R u88 Z1243 88),Z5012,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5827,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2972 u60 60),(R Z7392 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z505,Z4280,Z505,Z505⟩,⟨(R u30 Z1532 30),Z5301,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6274 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z809,Z4566,Z809,Z809⟩,⟨(R u43 Z1802 43),(R Z5464 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z6757,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4648,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R Z5488 u22 22),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z188,Z3761,Z188,Z188⟩,⟨(R u87 Z1072 87),Z4870,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2056,(R Z5685 u27 27),Z2056,Z2056⟩,⟨(R u87 Z2817 87),(R Z7181 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4056,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u30 Z1312 30),(R Z5193 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2225 43),(R Z6028 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7765 u64 64) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4362 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1611 93),Z5350,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6350,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,(R Z4736 u22 22),Z931,Z931⟩,⟨(R u109 Z1925 109),(R Z5590 u27 27),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2671 124),Z6910,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4954 u22 22) u27 27),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2078,Z5755,Z2078,Z2078⟩,⟨Z2841,(R Z7289 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u88 Z395 88),Z4100,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1353,(R Z5235 u27 27),Z1353,Z1353⟩,⟨(R u43 Z2251 43),Z6118,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4462,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5384,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u108 108),(R Z6562 u92 92),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z981 87),(R Z4800 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1969,Z5623,Z1969,Z1969⟩,⟨Z2734,(R (R Z7000 u64 64) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4986,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2094,Z5777,Z2094,Z2094⟩,⟨(R u88 Z2885 88),(R Z7374 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u14 Z470 14),Z4224,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5269,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 Z2321 109),(R Z6238 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u30 Z3165 30)⟩,⟨⟨Z724,(R Z4500 u27 27),Z724,Z724⟩,⟨Z1771,(R Z5439 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6694,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3394⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨Z1018,Z4837,Z1018,Z1018⟩,⟨Z2018,Z5652,Z2018,Z2018⟩,⟨Z2777,(R Z7062 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u87 Z336 87),(R Z3992 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u88 Z1247 88),Z5016,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2176,Z5858,Z2176,Z2176⟩,⟨Z2978,Z7405,Z2978,Z2978⟩⟩,⟨⟨(R Z510 u78 78),Z4312,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,Z5312,Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z6282 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3237⟩,⟨⟨Z813,Z4574,Z813,Z813⟩,⟨(R u107 Z1827 107),(R Z5468 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z6764 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4672,Z897,Z897⟩,⟨Z1882,(R Z5494 u22 22),Z1882,Z1882⟩,⟨Z2628,(R Z6868 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z192,Z3765,Z192,Z192⟩,⟨(R u88 Z1122 88),Z4903,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2060,(R Z5691 u27 27),Z2060,Z2060⟩,⟨Z2821,(R Z7186 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u88 Z382 88),Z4069,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1318 30),Z5206,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2235 107),Z6050,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3037 107),(R Z7839 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z579,(R Z4421 u27 27),Z579,Z579⟩,⟨(R u87 Z1615 87),(R Z5358 u27 27),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),Z6406,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4745,Z936,Z936⟩,⟨Z1939,(R Z5594 u27 27),Z1939,Z1939⟩,⟨Z2677,(R (R Z6922 u16 16) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4959 u22 22),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2082,Z5760,Z2082,Z2082⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z399 88),Z4116,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5243,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2309 45),(R Z6170 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4474 u27 27),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1731,Z5406,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6612,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R Z4805 u22 22),Z992,Z992⟩,⟨Z1982,Z5630,Z1982,Z1982⟩,⟨(R Z2759 u22 22),(R Z7021 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z4992 u27 27),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2098,Z5784,Z2098,Z2098⟩,⟨(R u113 Z2928 113),(R Z7380 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4236,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1509 93),Z5273,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2325 109),(R (R Z6253 u16 16) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3205⟩,⟨⟨(R Z749 u16 16),(R Z4508 u27 27),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,(R (R Z5445 u22 22) u27 27),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3405⟩⟩,⟨⟨⟨Z165,Z3712,Z165,Z165⟩,⟨(R u88 Z1027 88),(R Z4844 u27 27),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2043,(R Z5666 u27 27),Z2043,Z2043⟩,⟨Z2781,Z7076,Z2781,Z2781⟩⟩,⟨⟨(R u87 Z343 87),(R Z4003 u27 27),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1278 u27 27),Z5023,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2202 u108 108),Z5960,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u124 Z2985 124),(R (R Z7452 u64 64) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4322 u22 22) u27 27),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1599 93),(R Z5318 u22 22),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2357 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3258⟩,⟨⟨Z823,Z4583,Z823,Z823⟩,⟨Z1849,(R Z5473 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z6774 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z828,Z4600,Z828,Z828⟩,⟨Z1859,(R Z5480 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z3735,Z178,Z178⟩,⟨Z1042,Z4860,Z1042,Z1042⟩,⟨Z2049,(R Z5675 u27 27),Z2049,Z2049⟩,⟨Z2787,Z7160,Z2787,Z2787⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨(R u93 Z1287 93),Z5040,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2213 43),Z5978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2990,(R (R Z7530 u64 64) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z545 107),(R Z4332 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1604,(R Z5323 u22 22),Z1604,Z1604⟩,⟨(R Z2381 u78 78),(R Z6312 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z908 u22 22),Z4696,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1889 u108 108),(R Z5501 u22 22),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2659 124),(R Z6873 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1133 88),Z4931,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2065,(R Z5697 u27 27),Z2065,Z2065⟩,⟨(R u87 Z2829 87),(R Z7250 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z388,(R Z4075 u27 27),Z388,Z388⟩,⟨(R u30 Z1324 30),(R Z5214 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2240 107),Z6086,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z591 u16 16),Z4432,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5374,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2476,Z6438,Z2476,Z2476⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4774,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1956,Z5610,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z6930 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z3832,Z276,Z276⟩,⟨(R u87 Z1187 87),(R Z4965 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2087,Z5766,Z2087,Z2087⟩,⟨Z2874,(R Z7326 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),(R Z5251 u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6194 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4488 u27 27),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1748,(R (R Z5431 u22 22) u27 27),Z1748,Z1748⟩,⟨(R u113 Z2507 113),(R Z6650 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z4812 u22 22),Z1004,Z1004⟩,⟨Z1991,Z5639,Z1991,Z1991⟩,⟨Z2769,(R Z7030 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z323 u23 23),Z3885,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 Z1238 88),(R Z4998 u27 27),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5805,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2963,(R Z7386 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z499,(R Z4268 u27 27),Z499,Z499⟩,⟨(R (R u93 Z1517 93) u94 94),Z5290,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2330 45),(R Z6268 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3210 u94 94)⟩,⟨⟨Z775,Z4560,Z775,Z775⟩,⟨Z1782,(R (R Z5450 u22 22) u27 27),Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6747 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4628,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R Z5484 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6812,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨(R (R Z1067 u22 22) u29 29),Z4864,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2053,(R Z5681 u27 27),Z2053,Z2053⟩,⟨Z2804,(R Z7173 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z366,Z4036,Z366,Z366⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z6008,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R Z7742 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R Z4350 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1608,Z5342,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6332,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4716,Z926,Z926⟩,⟨(R u45 Z1905 45),(R Z5508 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2668 124),(R Z6885 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1146 u94 94),Z4946,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2069,(R Z5703 u27 27),Z2069,Z2069⟩,⟨(R u87 Z2833 87),(R Z7277 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z392,Z4088,Z392,Z392⟩,⟨Z1341,(R Z5218 u22 22),Z1341,Z1341⟩,⟨(R u43 Z2246 43),(R Z6106 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z602,Z4450,Z602,Z602⟩,⟨(R u88 Z1671 88),Z5378,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R Z2483 u108 108),(R Z6546 u92 92),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z4789,Z971,Z971⟩,⟨Z1965,Z5615,Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R Z6958 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R u87 Z1194 87),Z4983,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2091,Z5772,Z2091,Z2091⟩,⟨(R u88 Z2881 88),(R (R Z7358 u16 16) u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨Z1425,(R Z5256 u27 27),Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R Z6232 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R Z4497 u27 27),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1768,(R Z5436 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩⟩,⟨⟨⟨Z146,Z3682,Z146,Z146⟩,⟨(R Z1012 u24 24),Z4833,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1995,Z5645,Z1995,Z1995⟩,⟨Z2774,(R Z7037 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u87 Z332 87),Z3976,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 Z1244 88),Z5013,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5839,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2973 124),(R Z7393 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4296,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5302,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u45 Z2334 45),(R Z6276 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z810,Z4568,Z810,Z810⟩,⟨(R u107 Z1815 107),(R Z5465 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6758,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z5490 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z3762,Z189,Z189⟩,⟨(R u93 Z1076 93),Z4887,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2057,(R Z5686 u27 27),Z2057,Z2057⟩,⟨Z2818,(R Z7182 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4060,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u30 Z1313 30),Z5195,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2232 107),Z6034,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7822 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z559,(R Z4364 u22 22),Z559,Z559⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5353 u27 27),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4738,Z932,Z932⟩,⟨(R u109 Z1930 109),(R Z5591 u27 27),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2672 124),Z6911,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4956 u22 22),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2079,Z5756,Z2079,Z2079⟩,⟨(R Z2861 u64 64),(R Z7291 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u88 Z396 88),Z4104,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5237,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2299 45),(R Z6132 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4464,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5397,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6568 u64 64) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z986,(R (R Z4801 u22 22) u27 27),Z986,Z986⟩,⟨Z1975,Z5624,Z1975,Z1975⟩,⟨Z2746,Z7010,Z2746,Z2746⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4987,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2095,Z5778,Z2095,Z2095⟩,⟨(R u88 Z2886 88),(R (R Z7376 u16 16) u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u14 Z471 14),Z4228,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1436 u27 27) u60 60),Z5270,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2322 109),(R Z6240 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u30 Z3176 30)⟩,⟨⟨(R Z746 u16 16),(R Z4505 u27 27),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R Z5441 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6698 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩⟩,⟨⟨⟨Z160,Z3707,Z160,Z160⟩,⟨Z1019,(R Z4839 u27 27),Z1019,Z1019⟩,⟨Z2020,(R Z5663 u27 27),Z2020,Z2020⟩,⟨Z2778,(R Z7064 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z340 87),Z4000,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 Z1253 88),Z5017,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2177,Z5862,Z2177,Z2177⟩,⟨Z2979,(R Z7410 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z511 u78 78),(R Z4318 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,(R Z5314 u22 22),Z1582,Z1582⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6284 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3239⟩,⟨⟨Z820,Z4576,Z820,Z820⟩,⟨(R u107 Z1828 107),(R Z5469 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z904 u22 22),Z4676,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1884 u108 108),(R Z5495 u22 22),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2638,Z6869,Z2638,Z2638⟩⟩,⟨⟨Z193,Z3767,Z193,Z193⟩,⟨(R u88 Z1124 88),(R Z4922 u22 22),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2061,(R Z5692 u27 27),Z2061,Z2061⟩,⟨(R u87 Z2822 87),(R (R Z7187 u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z384,Z4071,Z384,Z384⟩,⟨(R u30 Z1319 30),(R Z5209 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2236 107),(R Z6064 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3041 107),(R Z7841 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4422 u27 27),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1616 87),(R Z5359 u27 27),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6410 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4749,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1943,(R Z5596 u27 27),Z1943,Z1943⟩,⟨Z2681,(R Z6925 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z249 14),Z3828,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4960 u22 22),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7314 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z401,Z4120,Z401,Z401⟩,⟨Z1400,Z5245,Z1400,Z1400⟩,⟨(R u45 Z2310 45),(R Z6172 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4476 u27 27),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1742,Z5407,Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R Z6628 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R Z4807 u22 22),Z993,Z993⟩,⟨Z1986,Z5631,Z1986,Z1986⟩,⟨Z2762,Z7023,Z2762,Z2762⟩⟩,⟨⟨Z305,Z3880,Z305,Z305⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4994 u27 27),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2099,Z5788,Z2099,Z2099⟩,⟨(R u113 Z2937 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4240,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5275,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6254 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3206 u94 94)⟩,⟨⟨Z758,(R Z4512 u27 27),Z758,Z758⟩,⟨Z1778,(R (R Z5446 u22 22) u27 27),Z1778,Z1778⟩,⟨Z2522,Z6725,Z2522,Z2522⟩,Z3432⟩⟩,⟨⟨⟨Z172,Z3713,Z172,Z172⟩,⟨(R u88 Z1028 88),(R Z4845 u27 27),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2044,(R Z5667 u27 27),Z2044,Z2044⟩,⟨Z2782,Z7080,Z2782,Z2782⟩⟩,⟨⟨Z344,(R Z4004 u27 27),Z344,Z344⟩,⟨(R u93 Z1281 93),Z5027,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2203 u108 108),(R Z5966 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 Z2986 124),Z7463,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4324 u22 22) u27 27),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5319 u22 22),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 Z2358 109),(R (R Z6290 u16 16) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3260⟩,⟨⟨(R Z824 u78 78),Z4584,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1850,(R Z5475 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6775 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),Z4608,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1861,(R Z5481 u22 22),Z1861,Z1861⟩,⟨Z2574,(R Z6792 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z181,Z3737,Z181,Z181⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4861,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2050,(R Z5676 u27 27),Z2050,Z2050⟩,⟨Z2789,(R Z7162 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z354,Z4024,Z354,Z354⟩,⟨(R u93 Z1292 93),Z5043,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2214 43),(R Z5992 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2991,Z7554,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z547 107),(R Z4336 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1605,(R Z5325 u22 22),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6320,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3293⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨Z920,Z4702,Z920,Z920⟩,⟨Z1890,(R Z5502 u22 22),Z1890,Z1890⟩,⟨(R u124 Z2662 124),(R Z6877 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1134 88),Z4935,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2066,(R Z5698 u27 27),Z2066,Z2066⟩,⟨Z2830,(R (R Z7256 u64 64) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u88 Z389 88),(R Z4076 u27 27),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u30 Z1325 30),(R Z5215 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R (R u107 Z2241 107) u108 108),Z6094,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z592,Z4440,Z592,Z592⟩,⟨(R u88 Z1659 88),Z5375,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨Z2477,Z6442,Z2477,Z2477⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z967 87),Z4782,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1959,Z5611,Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,Z3842,Z283,Z283⟩,⟨(R u87 Z1190 87),(R Z4979 u27 27),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2088,Z5767,Z2088,Z2088⟩,⟨Z2878,(R (R Z7331 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z5252 u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6196 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4492 u27 27),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,(R Z5433 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z6654,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R Z4826 u27 27),Z1005,Z1005⟩,⟨Z1992,Z5641,Z1992,Z1992⟩,⟨Z2770,(R Z7033 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,⟨(R u88 Z1241 88),(R Z5000 u27 27),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5823,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2965,(R (R Z7387 u16 16) u64 64),Z2965,Z2965⟩⟩,⟨⟨Z500,Z4274,Z500,Z500⟩,⟨(R u93 Z1518 93),Z5292,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2331 45),(R Z6270 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3211⟩,⟨⟨Z776,Z4562,Z776,Z776⟩,⟨Z1784,(R (R Z5452 u22 22) u27 27),Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R Z6748 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4636,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R Z5486 u22 22),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨(R (R Z1068 u23 23) u29 29),Z4866,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2054,(R Z5682 u27 27),Z2054,Z2054⟩,⟨Z2815,(R (R Z7178 u16 16) u92 92),Z2815,Z2815⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4044,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u30 Z1308 30),Z5052,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2223 43),Z6012,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),(R Z7756 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4352 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5345,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6338,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3587,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,Z4720,Z927,Z927⟩,⟨(R u109 Z1918 109),(R Z5588 u27 27),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2669 124),(R Z6900 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4950,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2076,(R Z5704 u27 27),Z2076,Z2076⟩,⟨Z2834,Z7279,Z2834,Z2834⟩⟩,⟨⟨(R u88 Z393 88),Z4092,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1342,(R Z5220 u22 22),Z1342,Z1342⟩,⟨(R u43 Z2247 43),(R Z6108 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R Z613 u108 108),Z4452,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5380,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R Z2484 u108 108),(R Z6548 u92 92),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3320⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨(R u87 Z979 87),Z4793,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1966,Z5616,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z6993 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1200 87),Z4984,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2092,Z5774,Z2092,Z2092⟩,⟨(R u88 Z2882 88),(R (R Z7360 u16 16) u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u14 Z460 14),Z4216,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1427,(R Z5257 u27 27),Z1427,Z1427⟩,⟨(R u109 Z2319 109),(R Z6234 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4498 u27 27),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1769,(R Z5437 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z6670 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3392⟩⟩,⟨⟨⟨Z152,Z3683,Z152,Z152⟩,⟨(R Z1014 u24 24),Z4834,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1996,Z5646,Z1996,Z1996⟩,⟨Z2775,Z7050,Z2775,Z2775⟩⟩,⟨⟨(R u87 Z334 87),Z3984,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 Z1245 88),Z5014,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2155,Z5841,Z2155,Z2155⟩,⟨(R u124 Z2975 124),(R (R Z7394 u16 16) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4300,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R u14 Z1538 14) 30),Z5305,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u45 Z2335 45),(R Z6278 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z811,Z4570,Z811,Z811⟩,⟨(R u107 Z1818 107),(R Z5466 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6761,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R Z5492 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6858,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3763,Z190,Z190⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4892,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2058,(R Z5688 u27 27),Z2058,Z2058⟩,⟨Z2819,(R Z7184 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4062 u22 22),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u30 Z1314 30),(R Z5196 u27 27),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2233 107),(R Z6038 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7829 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z565,(R Z4366 u22 22),Z565,Z565⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5356 u27 27),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,(R Z4739 u27 27),Z933,Z933⟩,⟨(R u109 Z1931 109),(R Z5592 u27 27),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,(R Z6916 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4957 u22 22),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2080,Z5757,Z2080,Z2080⟩,⟨(R Z2863 u24 24),(R (R Z7297 u16 16) u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z397,Z4108,Z397,Z397⟩,⟨(R (R Z1355 u92 92) u94 94),Z5241,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2300 45),Z6140,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3105⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4466,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5401,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z6606,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z4803 u22 22),Z989,Z989⟩,⟨Z1976,Z5626,Z1976,Z1976⟩,⟨Z2748,(R Z7015 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z299 u78 78),Z3874,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4989,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2096,Z5779,Z2096,Z2096⟩,⟨Z2887,(R Z7377 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u14 Z472 14),Z4232,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1503 93),Z5271,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2323 109),(R Z6242 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z747 u16 16),(R Z4506 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1773,(R Z5442 u22 22),Z1773,Z1773⟩,⟨(R u113 Z2519 113),(R Z6708 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3397⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨(R u88 Z1022 88),(R Z4842 u27 27),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2021,(R Z5664 u27 27),Z2021,Z2021⟩,⟨Z2779,(R Z7065 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z341,(R Z4001 u27 27),Z341,Z341⟩,⟨(R (R Z1275 u27 27) u29 29),Z5019,(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨Z2178,Z5868,Z2178,Z2178⟩,⟨(R u124 Z2983 124),(R Z7443 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z512,(R Z4320 u22 22),Z512,Z512⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R Z5315 u22 22) u27 27),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6286 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3242⟩,⟨⟨Z821,Z4581,Z821,Z821⟩,⟨Z1833,(R Z5471 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6772 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z905 u22 22),Z4680,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1885 u108 108),(R Z5497 u22 22),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2647,Z6870,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3769,Z194,Z194⟩,⟨(R u88 Z1125 88),Z4924,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2062,(R Z5693 u27 27),Z2062,Z2062⟩,⟨(R u87 Z2823 87),Z7196,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u88 Z385 88),Z4072,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 Z1320 30),(R (R Z5210 u22 22) u27 27),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2237 107),Z6072,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3042 107),(R Z7850 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4423 u27 27),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5361 u27 27),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6422,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4769 u22 22),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1949,(R Z5597 u27 27),Z1949,Z1949⟩,⟨(R u49 Z2687 49),(R Z6926 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3829,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4961 u22 22),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2084,Z5762,Z2084,Z2084⟩,⟨Z2867,(R (R Z7319 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R Z5248 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2311 45),Z6174,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4480 u27 27),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1743,Z5410,Z1743,Z1743⟩,⟨(R u49 Z2499 49),Z6630,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R Z4808 u22 22),Z997,Z997⟩,⟨Z1987,Z5632,Z1987,Z1987⟩,⟨Z2763,Z7024,Z2763,Z2763⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z4995 u27 27),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2100,Z5789,Z2100,Z2100⟩,⟨Z2942,(R Z7383 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z488,Z4246,Z488,Z488⟩,⟨(R (R u93 Z1514 93) u94 94),Z5276,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z772,Z4554,Z772,Z772⟩,⟨Z1779,(R (R Z5447 u22 22) u27 27),Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z6730 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3433⟩⟩,⟨⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1031,(R Z4847 u27 27),Z1031,Z1031⟩,⟨Z2046,(R Z5668 u27 27),Z2046,Z2046⟩,⟨Z2783,(R Z7131 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z345 87),Z4010,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1283,Z5030,Z1283,Z1283⟩,⟨(R Z2204 u108 108),(R Z5968 u16 16),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2987 124),Z7477,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4329 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1601 93),(R Z5320 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2360 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3261⟩,⟨⟨(R Z825 u78 78),Z4586,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1853,(R Z5476 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6777 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R Z5482 u22 22),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z3738,Z182,Z182⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4862,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2051,(R Z5678 u27 27),Z2051,Z2051⟩,⟨Z2792,(R Z7169 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z357,Z4026,Z357,Z357⟩,⟨(R u93 Z1293 93),Z5045,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2217 43),Z6000,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2992,(R Z7617 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z548 107),(R Z4340 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1606 87),(R Z5326 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6326,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z4704,Z923,Z923⟩,⟨(R u45 Z1892 45),(R Z5504 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2663 124),(R Z6880 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1137 88),(R Z4937 u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2067,(R Z5700 u27 27),Z2067,Z2067⟩,⟨(R u87 Z2831 87),(R Z7271 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z390,Z4082,Z390,Z390⟩,⟨(R u30 Z1326 30),(R Z5216 u22 22),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2243 43),(R Z6097 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3083 124)⟩,⟨⟨Z593,Z4444,Z593,Z593⟩,⟨(R u88 Z1660 88),Z5376,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2481,(R Z6538 u92 92),Z2481,Z2481⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z968 87),(R Z4784 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1962,Z5612,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6940,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,Z3843,Z286,Z286⟩,⟨(R u87 Z1192 87),Z4981,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2089,Z5769,Z2089,Z2089⟩,⟨(R u88 Z2879 88),(R (R Z7354 u16 16) u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z5253 u27 27),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4494 u27 27),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R Z5434 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6656,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨Z1009,Z4828,Z1009,Z1009⟩,⟨Z1993,Z5642,Z1993,Z1993⟩,⟨Z2771,(R Z7035 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z329 87),(R Z3926 u27 27),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 Z1242 88),(R Z5001 u27 27),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5826,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2968 u60 60),(R Z7388 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z501,Z4276,Z501,Z501⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5299,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u45 Z2332 45),(R Z6272 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3229⟩,⟨⟨Z808,Z4564,Z808,Z808⟩,⟨(R u43 Z1789 43),(R (R Z5453 u22 22) u27 27),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z6754 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4644,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R Z5487 u22 22),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z6842 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,Z3760,Z187,Z187⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4867,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2055,(R Z5683 u27 27),Z2055,Z2055⟩,⟨Z2816,(R Z7180 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z375 u16 16),Z4048,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1309,Z5056,Z1309,Z1309⟩,⟨(R u43 Z2224 43),Z6018,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),(R Z7757 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4356 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1610 93),Z5346,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4732,Z930,Z930⟩,⟨(R u109 Z1924 109),(R Z5589 u27 27),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,(R Z6901 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4953 u22 22),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2077,(R Z5707 u27 27),Z2077,Z2077⟩,⟨Z2840,Z7280,Z2840,Z2840⟩⟩,⟨⟨Z394,Z4096,Z394,Z394⟩,⟨Z1343,(R Z5221 u22 22),Z1343,Z1343⟩,⟨(R u43 Z2249 43),Z6112,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4456,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1678,Z5381,Z1678,Z1678⟩,⟨Z2485,(R Z6552 u92 92),Z2485,Z2485⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z980 87),Z4797,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1967,Z5619,Z1967,Z1967⟩,⟨Z2731,(R Z6995 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4985,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2093,Z5775,Z2093,Z2093⟩,⟨(R u88 Z2884 88),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u14 Z466 14),Z4220,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1430,Z5268,Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R Z6236 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4499 u27 27),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1770,(R Z5438 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6688 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3393⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨(R u88 Z1016 88),Z4836,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2017,Z5648,Z2017,Z2017⟩,⟨Z2776,(R Z7052 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,⟨(R u88 Z1246 88),Z5015,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2175,Z5855,Z2175,Z2175⟩,⟨(R u124 Z2976 124),(R (R Z7396 u16 16) u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4308,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),Z5308,(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6280 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z812,Z4572,Z812,Z812⟩,⟨(R u107 Z1819 107),(R Z5467 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z6763 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4668,Z883,Z883⟩,⟨Z1879,(R Z5493 u22 22),Z1879,Z1879⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨Z191,Z3764,Z191,Z191⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4899,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2059,(R Z5689 u27 27),Z2059,Z2059⟩,⟨(R u87 Z2820 87),(R Z7185 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z380,(R Z4064 u22 22),Z380,Z380⟩,⟨Z1316,Z5198,Z1316,Z1316⟩,⟨(R u107 Z2234 107),(R Z6040 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7833,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z573,(R Z4368 u22 22),Z573,Z573⟩,⟨(R u93 Z1614 93),(R Z5357 u27 27),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R Z6400 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3606,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4741,Z934,Z934⟩,⟨(R u109 Z1936 109),(R Z5593 u27 27),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2674 124),(R Z6919 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4958 u22 22),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2081,Z5759,Z2081,Z2081⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7301 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z398 88),Z4114,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5242,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2301 45),(R Z6168 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5404,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),Z6608,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,(R Z4804 u22 22),Z991,Z991⟩,⟨Z1981,Z5628,Z1981,Z1981⟩,⟨(R Z2757 u22 22),Z7016,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4990,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2097,Z5781,Z2097,Z2097⟩,⟨(R u49 Z2902 49),(R Z7379 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z475,Z4234,Z475,Z475⟩,⟨(R u93 Z1504 93),Z5272,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2324 109),(R Z6244 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3195⟩,⟨⟨(R Z748 u16 16),(R Z4507 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,(R (R Z5444 u22 22) u27 27),Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R Z6715 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3399⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,⟨Z1025,(R Z4843 u27 27),Z1025,Z1025⟩,⟨Z2022,(R Z5665 u27 27),Z2022,Z2022⟩,⟨Z2780,(R (R Z7067 u16 16) u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u87 Z342 87),(R Z4002 u27 27),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1276 u27 27) u29 29),Z5020,(R (R Z1276 u27 27) u29 29),(R (R Z1276 u27 27) u29 29)⟩,⟨Z2201,Z5871,Z2201,Z2201⟩,⟨(R u124 Z2984 124),(R Z7447 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4321 u22 22) u27 27),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R Z5317 u22 22),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u109 Z2356 109),(R Z6288 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3246⟩,⟨⟨Z822,Z4582,Z822,Z822⟩,⟨Z1837,(R Z5472 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z6773 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3555,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u22 22),Z4688,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1887 u108 108),(R Z5498 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R Z2650 u60 60),Z6871,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z4925 u27 27),Z1127,Z1127⟩,⟨Z2063,(R Z5694 u27 27),Z2063,Z2063⟩,⟨Z2827,(R Z7201 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z386,(R Z4073 u27 27),Z386,Z386⟩,⟨Z1322,(R Z5212 u22 22),Z1322,Z1322⟩,⟨(R u107 Z2238 107),Z6074,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),(R Z7851 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4424 u27 27),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1625,(R Z5362 u27 27),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z6430,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u23 23),Z4771,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1950,Z5608,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z6928 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3830,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4962 u22 22),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2085,Z5763,Z2085,Z2085⟩,⟨Z2872,(R Z7324 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z429,(R Z4194 u22 22),Z429,Z429⟩,⟨(R Z1408 u92 92),(R Z5249 u27 27),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),Z6176,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z657 109),(R Z4481 u27 27),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1745,Z5413,Z1745,Z1745⟩,⟨(R u49 Z2505 49),Z6638,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3660,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,(R Z4809 u22 22),Z998,Z998⟩,⟨Z1988,Z5636,Z1988,Z1988⟩,⟨Z2764,Z7025,Z2764,Z2764⟩⟩,⟨⟨Z315,Z3882,Z315,Z315⟩,⟨(R u88 (R u87 Z1236 87) 88),(R Z4996 u27 27),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2101,Z5791,Z2101,Z2101⟩,⟨Z2946,(R Z7384 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z489,Z4248,Z489,Z489⟩,⟨(R (R u93 Z1515 93) u94 94),Z5283,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2328 109),(R Z6264 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3208 u94 94)⟩,⟨⟨Z773,Z4556,Z773,Z773⟩,⟨Z1780,(R (R Z5448 u22 22) u27 27),Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z6732 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩⟩,⟨⟨⟨Z176,Z3716,Z176,Z176⟩,⟨(R u88 Z1034 88),(R Z4848 u27 27),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2047,(R Z5670 u27 27),Z2047,Z2047⟩,⟨Z2784,(R Z7157 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u87 Z346 87),Z4012,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1284,Z5034,Z1284,Z1284⟩,⟨(R Z2205 u108 108),Z5972,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u124 Z2988 124),(R Z7487 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4330 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1602 93),(R Z5321 u22 22),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2361 109),Z6296,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3262⟩,⟨⟨(R Z826 u78 78),Z4588,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1856,(R Z5477 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34887 ok34887)
