import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1004399483322499084) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835670185) (lf 8707691961886615994416) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261111943) (lf 3359083) (lf 110512261111943) (lf 110512261111943)) (node (lf 16443187379) (lf 138554572243056) (lf 16443187379) (lf 16443187379)) (node (lf 102762089264516544363790356) (lf 14161477688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796814) (lf 130855843250256) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080563219) (lf 13423370312) (lf 2080563219) (lf 2080563219)) (node (lf 12819259563) (lf 7822347315643144585246) (lf 12819259563) (lf 12819259563)) (node (lf 1007643) (lf 6272631652368769122316) (lf 1007643) (lf 1007643)) (lf 8523817079)) (node (node (lf 10773348921001831055364) (lf 1135014321366990912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777927) (lf 9371954895824997842998) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 765702100633337892) (lf 1876069) (lf 1876069)) (lf 1720444884832141406))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 7315267621) (lf 112162400469046) (lf 7315267621) (lf 7315267621)) (node (lf 131405666967755) (lf 9530138638) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 114361021104176) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 11437512781245968695334) (lf 7822239225953552613400) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 103367511432038938879508502) (lf 129756533604460) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13577312605488510795824)) (node (node (lf 10330428896601853558792) (lf 16107462768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325175) (lf 7822239234749645635624) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 96766418878476) (lf 6241820749) (lf 6241820749)) (lf 66528440393833)) (node (node (lf 819747502366670982) (lf 1080980471888609364) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 9150539929242110165056) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 8707800041680603316260) (lf 15906676933) (lf 15906676933)) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 139650862661696) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 950356289538883622) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 107764488110136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651826838) (lf 9298113859841822457880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 15839518828) (lf 1777753) (lf 1777753)) (lf 1085498367919390896)) (node (node (lf 119309428007049) (lf 1134990677303123992) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624272048) (lf 9298167911833444024360) (lf 106115624272048) (lf 106115624272048)) (node (lf 778271) (lf 134149814779916) (lf 778271) (lf 778271)) (lf 1121530463204868280)) (node (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 9150666034429723279432) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 107763280150566) (lf 16040911047) (lf 16040911047)) (lf 3293455))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 16107700401) (lf 116562057658446) (lf 16107700401) (lf 16107700401)) (node (lf 132506252353741) (lf 950373882396278832) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 1062977062656868412) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039678253408274) (lf 11275624488) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 12416639129) (lf 9297915704756752678942) (lf 12416639129) (lf 12416639129)) (node (lf 16711950553) (lf 6789194527430081380360) (lf 16711950553) (lf 16711950553)) (lf 13724918087124272316500)) (node (node (lf 1302681) (lf 138551552344110) (lf 1302681) (lf 1302681)) (node (lf 125908377247941) (lf 7600923349557583544374) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1071961174449176590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072701)) (node (node (lf 128105521160359) (lf 113260301500446) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939107644646129676) (lf 9372026976508780085344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487591464) (lf 1044928579018129450) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1138821) (lf 1138821)) (node (lf 3288686629) (lf 12885426222) (lf 3288686629) (lf 3288686629)) (node (lf 8707800064226900869260) (lf 122604942229516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 936845484885508144) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 756688309476966532) (lf 3244399) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12416491669) (lf 139654889193596) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406084) (lf 116012436029500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 134155988795496) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 13825064995) (lf 10671562903) (lf 10671562903)) (node (lf 12752142506) (lf 9150539910550412492830) (lf 12752142506) (lf 12752142506)) (node (lf 1810635) (lf 8707601870102859120652) (lf 1810635) (lf 1810635)) (lf 8523800631)) (node (node (lf 1368103) (lf 954873077803057187) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9372080996614564446262) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 93469494558756) (lf 7047258149) (lf 7047258149)) (lf 140204578889919))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 4093943821) (lf 131953610063926) (lf 4093943821) (lf 4093943821)) (node (lf 113813078204559) (lf 14161182740) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 9003074054247129382960) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 9297978751853001097240) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 1062965523690389572) (lf 2023641) (lf 2023641)) (lf 132507192107217)) (node (node (lf 10330573028832560971784) (lf 16643981379) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 9371765736944066543656) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1044912086343712780) (lf 15101305037) (lf 15101305037)) (lf 13872496543863466164280)) (node (node (lf 1035927981061849222) (lf 1144030864524427348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 9372081002112122585152) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 134151425392676) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1006706695) (lf 1006706695)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192781) (lf 1004399485335765034) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 9003074058645175894072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86871016292486) (lf 3441023) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558553) (lf 9298167903037351002136) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 76974940848136) (lf 5973385241) (lf 5973385241)) (lf 16846332147)) (node (node (lf 1220749) (lf 927831144039825438) (lf 1220749) (lf 1220749)) (node (lf 1614019) (lf 1008906378532012078) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 855775198195269646) (lf 1826975) (lf 1826975)) (lf 8389615723)) (node (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 9372081006510169096264) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 8560081977201117233194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293461))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (node (lf 1378131176212152338) (lf 138552290541646) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1080987069898670284) (lf 1062972119417978928) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110621361578709332567834702) (lf 15972810812) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1220755) (lf 548910) (lf 1220755) (lf 1220755)) (node (lf 101717107875993) (lf 8855256897381701435422) (lf 101717107875993) (lf 101717107875993)) (node (lf 16711884953) (lf 8560117987306438590472) (lf 16711884953) (lf 16711884953)) (lf 16712114419)) (node (node (lf 1843353) (lf 1008913531129298998) (lf 1843353) (lf 1843353)) (node (lf 8412634141899923931268) (lf 9371810780636921724982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 93468420816916) (lf 1876163) (lf 1876163)) (lf 14020088513050675216444)) (node (node (lf 128104984289445) (lf 136350046027806) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 9372081028500401651824) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 1062953977073467434) (lf 132506789404841) (lf 132506789404841)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 4093992997) (lf 14227767342) (lf 4093992997) (lf 4093992997)) (node (lf 1695823) (lf 1062965519932293132) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 1098975073886765104) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294652502150) (lf 3457393) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101167016476820) (lf 9297870665461944008728) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002017000365523092) (lf 129757338239036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129856913489)) (node (node (lf 12282159251) (lf 14228414548) (lf 12282159251) (lf 12282159251)) (node (lf 137451705614506) (lf 9150666011339979096094) (lf 137451705614506) (lf 137451705614506)) (node (lf 1728715) (lf 765688906493804556) (lf 1728715) (lf 1728715)) (lf 16712130743)) (node (node (lf 88859811120685952419553314) (lf 1135017070347386952) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 9371846814931498893376) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 96768029491236) (lf 7852564549) (lf 7852564549)) (lf 1148555360443547838))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 109964048269376) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 116009483075620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501035) (lf 936846584397135922) (lf 8389501035) (lf 8389501035))) (node (node (lf 112159649513604) (lf 3539321) (lf 112159649513604) (lf 112159649513604)) (node (lf 101717107859607) (lf 9298023787849274884120) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (lf 132507191877809)) (node (node (lf 101715094462601) (lf 16913031292) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223011896) (lf 7527172394363048755240) (lf 175926223011896) (lf 175926223011896)) (node (lf 16980353237) (lf 12751831052) (lf 16980353237) (lf 16980353237)) (lf 136905775456441)) (node (node (lf 22542605918217) (lf 1117024662070427760) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 8265069196502723313736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 6789194543922755797030) (lf 7047274535) (lf 7047274535)) (lf 3227913))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 139651399532616) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 14161362986) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135039063399416012) (lf 129755123646524) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 927828394254614662) (lf 1335363) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136281) (lf 9298275989428408090648) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 6493992579054663139336) (lf 8120901705) (lf 8120901705)) (lf 68727597867123)) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1144024264971190318) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 93468018163726) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16980599027)) (node (node (lf 57728185999369) (lf 138548666662936) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 9298167931624653324364) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 855781797144182826) (lf 66528037642313) (lf 66528037642313)) (lf 3424537))) (node (node (node (lf 9740061028098481635332) (lf 3260771) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1499315) (lf 136353669906516) (lf 1499315) (lf 1499315)) (node (lf 680003) (lf 14966718512) (lf 680003) (lf 680003)) (node (lf 132507192090831) (lf 16376119412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 12214362166) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 9298023791147809767454) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 114358336749576) (lf 761931) (lf 761931)) (lf 16980582645)) (node (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 9298077847537477845046) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (lf 1139548161054703836)) (node (node (lf 101716705222793) (lf 100066832859176) (lf 101716705222793) (lf 101716705222793)) (node (lf 121510062301381) (lf 1062965519663857672) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 114360618450986) (lf 136905372803301) (lf 136905372803301)) (lf 3260711)))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 7315365931) (lf 16912449582) (lf 7315365931) (lf 7315365931)) (node (lf 100948774286038799349235726) (lf 14966423564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 8560172052492199690288) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 134152767963284) (lf 9150341748868272947224) (lf 134152767963284) (lf 134152767963284)) (node (lf 778263) (lf 1728572) (lf 778263) (lf 778263)) (lf 62129722695729)) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 900812289283047464) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525)) (lf 17114783927)) (node (node (lf 100616656707719) (lf 1117004870861127756) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877828) (lf 9371864829330008408128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 1062939679261163556) (lf 16443580645) (lf 16443580645)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3440973) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 123158187999296) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 1062965521542905892) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501005) (lf 1062950674377441336) (lf 8389501005) (lf 8389501005))) (node (node (lf 25840603750407) (lf 3391869) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 15571083368) (lf 2023623) (lf 2023623)) (lf 132506789224625)) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 8265096200508301541416) (lf 106115691389105) (lf 106115691389105)) (node (lf 2072797) (lf 114358605185036) (lf 2072797) (lf 2072797)) (lf 1121531563521933496)) (node (node (lf 57727649128487) (lf 86871619387416) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 8855446071655795523656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 8560118003799113007142) (lf 16577798375) (lf 16577798375)) (lf 3195149))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333678120) (lf 131955086458956) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132505178595529) (lf 116010288382000) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856929839) (lf 13153894460) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 7822176178857304195102) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 6789149491433807593480) (lf 14564368585) (lf 14564368585)) (lf 68727597867093)) (node (node (lf 1288081172555022350) (lf 105564055535662) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926681115943859833552900) (lf 1135030259721961518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101272273) (lf 7231952417295469838350) (lf 15101272273) (lf 15101272273)) (lf 17114816747)) (node (node (lf 128104447402149) (lf 100066161770526) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 9298276022413756923988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820872) (lf 8707691958588081111082) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440927))) (node (node (node (lf 9740205152083657170950) (lf 3211625) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12282388627) (lf 136354475212896) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 116010825252920) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 129755526299716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1745045) (lf 12885450816) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 9150485867354883948574) (lf 16711622809) (lf 16711622809)) (node (lf 1007699) (lf 6493920523659648335884) (lf 1007699) (lf 1007699)) (lf 16980549845)) (node (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 9298113876334496874550) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 129752305074196) (lf 1990851) (lf 1990851)) (lf 1139548161054703836)) (node (node (lf 8560118009301034123428) (lf 113260972589096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301325) (lf 1004392886252634124) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 129753781469226) (lf 128108474212521) (lf 128108474212521)) (lf 3162419))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 155655) (lf 155655)) (node (lf 3154468875) (lf 138549740404776) (lf 3154468875) (lf 3154468875)) (node (lf 130306960629901) (lf 950357387305697292) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063176) (lf 9002839867066505691184) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 12013838485) (lf 139654083887216) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632852) (lf 14966784056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 134154378182736) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2080563207) (lf 13690830883) (lf 2080563207) (lf 2080563207)) (node (lf 16845889715) (lf 9298086841542593069086) (lf 16845889715) (lf 16845889715)) (node (lf 104576584825608356753915930) (lf 6493992581253686394892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8121147447)) (node (node (lf 11342749829) (lf 1144019869408149568) (lf 11342749829) (lf 11342749829)) (node (lf 8486430125394151096454) (lf 9298239977124063477814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 855777398694952996) (lf 7315726437) (lf 7315726437)) (lf 1720444884832075870))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 4094042125) (lf 113261912113206) (lf 4094042125) (lf 4094042125)) (node (lf 114912858300559) (lf 950356288330924052) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 8707908134668730171440) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968695318) (lf 8264961083723387158552) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777875) (lf 1728702) (lf 1777875) (lf 1777875)) (lf 13577312605488242360368)) (node (node (lf 10330573011789929414664) (lf 16107044931) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 8264961092519480180776) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 101164465455116) (lf 8389369941) (lf 8389369941)) (lf 66528440393785)) (node (node (lf 1035927981128999074) (lf 1117009266760155220) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035269) (lf 9371900858127027437632) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 114360215797796) (lf 15906676901) (lf 15906676901)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3490127) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 112163608428616) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 116009617293350) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 8560226100085774745656) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81605370723245044522893318) (lf 3359103) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9076653868811560468630) (lf 9371900836136794882072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 15973638254) (lf 6510288981) (lf 6510288981)) (lf 1085498367650955440)) (node (node (lf 7969822186296669536392) (lf 1135014318682636312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 9150666016837537234984) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 6789068429939049660430) (lf 1843423) (lf 1843423)) (lf 2056315)) (node (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 9298239987019668127816) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685160) (lf 123159127523406) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353737) (lf 1004417077924724784) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324271) (lf 15570108476) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1243039678052057092) (lf 11274838056) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 900806791724908574) (lf 16711622839) (lf 16711622839)) (node (lf 15101272217) (lf 8560081958509419560968) (lf 15101272217) (lf 15101272217)) (lf 13724936101522781798484)) (node (node (lf 1581215) (lf 900827140072210486) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 7822284278442500816950) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 12751847438) (lf 1892581) (lf 1892581)) (lf 68727329366077)) (node (node (lf 128104447402121) (lf 116558836432926) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 9298276029010826690656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 1062942977796046890) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1335429) (lf 1335429)) (node (lf 4094042155) (lf 13422362670) (lf 4094042155) (lf 4094042155)) (node (lf 8707854109071898132620) (lf 950367282910494732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 1044931877553012784) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443187365) (lf 6198817661073102192664) (lf 16443187365) (lf 16443187365)) (node (lf 8117540287063797563540) (lf 122609505796156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 130857722298476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 13825065027) (lf 10268893319) (lf 10268893319)) (node (lf 16778772658) (lf 8855446048566051340318) (lf 16778772658) (lf 16778772658)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (lf 16712130803)) (node (node (lf 30239724216359) (lf 954873077803057219) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 7822320312737077985344) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 792723698397610020) (lf 7852630117) (lf 7852630117)) (lf 140204578824383))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 7315365925) (lf 136351656640566) (lf 7315365925) (lf 7315365925)) (node (lf 131405532717199) (lf 1004396186398179364) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 129754184122416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1207006482449645572) (lf 3449251) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015777091751) (lf 7527136356769936703512) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 14161576004) (lf 1777815) (lf 1777815)) (lf 132507192107185)) (node (node (lf 10268893333) (lf 16644595832) (lf 10268893333) (lf 10268893333)) (node (lf 35738222010417) (lf 8855301938875533361192) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980386013) (lf 1062926485121630220) (lf 16980386013) (lf 16980386013)) (lf 13872496543863466033208)) (node (node (lf 1384489) (lf 1144030866671910996) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 8855355999663247949896) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 765703200144965670) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 131954818023496) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192777) (lf 122606955495466) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 129754720993336) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113259295359110) (lf 3473791) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023607) (lf 9371954879332323426328) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288969) (lf 6789041405042750504968) (lf 6510288969) (lf 6510288969)) (lf 16443662515)) (node (node (lf 1810581) (lf 954870333990141982) (lf 1810581) (lf 1810581)) (node (lf 1630403) (lf 1080969471201902638) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 6789167509130851991566) (lf 1843297) (lf 1843297)) (lf 8523833459)) (node (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634004080183119200394) (lf 9298113888429124780108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 8707655929791062081578) (lf 1908841) (lf 1908841)) (lf 3326229))) (node (node (node (lf 40133852209159) (lf 3539297) (lf 40133852209159) (lf 40133852209159)) (node (lf 1378164161762451490) (lf 139651802185806) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1080987069898670280) (lf 1071972721602969648) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110621361578709332567834670) (lf 16375513148) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408787) (lf 1597486) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297257) (lf 7822284265248361283614) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150593986187708924056) (lf 101164197019656) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16980549875)) (node (node (lf 1843393) (lf 1135014320695902262) (lf 1843393) (lf 1843393)) (node (lf 8412670170696942895236) (lf 7527172402059630149686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 792714902304587796) (lf 1876131) (lf 1876131)) (lf 14020088513050138345532)) (node (node (lf 101716168319113) (lf 138549069316126) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871749) (lf 9372081032898448162936) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 12752076842) (lf 136904835915977) (lf 136904835915977)) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 2885984269) (lf 15033172014) (lf 2885984269) (lf 2885984269)) (node (lf 61028331806735) (lf 1062972117002059788) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 11811651632) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294652502148) (lf 3482023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134152768077988) (lf 6715371531134182948888) (lf 134152768077988) (lf 134152768077988)) (node (lf 729159) (lf 130856044576828) (lf 729159) (lf 729159)) (lf 62129856913457)) (node (node (lf 10671546503) (lf 14227767363) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 9298239963929923944478) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 8707628891700623392780) (lf 2056403) (lf 2056403)) (lf 17114783987)) (node (node (lf 88859811084653856798556166) (lf 1144024269602144328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 8265060184905422045248) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 101166076067876) (lf 7852564517) (lf 7852564517)) (lf 1148555359906676926))) (node (node (node (lf 10000343173) (lf 3539273) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 112163071557696) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 122606552842276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 11945869362) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 7822320290746845429784) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 1062977070374420584) (lf 1827015) (lf 1827015)) (lf 132507057856721)) (node (node (lf 10268876937) (lf 17046683683) (lf 10268876937) (lf 10268876937)) (node (lf 175926223011888) (lf 9298059825442386935848) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810645) (lf 8707745985290935238668) (lf 1810645) (lf 1810645)) (lf 136905641238713)) (node (node (lf 57727112241189) (lf 1135039060579942512) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 8265096218100487585864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 792724797909237798) (lf 7449927719) (lf 7449927719)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 7583703081) (lf 113263388508236) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 14966669354) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135037413930598604) (lf 1556540) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 9372080980121890029592) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (lf 66528306159701)) (node (node (lf 10551960965571011592206) (lf 878307491728326696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 1008918473160097838) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 6789194530728616263694) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980599019)) (node (node (lf 97318121824421) (lf 139648178307096) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 9150539936938691559502) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 828755793951522858) (lf 66528037642281) (lf 66528037642281)) (lf 3490073))) (node (node (node (lf 9740205143286557491204) (lf 3309923) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282388627) (lf 138552693194836) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 116010422599730) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 8560226106682844512324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 13087719478) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 7822320294045380313118) (lf 16711688377) (lf 16711688377)) (node (lf 1007709) (lf 127552476479496) (lf 1007709) (lf 1007709)) (lf 16712114405)) (node (node (lf 352291) (lf 954868685058244672) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 9371864823832450269238) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 1044916484390223892) (lf 1990891) (lf 1990891)) (lf 139105000128748)) (node (node (lf 128105521225897) (lf 105564391079976) (lf 128105521225897) (lf 128105521225897)) (node (lf 130306155323589) (lf 14161084424) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 8707908131370195288106) (lf 132506789388457) (lf 132506789388457)) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 7315218445) (lf 17046683694) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644900102929465358) (lf 950349690858405902) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 8707746005082144538672) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3195253) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 954846689523777560) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 778300) (lf 974919) (lf 974919)) (lf 62129722499121)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 1008898681950552104) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749)) (lf 16577781943)) (node (node (lf 127005875314855) (lf 1135019269370642508) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 7822347334334842257472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 11006345252) (lf 15638241477) (lf 15638241477)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 131954281152576) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 1062972118612672548) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 12348522552) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 43432789794823) (lf 3416479) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653869361651925158) (lf 9298077831044803428376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 1071986467847127148) (lf 1630359) (lf 1630359)) (lf 1085498367919587536)) (node (node (lf 12416393353) (lf 878288798956634136) (lf 12416393353) (lf 12416393353)) (node (lf 12953575609) (lf 8855392010868080934952) (lf 12953575609) (lf 12953575609)) (node (lf 794719) (lf 127552744914956) (lf 794719) (lf 794719)) (lf 1121531563521802424)) (node (node (lf 31338833174537) (lf 92369177608216) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 9150593976835685220424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 104464745201702) (lf 15638257863) (lf 15638257863)) (lf 3244301))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607913) (lf 136353133035596) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353743) (lf 122607358148656) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897071) (lf 1062963868517138492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46730922074131) (lf 10940039198) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242404392) (lf 8264898036627138740254) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711885013) (lf 8560036922513145774088) (lf 16711885013) (lf 16711885013)) (lf 66528306045013)) (node (node (lf 12819095695) (lf 109955994992675) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 1144037459110920238) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764496) (lf 7674674275065304383502) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 2089211)) (node (node (lf 101716705222823) (lf 105563719991326) (lf 101716705222823) (lf 101716705222823)) (node (lf 100344237589254090412032012) (lf 9372081013107238862932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820840) (lf 101166478721066) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473695))) (node (node (node (lf 9740205152083657170948) (lf 3228009) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16308953267) (lf 138553498501216) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 122608298688568) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 134153572876356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 136902151184553) (lf 9298059819944828796958) (lf 136902151184553) (lf 136902151184553)) (node (lf 679963) (lf 666609714691473420) (lf 679963) (lf 679963)) (lf 16443547861)) (node (node (lf 1400995) (lf 1116998271643877440) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 9371900852629469298742) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 6494001601647080685604) (lf 1990819) (lf 1990819)) (lf 139104597410012)) (node (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323533) (lf 950350790235832332) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 134151828045866) (lf 136905372803273) (lf 136905372803273)) (lf 3195187))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 139649252048936) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132676) (lf 950360685840629772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 101166881374256) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443138213) (lf 138555109113976) (lf 16443138213) (lf 16443138213)) (node (lf 134704738771141) (lf 14966833212) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788341966) (lf 129757942218856) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3691241495) (lf 13690830915) (lf 3691241495) (lf 3691241495)) (node (lf 16845889707) (lf 8265096195010743402526) (lf 16845889707) (lf 16845889707)) (node (lf 1827037) (lf 738667308729532428) (lf 1827037) (lf 1827037)) (lf 8523800691)) (node (node (lf 15369314469) (lf 1144021520621748288) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 7674611236765148987428) (lf 7852597349) (lf 7852597349)) (lf 1720444884563640414))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 7315365937) (lf 116560447045686) (lf 7315365937) (lf 7315365937)) (node (lf 114912858267791) (lf 116008409333780) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 9003056039848619868208) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 93696104703966975552176150) (lf 8855256894083166552088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827033) (lf 1827006) (lf 1827033) (lf 1827033)) (lf 13577312604388730732592)) (node (node (lf 10330573028832560988180) (lf 16107724912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200551833759) (lf 9150404808059149271080) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 882782497342455820) (lf 8389369933) (lf 8389369933)) (lf 66528306077753)) (node (node (lf 1035920284480454790) (lf 1117009268907638868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 9298239982621621616704) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 127554355527716) (lf 16443547845) (lf 16443547845)) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 113263120072776) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1062965521677123622) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 9003056044246666379320) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 8855446045267516456984) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 16376291444) (lf 5973385289) (lf 5973385289)) (lf 1085497268139327664)) (node (node (lf 2080595987) (lf 819744752982736926) (lf 2080595987) (lf 2080595987)) (node (lf 581699) (lf 9298239969427482083368) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 6789149494732342476814) (lf 1827023) (lf 1827023)) (lf 8523849851)) (node (node (lf 31338833158153) (lf 112160387203096) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 9372026963314640552008) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 6789194546121779052586) (lf 16577781927) (lf 16577781927)) (lf 3195157))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685160) (lf 131955220676686) (lf 131954281685160) (lf 131954281685160)) (node (lf 1008921229322191048) (lf 1044951123838697520) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438291503) (lf 1099008059235991612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1243039678253408260) (lf 13087604776) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115288719529) (lf 1116979577059917854) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711885001) (lf 96766150443016) (lf 16711885001) (lf 16711885001)) (lf 13724936103172250566740)) (node (node (lf 1843359) (lf 918841538581725238) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 8855301946572114755638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 107761669537806) (lf 1925349) (lf 1925349)) (lf 14020088513050675347548)) (node (node (lf 101716705222821) (lf 123155906297886) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912724082885) (lf 9372063005305799114848) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 1098971775351881770) (lf 136905372803303) (lf 136905372803303)) (lf 3260709)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 3288686605) (lf 13690830894) (lf 3288686605) (lf 3288686605)) (node (lf 8707854107422429315212) (lf 950373879980359692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 1062946276330930224) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812293645844612) (lf 3342703) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16443187349) (lf 7379409281792660979736) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406036) (lf 127557509644348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 134156257230956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 13826023502) (lf 12282175639) (lf 12282175639)) (node (lf 16778772650) (lf 9150593953745941037086) (lf 16778772650) (lf 16778772650)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (lf 17114800375)) (node (node (lf 56628540203047) (lf 954873085252239432) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 8855337980866691924032) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 8560081973902582349860) (lf 7315693637) (lf 7315693637)) (lf 140204310388927))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 7315169293) (lf 138550679928886) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125297862) (lf 950356289404665892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 3473785) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091735) (lf 7822284261949826400280) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 1062965524495695952) (lf 1728711) (lf 1728711)) (lf 132507192074449)) (node (node (lf 10268893321) (lf 16912769148) (lf 10268893321) (lf 10268893321)) (node (lf 1441187618913452080) (lf 9150449844055423057960) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843421) (lf 1098955282677465100) (lf 1843421) (lf 1843421)) (lf 13872496543862660726840)) (node (node (lf 26940786663461) (lf 1135030264486920288) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 9298077857433082495048) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 855777398829170726) (lf 7449944167) (lf 7449944167)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502292552) (lf 950373881993625642) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1135039063399416036) (lf 130854232637496) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113260302033034) (lf 3506559) (lf 113260302033034) (lf 113260302033034)) (node (lf 31339772715033) (lf 9298239960631389061144) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967257) (lf 81372987424776) (lf 8120967257) (lf 8120967257)) (lf 9224480056519836713138)) (node (node (lf 1810573) (lf 1080971123556745246) (lf 1810573) (lf 1810573)) (node (lf 1663171) (lf 1008916274136809518) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 765690006005432334) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8523833451)) (node (node (lf 57728186064937) (lf 131951596797976) (lf 57728186064937) (lf 57728186064937)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 9002803834970951778346) (lf 66528037642343) (lf 66528037642343)) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3162467) (lf 40133852209157) (lf 40133852209157)) (node (lf 11289920813158002606098) (lf 123159530176596) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080987069898653896) (lf 1098994319367241776) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110620845065368920025317422) (lf 13154893892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253525) (lf 12214255651) (lf 1253525) (lf 1253525)) (node (lf 136901614297241) (lf 8265006123018195828766) (lf 136901614297241) (lf 136901614297241)) (node (lf 778333) (lf 9127297032) (lf 778333) (lf 778333)) (lf 139104933028069)) (node (node (lf 123158188507288) (lf 1144021519950659638) (lf 123158188507288) (lf 123158188507288)) (node (lf 8412670172895966150788) (lf 9150485880549023481910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 8560081965106489327636) (lf 1925351) (lf 1925351)) (lf 14020088509751603462204)) (node (node (lf 128105521160357) (lf 139648580960286) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713566560397) (lf 950356287525617672) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915945) (lf 107763548586026) (lf 136904835915945) (lf 136904835915945)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 7315218469) (lf 16107044910) (lf 7315218469) (lf 7315218469)) (node (lf 43435743043599) (lf 1098994316951322636) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960491) (lf 12752126000) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 134152768077972) (lf 7084306412609045069848) (lf 134152768077972) (lf 134152768077972)) (node (lf 974937) (lf 134154579509308) (lf 974937) (lf 974937)) (lf 62129856716849)) (node (node (lf 12282224791) (lf 14228676692) (lf 12282224791) (lf 12282224791)) (node (lf 173731159212093) (lf 9298275992726942973982) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056395) (lf 93467883945996) (lf 2056395) (lf 2056395)) (lf 16577880247)) (node (node (lf 88859811120682653817520134) (lf 954875284275494988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 104464610983972) (lf 6778560549) (lf 6778560549)) (lf 1148553160883421374))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060971) (lf 113262583201856) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 950373881590972452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 114361155321906) (lf 8389533805) (lf 8389533805))) (node (node (lf 25840603750411) (lf 3219847) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642742935) (lf 8855337958876459368472) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 1099005866588143720) (lf 2023647) (lf 2023647)) (lf 132507057856689)) (node (node (lf 12416393365) (lf 17046986878) (lf 12416393365) (lf 12416393365)) (node (lf 175926222979120) (lf 9150503887250951602216) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353229) (lf 107761535320076) (lf 16980353229) (lf 16980353229)) (lf 136904835801273)) (node (node (lf 31339370061863) (lf 1135043458626453624) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 9150539933640156676168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 8560081975002093977638) (lf 6912794663) (lf 6912794663)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 7583834161) (lf 116561923440716) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595533) (lf 950357389721616432) (lf 132505178595533) (lf 132505178595533)) (node (lf 1135039063399366860) (lf 1044942872669356092) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3422724115) (lf 10939990040) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 6715371534432717832222) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901657) (lf 90169080578056) (lf 8120901657) (lf 8120901657)) (lf 68727329415253)) (node (node (lf 1288081172555055126) (lf 900812289282998307) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 97926681079912863791333380) (lf 1080987063388209198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 792711603769704462) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2072827)) (node (node (lf 101716168335525) (lf 92369580261406) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 9150593983432754987092) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 855785095679115306) (lf 62129453998121) (lf 62129453998121)) (lf 3522841))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466515) (lf 139652204838996) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 1062965522482430002) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 8707800059272789360708) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220741) (lf 12885426211) (lf 1220741) (lf 1220741)) (node (lf 12416524441) (lf 8265042151815214858270) (lf 12416524441) (lf 12416524441)) (node (lf 761883) (lf 129751499767816) (lf 761883) (lf 761883)) (lf 16712114389)) (node (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 8265096208204882935862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 1062930883168141332) (lf 1925315) (lf 1925315)) (lf 139105000128732)) (node (node (lf 128104984289417) (lf 109962437656616) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724033677) (lf 14966390792) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 127554758180906) (lf 136904835899593) (lf 136904835899593)) (lf 3326247)))) (node (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042149) (lf 105565330604086) (lf 4094042149) (lf 4094042149)) (node (lf 100949364644900102929432590) (lf 950356287928270862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 107763951239216) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3228021) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1134990677302951960) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1826876) (lf 581655) (lf 581655)) (lf 62129454063665)) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 1134999473395974184) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 8707655913298387664908) (lf 6510321741) (lf 6510321741)) (lf 9372063017957968363702)) (node (node (lf 127004935774343) (lf 1144026468625399884) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 9150512907644345892928) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1062953976670814244) (lf 15638241445) (lf 15638241445)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 136352327729216) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 14161313828) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 12752191544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 8265096191712208519192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 1099008065611399276) (lf 2023575) (lf 2023575)) (lf 1085498367919587504)) (node (node (lf 14563877001) (lf 1008913529116033048) (lf 14563877001) (lf 14563877001)) (node (lf 12953575601) (lf 9371900844932887904296) (lf 12953575601) (lf 12953575601)) (node (lf 778319) (lf 9003074034455920082956) (lf 778319) (lf 778319)) (lf 9187586568371679461560)) (node (node (lf 57728185999399) (lf 10200924184) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1071947978161750054) (lf 15638257831) (lf 15638257831)) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 12886352040) (lf 138552156323916) (lf 12886352040) (lf 12886352040)) (node (lf 123709085556937) (lf 122608298623024) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 1098992666072973372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074117) (lf 10603749406) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526455) (lf 8855193846986918133790) (lf 12953526455) (lf 12953526455)) (node (lf 14564368537) (lf 855777396815904776) (lf 14564368537) (lf 14564368537)) (lf 68727329300565)) (node (node (lf 105014031999119) (lf 112163272884270) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 8560117990604973473806) (lf 843877) (lf 843877)) (lf 2056435)) (node (node (lf 97318121824393) (lf 109961766567966) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827885064449117683724) (lf 9150666047623862812768) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 104465013637162) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490079))) (node (node (node (lf 92919001325703) (lf 3309929) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416606373) (lf 139653010145376) (lf 12416606373) (lf 12416606373)) (node (lf 64327135043605) (lf 950367285863284792) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 127557308317776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 13423108168) (lf 2080579607) (lf 2080579607)) (node (lf 136901614182553) (lf 9371846796239801221150) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007691) (lf 8707529812508821061644) (lf 1007691) (lf 1007691)) (lf 9298276040563618513108)) (node (node (lf 1466531) (lf 1116999922857476160) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 8855446061760190873654) (lf 15503843527) (lf 15503843527)) (node (lf 1597603) (lf 8560036937906308562980) (lf 1597603) (lf 1597603)) (lf 2089087)) (node (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629957) (lf 1004396184787566604) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803241) (lf 828759092486406192) (lf 136905372803241) (lf 136905372803241)) (lf 3227955))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 128654337392778) (lf 12214255662) (lf 128654337392778) (lf 128654337392778)) (node (lf 8117504253868195217548) (lf 116007872462860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 882802288551755824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443138197) (lf 139654620758136) (lf 16443138197) (lf 16443138197)) (node (lf 134704470204565) (lf 116011630624828) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144045712696983758) (lf 130857453863016) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893331) (lf 13691805772) (lf 10268893331) (lf 10268893331)) (node (lf 16845791403) (lf 8855392005370522796062) (lf 16845791403) (lf 16845791403)) (node (lf 1810643) (lf 7674584201973245181964) (lf 1810643) (lf 1810643)) (lf 8523800679)) (node (node (lf 1026913085091496068) (lf 918844280247222307) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 9298276005921082507318) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 8707628904894762926116) (lf 7047258181) (lf 7047258181)) (lf 14093884496544902529118))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 7315267597) (lf 123157516910646) (lf 7315267597) (lf 7315267597)) (node (lf 131405666967695) (lf 1062965520469164052) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 127555160834096) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 11437512781245968597014) (lf 9150404799263056248856) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1777863) (lf 950373883738456132) (lf 1777863) (lf 1777863)) (lf 132507192107241)) (node (node (lf 10330573028832560988168) (lf 16644333688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1144019871287656606) (lf 9297978760649094119464) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305045) (lf 936825693676208140) (lf 15101305045) (lf 15101305045)) (lf 13872496543863466164312)) (node (node (lf 8486322021408760414342) (lf 1135023667417153620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 9372026958916594040896) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 129753378816036) (lf 16443547813) (lf 16443547813)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 116561655005256) (lf 3288719401) (lf 3288719401)) (node (lf 62127843418185) (lf 1098994318696153126) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 127555697705016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558569) (lf 9150593950447406153752) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 16376389748) (lf 8120901717) (lf 8120901717)) (lf 7852679219)) (node (node (lf 2080595979) (lf 878301993499017246) (lf 2080595979) (lf 2080595979)) (node (lf 614467) (lf 9372080988917983051816) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 747675607495917582) (lf 2089183) (lf 2089183)) (lf 8389615731)) (node (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 9372062992111659581512) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 792726996932493354) (lf 15503777959) (lf 15503777959)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 136353267253326) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118984) (lf 1062965522348212272) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826438094895) (lf 15838576700) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268876947) (lf 376867) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 7379517371482252951582) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564270233) (lf 7231952413996934955016) (lf 14564270233) (lf 14564270233)) (lf 139104933028083)) (node (node (lf 1581209) (lf 954870335600754742) (lf 1581209) (lf 1581209)) (node (lf 7822338331541218279556) (lf 9298023804341949300790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 855777397621211156) (lf 1990885) (lf 1990885)) (lf 14020088513050675347516)) (node (node (lf 97318121808009) (lf 131951999451166) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 9372081019704308629600) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 11408998442) (lf 132506789404873) (lf 132506789404873)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 7315267627) (lf 13825065006) (lf 7315267627) (lf 7315267627)) (node (lf 8707854109071898083468) (lf 1044951121422778380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 1071953475719888944) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443023509) (lf 8855148807692109463576) (lf 16443023509) (lf 16443023509)) (node (lf 9002984002601856041108) (lf 129756532932668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946225) (lf 134156391448686) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 14227767331) (lf 10671546515) (lf 10671546515)) (node (lf 16778674346) (lf 9298167906335885885470) (lf 16778674346) (lf 16778674346)) (node (lf 2056415) (lf 6494019602851450667020) (lf 2056415) (lf 2056415)) (lf 16712130791)) (node (node (lf 88858040197222780681601030) (lf 1117002671837872200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 9298059838636526469184) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 1148555360443678942))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 7315365901) (lf 139650191573046) (lf 7315365901) (lf 7315365901)) (node (lf 8191291231262545068174) (lf 1004399484933111844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 134152230699056) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758472325) (lf 3506553) (lf 13758472325) (lf 13758472325)) (node (lf 135802505339063) (lf 9150449835259330035736) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023635) (lf 1071972723750453328) (lf 2023635) (lf 2023635)) (lf 132507192074417)) (node (node (lf 12416393367) (lf 16912449603) (lf 12416393367) (lf 12416393367)) (node (lf 1441187618913452080) (lf 9298023796645367906344) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14832804045) (lf 9395732492) (lf 14832804045) (lf 14832804045)) (lf 13872496542763149099064)) (node (node (lf 31338833174565) (lf 1144037463741677664) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 7822347338732888768584) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 93469628776486) (lf 7047274567) (lf 7047274567)) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 138551887888456) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220488) (lf 1004417077522071594) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080994218402152652) (lf 134152767569976) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113260302033030) (lf 3539327) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524279136297) (lf 9372026936926361485336) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 6125057697579801018376) (lf 6510288921) (lf 6510288921)) (lf 2007157)) (node (node (lf 14765162636) (lf 1134996726899245086) (lf 14765162636) (lf 14765162636)) (node (lf 1613893) (lf 1117002666804314158) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 855777397218557966) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114833147)) (node (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 8855446073854818779212) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 96768432144426) (lf 66528037642341) (lf 66528037642341)) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 1378164161560985618) (lf 131955623329876) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 696403) (lf 14161412144) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 15839248492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295441557) (lf 12215148598) (lf 14295441557) (lf 14295441557)) (node (lf 12953526441) (lf 9150449838557864919070) (lf 12953526441) (lf 12953526441)) (node (lf 761939) (lf 107761266884616) (lf 761939) (lf 761939)) (lf 139104933028053)) (node (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9298059833138968330294) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 8707655917696434176020) (lf 1990887) (lf 1990887)) (lf 139105067245805)) (node (node (lf 128104447385737) (lf 11274666024) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 116007604027400) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 8707800044979138199594) (lf 128108608430249) (lf 128108608430249)) (lf 3227943)))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 4093992973) (lf 16643981358) (lf 4093992973) (lf 4093992973)) (node (lf 100949364644900102929465414) (lf 14161117196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133265261412394) (lf 7674728336952530599984) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 134152365310100) (lf 8264898033328603856920) (lf 134152365310100) (lf 134152365310100)) (node (lf 729111) (lf 679996) (lf 729111) (lf 729111)) (lf 62129722695761)) (node (node (lf 12282159239) (lf 15033172003) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 9372062969021915398174) (lf 12953575607) (lf 12953575607)) (node (lf 1126021967398977738) (lf 792710504258076684) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 17114783975)) (node (node (lf 88859811120685952352403462) (lf 1080976073842098252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9298077853035035983936) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 936838887815741476) (lf 15906709733) (lf 15906709733)) (lf 9408965512754617893054))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 116561118134336) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1004417077119418404) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 129754318340146) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789794827) (lf 3375485) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505322663) (lf 9298059816646293913624) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 15570985064) (lf 1826967) (lf 1826967)) (lf 132507057660081)) (node (node (lf 14563877013) (lf 17046683715) (lf 14563877013) (lf 14563877013)) (node (lf 1441187618913452080) (lf 9298086847040151207976) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810637) (lf 8707800028486463782924) (lf 1810637) (lf 1810637)) (lf 1121531563521933528)) (node (node (lf 26940786663433) (lf 1144052856904466556) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 9371900862525073948744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 8707655927592038826022) (lf 16040927463) (lf 16040927463)) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 123158993305676) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 950360688256548912) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 1062957271447273532) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 10201096216) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524816023577) (lf 7379454321087469649950) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272277) (lf 6494001586253917896712) (lf 15101272277) (lf 15101272277)) (lf 68727597867109)) (node (node (lf 1288081172555055118) (lf 1135014319756378152) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 97926681115941660810297348) (lf 1117015860944044078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 8781442890692871716878) (lf 15101305041) (lf 15101305041)) (lf 17114816755)) (node (node (lf 92919941079177) (lf 10603577374) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 9372026969911710318676) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 8560118005998136262698) (lf 66527500509225) (lf 66527500509225)) (lf 3359007))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1990835) (lf 131956428636256) (lf 1990835) (lf 1990835)) (node (lf 1990867) (lf 14161428530) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 114362363281476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 12886237248) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 8855337962174994251806) (lf 16711622825) (lf 16711622825)) (node (lf 680011) (lf 134149546344456) (lf 680011) (lf 680011)) (lf 16980549861)) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 9150539923744552026166) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 9932603412) (lf 1925283) (lf 1925283)) (lf 139105000063196)) (node (node (lf 128105521160329) (lf 112161460944936) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960662733) (lf 950337596096102412) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899561) (lf 9003074050948594499626) (lf 136904835899561) (lf 136904835899561)) (lf 3178801)))) (node (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 3288637453) (lf 109963377180726) (lf 3288637453) (lf 3288637453)) (node (lf 100949364644899552838074382) (lf 1062965520066510862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 8707800048277673082928) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 11437233557518980268054) (lf 7379517368183718068248) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 974871) (lf 116012436930640) (lf 974871) (lf 974871)) (lf 13577312605488510992464)) (node (node (lf 31337759285257) (lf 16107044899) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 7084369471799921393704) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 9002803818478277361676) (lf 8389402717) (lf 8389402717)) (lf 2039929)) (node (node (lf 127005875298439) (lf 1008922877850550356) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 8855392024062220468288) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 107763145932836) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 138551351017536) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 14966620196) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 7674728341350577111096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448981879698046982) (lf 3506557) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076626847213796245654) (lf 9150539907251877609496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 15839420524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8892402629997261095088)) (node (node (lf 14564139161) (lf 1134990677302861848) (lf 14564139161) (lf 14564139161)) (node (lf 12953526449) (lf 9150593959243499175976) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 129751768203276) (lf 1040479) (lf 1040479)) (lf 1121531562716496056)) (node (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 9371954905720602493000) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 11140562982) (lf 16577847527) (lf 16577847527)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 16107577512) (lf 139651667968076) (lf 16107577512) (lf 16107577512)) (node (lf 132505178579145) (lf 950367285326413872) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 13959299132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1243006692703223812) (lf 13087522846) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639145) (lf 9150341752166807830558) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 93467615510536) (lf 15101272265) (lf 15101272265)) (lf 13724936103172250681444)) (node (node (lf 999903581552427150) (lf 138549404860462) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 9529950222) (lf 942183) (lf 942183)) (lf 2056427)) (node (node (lf 128104984289447) (lf 112160789856286) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947084) (lf 9298240000213807661152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 936842186350624810) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522847))) (node (node (node (lf 110511187370119) (lf 3342697) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416606357) (lf 136355548954736) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632900) (lf 1062965522885083192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 129756331606096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3691192343) (lf 13422362691) (lf 3691192343) (lf 3691192343)) (node (lf 9150449853405433495704) (lf 9150503881753393463326) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 614427) (lf 81373255860236) (lf 614427) (lf 614427)) (lf 2023543)) (node (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 9150593966940080570422) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 6494019616045590200356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 14093884496544902529118)) (node (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793800333) (lf 950356287794053132) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 8560118009296671146032) (lf 132506789159081) (lf 132506789159081)) (lf 3277107))))))
set_option maxRecDepth 524288 in
private def p32275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206e40e881a9fc7232c420c89310813f863a787909fbf1be429887749f7315047dc4fdd8f023dd42a84fdb89a23f662e8872c9f0b14fc7c2454d8996112c2a64fd788ee145a7eac5bd0c0d3f4e748801c9f9317947e487510ee93f4607a81869f9f1c4439d4fcd8e8a3db27e5c52908c2156a7e4c5f10afe18f43a987709f731d147dc8e949f8f14c42464f939022206446288690fae219c7c981549f033e047b547df903a1f7a7e2c2a3100f22ac4034fc390c63f0645587d09f7f18cc7464fbd8e1e1c2c2bf4fbb8a5a3e8a7dccea31ed93ede29c8fb09e7b3cf40aa4fb5917622e43b54fb38a563ec63aa87749f5f204440c88c510d21f5c433815509ea15427b3cf671ed93ce679c88c2913b228c44e4fad8cee10b27c0c85f118a03f47c04f839f061f5a7d5c4270d013ea63ac87570afd3dee23b87570d991f763ee8f7b06653e9e2a3875b06461e5a7d2c4730a5e12327d1c473091912261ad84889f43165c3264f9f88e612227cec86910cd3e6e077848c9d4f0b8c39d40939d4e0492048c091000e024a7ccc52b0ee93e5e16483309e9317c47a44f9585920cd2781c5b70b2e3c0a7c9c4970aa13e4637486f30afd3e2612783348ddb1c342a386e70dda1d3c7c44f8f84e20c227c6c5390eed3e2e138830a9f131e3c7c3c66f0ce615fa7c2c65f0f053d4e29f8f529f07231442f4f818fae05527a9c55110be23143eb88c31ea53d8e29f8f628f9f132423787ce9e57053c79582909eff3a5c1988f7d90ce3dee43488189ef313942fd873e9eab3d544264f778e8a3a5c7b68f7590be3dce46288c29ee314d432387769edf1c4408a827105c60af27b6c53f0e121e027b5c4cf0aa13da63c08f679186231440883309ecb15047b1c51f1e6a3d5c45c8495117621842a84f618e123d5a7afc37707713d7645d88b8905b213445d882c909f22ac4274f5b88de130c2418f599d7e3a5a7abc53f0e8a3cd43c088b91eab22ec46347cf8906049442688bb0f9d3d4e0aa849f0f013d463ad870d1e9f151c18d87909e9b16dc3c74f4b8ed2154475ecebd11713d2638685470bca15fc3ac866f0f1d3d1e1908f4584e20af27a1c6e70dda15fa7a0c8690fb93cfe4338869115d3cf61988f3b8fae3ce646288109e6f043438c82bc9e6b1d143b44f3389b214cc2454f318a5e0d6c2454f2f85ae13540934f2d813e19523f5c0750fd622cc3d64f2b8076061a2e2c5c70b8a12fa794c6250cfd3c9e3ad87190f211d060bc85c70e813c9645787d390d21f4a791c5970c093c862cb864e9e3f139425f4f1d8c363c3278dc4bd02853c6635a85970b7a077c3024f178b7a077c43a4adf894e12a456f4f1589ca180439e4f138146081a788c5390ee9209e42e88269e1f1fbc3f04f0d87de100c28b4f0b86f20ee2784c3ed0a2d0ce619c82629e0f0dec00e4f05868611f41ab4f038d4e181a3a0c063034d1ce639c84a90e8121ee451887a9e03186432647b9916a1ee277fc8c511491e663cc800484d705c414e826a8f371e6c0024efd8b4619320aec15d0191226e31385168583226c45a887884b30b0412c4efb9dd6194a1b6c34908020db277cc3430b2211f41ac47f987fa0fac28b47d591661fe23d5c1270f561f5277bc59d0d893bd628a840a91431b8c07187a311411dce3b9850b0ef53bce1a4836c9de3018c25f4eef8b6e181a44fc8251116227a43ac05d03491fbe45987ea8f3b1e743f747a78ac21e9c43a4eed8c963bae30d87f78c3a145a160c7eb11661fda0cfc57f003a067c2bf801d0e36045c160440f83a605dc77581870ac615942074eeb800e00240d2856d040d1ffe30f820684d30354134479f8f3e1ffa774c349008616a41b44ee78692010c2d4836a8f930ca412e47a38f461f223fdc7ed116a1fea207c1a5001e081a204c40f0a121022772c3c508153b8e26c8ee18a66123276fc7bb1047228c4114edd82ee010c2d481868cab189410346518ca2159432a4edb82e6013c11e81929db323143eb40cf89421f644558856819b033400780ce9daf3b6476b84470872299276cced7149610f45224a9385aa0b2c16b8a929dab3b547444e4d9d0e1c947264ed794a629642208a42968b012c2d8819296772d145a186d916753b56746868b1d1d3b4e05385169da31b2c2cc86fc9d9f129425180a50a2d3b36380872d1d970cd4669c8a91156205256fc5430ab21e3c28a842c8c1b183456b8af90ba62bda456c8ad1063224c418460d8c1a2b7c2e88adc8c1b17542eb8b108c1718342b1860a835b06e40d68cd29d93150c22983c1085d3ad62a28eb49d8f18943404ec58c4e081a761c6210cf9188e18783bb8ebe1d742bf43b58776129c1da46218c46188428b4ec189ce050a75fc8610bc722ec42645e18bc615742f04ebd9176218275dc17702f207ea421c547097e1e2428b47a98f52210a24cc49f09321e0275cc54506ee0f04228842e9d6f150c22b8eb586ee10ca759c3770a86115c2174eb18eb61e4a757c54308ba14a42ad4ead8eaa1de2755c3c108091a1666b8ce1037a338a341c6850ada1a0a754c54109aa03f416b8159024e3a9e3eb88c50f993a963c08ea38fba21a44664ea1840e189c31485169d3f16b430a866c9d3b1904324857e9d371354168872a9d330bd40a14e978a76130c28d85509d2b04140aa4e93899e1532748c0a10a2d) (ReplayFast.packedGroup 6 0x1cb283cc67720ef1d3c3c74faf877e105a7d6c38d0e593e4e13882b89ed701041b44f5b8cbe1e12405c79910150f9e1f385169e7b1d147c24ea18b360d925a2c18503063bca462cee9053122ee01080db00ea1e6c3d748b586ee0ec2459c2cd20ed22ae0198037091522a608b88a380b212fa449c5270ab52236088801c91170b3479e48878a7a41e2441c4e91ed5220629d8fae90ff14ec7c9487382f63a82438c51b1eb521a622c8fac835b06dc0d6426982ea09a23c3c1bf1689055e2a08156831f05c40c745558a761552136c17504d909be0ba826e832705c40c9419782e2065a0c8c17103210d561a1835486af0d0c1ab435986860d6220cc53d0831120e237848288ff11bc23f45538a76154a3c0c53f0f01054e2a0815282b315040ac47838a7e1e0a20fc53f0f0d107629e841e883714f420e44178a7a105a0c0c53d083505be0b781808f4b21a43d247b191461ec2415c8b510551e6e45a879a904322d441047c5916a1f123f1c8b50fc521be45a88829077224c41d44a191561282436c8ab1151140e45d8502906f22ec41b4617918a185a407c80f11192176407887e9093203c4244829901e20a2423c85d108d1f0642e87c08f6721743d947c791161f1a42cc8b310b11e66459879890b722cc44347bf91661efa30bc8810c2d1586438856090b321b42b0485790e61582415c86f0ac1140e42d85028943215c25047a590b212821bac82b06e900163d28004a10316c40cac1710329153629d854c82ab15040aa507f899e153e29d854e8913136429784888f0b14fc3c24e9b8e063a6a7a6c5471e99410e27490429e6711cc7994ef9805a3be2789c17b1e2521d60bc88749e5b05ec7964ec78b863b1a762c17b1d893ac62a38eb086cb0d241b2436b86920daa366c4770d99035e23c80d6830f05dc0c341a782f2069a0d4c1790351156e2a1855a834b05e40d241a382f2068a0d0c179034112462398490891711cc245448f88e6123a1e5c34d07950d9e1a4836686d30d241b4442f8a8a10ba1c1c34b0705081e0bd820688631514218442d8a8a10b2219c545086510d62a284348f2f151c3cb478f8a8e1e3a3c9c5470f251e462a387908f2b151c3ca5013863e404a7bdc7131ef53c5e0bc8f169d5f137c757507d806e022283dc4e50bf61cf20afc54902bd3f2629c86f11f921ce2246c4db0a6611cc07c848ca0f3054c27f8418891b1bd4246507781fe3a4e267853b024e3f0c7495075899e41d474b47718ea21dc41b450758f5621aa839c4e520e317ec39b506f8a721bc481187750ef61d42836c031011141ae07f82a69e9b1c5c7a650698dd63e1a800c53308e603e480050678c7a3faa3bdc6430dee1dea832c6cf0e79418e0339061869e0eca82fc3a1097d417623e8c6c907b21a441e485390a622fa7e5c5431f9540ee2ce86069ed71c3417c88678e761cfc3748f488fa314ec7b5886710c621a445588af0fa2135416c806f0bae40ea2a8c53b0aa1416e16787030e5541663b183e0a0af14a42298404a0ab150407e8154a0a7112c35150519e720cd277fc0d91f4520fe77f883ea09f204419947518ea61d442bf482f915620ba090cfc3024141362698126a09714ac40e503ba076049a824c72d114a230e462853f11861e023fec8a30ff9411e79f872ca08b0b1439d4ea78e221bc47534f539ea6125c24a8ea4a0871c44176873ea0830b3c81fc7030e5940f622f86ba9f3713747cd448188de12027fec5411ff940ee24f872ca0730b5419a4fc789b63f1a81bc2c704ae0cd281ac1770525406e386873a9fa30a4c7e882948faf1c0416a854101fa135480d87d68f43001442e87a091730c8445c4f818a823e027cdc6f91f3519560bd8654a06703f40924f278a8e3c9a66ac1d119a93a562a08e949f5b0ddc7d6485390d2214a818c8c5107d40be3aa86f10ee91ffe29f8701205d04a60bd87fe824304a424b8120a05f197c35187851ee6223a816cff3102140ae09290299f8220527e3c4731f8d122623984889e6311cc798489191262242813c4ab097a1cea812c5350ee3191c3b850238e1e179439b48b984e222e2810c5470e1a1e4280fc24d06693f1e3778fc6900b2014462901d90220cd27cdc4730a623e6a342cdb503a21a1280dc8c5102222943e683350e5a073c093501988b23ad279ec0ff054a06fc0934f378a823cf245cc2e11e6d0aee15d88b8a02f3d744094ea58a7e3a92803c4d5200d40567fb872a9ed314fc7b450138a9204540af42bd897612e415e50118782145a807c29905520a5a806c3bd0a2d402e3aa8f8aa01302bc0a74fe588e614cc7f24fdd8a76147c3a28fdc8faf1f5c46181550a021e02795cf2b052a169c148477f8a461dfa803c1251e4a1caa15dc8bb114d0ae615c84bd05751dfe3a2870108de131c36c877e9d4b3a940aa4fe18a8e3f82802c50b0615400e23786d90905400637c848c9fff0f042364f2786423c9a7fec1551e760cd27fdc42701993fe679c8332909b09c417082948eff120c4268853117621a445388c7117e1c9c3bf868b0ec93fde2f188a69e9714ec266851f1e953b8e2398ee29feb11bc1a8847e9fe723144024ff1914e1caa7f7cf7311493fb61b88855918a21542504feb8e261c5c2bf4fe99efa0cd2770c4731dc13f9e2808f6c9fcb03bc26e848c903b150c23184df0ab5)) (q (ReplayFast.packedGroup 6 0x19c1d95015a02a11fa918c5730c9d47668ec8152812704140498e94a45f1c0c8fc522d8c721daa915c7030e022e22912d225245a48ac6e382291a1d48b6104821f043a3442915c2110426345a912d2251b16340c10b8d7ea44b489468082231b0148a61048221043a378a913c211042a3832912c20d041634128f3d1e702492af62668abca44703f40499054a44313cc2a8521f9eea153a55ec4c709aa2af290ec5210905486e2dd85b9097d2f5628d8482957f2afc2678bd4a43320dc1ef5217842208746e752158c8e02c28f6d1ed0a9d484e3808703145d484607f8124a41f33043b18cc6a41b0d44240485390a63cd2905c7010e062dea904c72b240f3cfc2a74b818e021c0c5c051238db2448a902c4d510da3f04396849f0249480e1858ec5061148060048206a3ff1d543bb8129061d47f604f9192a3f713d42798ea4a3f3131c36c852322453f163848fc5119147de1bb8459077147d68c585509e670d7c07b8f32a39b47341d851f38dee1dca8f8c6471d5547be18b8271200947b6461885ea3d70efc05e9108a3d314d43238404a3cf3f044318e96a3cb1b6439551e38cbe46bc82a4fcf8012022a173c2e71f9d47867ae8768800b20a400251df814600728eec859103d476e30f8efca3b3441c20d51d7813e081a8ead0f110bd474e22a8430a3a3015c8365069a0d21e3a8e7d0671f0e1e3a8e6c0371de5472e8c785390e9e1ddc2cf854706363ac41868fe10c3205ec2578feb23930d3428b51c7852a4716148875d2387169c37e42e585ca470612d8340a37f3e7474b51bda11a46ee79f8e96a3730d3c20351b78de61ce28dac51b0a9d46ce33b842ca3633e0c74b51af9d461e128d6c539205d46ae2fb8738a3531b6479251a78b6e3ea28d2cfa90f1d468e28b830d234318a40538206a33f12ac25483171e89467636c9180a3373b6474a51999012201c7a0919791923f9a8cac7010e55464e2b282068bf317bc2fc857ea3230c5c805518f8e9e3c428c6c2810615462e79f8e9aa313103c184518790ae209c1aa51858eb60c2a8c1c537015a053a8c0c7450e021d94393868b083d45fe16c85d30e5d45f6054814ea2f7180439f51798a6e145a8bbc8631f82217c7f980ff024a049c06c8067052a07f41338189054945d61e185371e3b101c78e8404a2e720a43f451718bfa1ce28b7c67b0cf215fa8b6c5a106d145a63c7865722d2106a8b5c383097d20f641e88cca2d321143ef8156a2cf1e944575165820a3f3438484a11191458e2d28364a2c322bc8afcf9d0aa14576436872aa2b7447c0a7515981b2050a8abc43709720ee28aac3770859454e27e83dea2a321b44179088a22b18cc88a83d8a26b01f40859134a29f19dc3c750678c86419a8a6c03d06cd452e057801c9f5f0dc47d7514989d217f417e873ea28f146c261844506a22252859d0b3090545161b585a10815450e02e81a8a283175c8204eab88aa3aaa89fc74f227b1c343c7513b84f61b3289cc4a70976050a89bc5f70afd44d627482fd028544ce2d48ef29dcb14e4323845f015a3b92768c2911da20a62898c84110c944be24e8418a25b10ec7d7512b8cba106c0c0849d09fe054a894c37708d1449e7b990310e8a197420f849b0835431e8638ec0a24b18643275123a02a120a890c6cf0905447e01e8368a23b214c3b2511b813a02c288cc45921b1445e1ef911589fa1d92863c4e5097612f41db90c70e79444e28a840ca2071d54881511180a6022a887c323221b1d6c3c8510b919203fc25050af8eb642ba884c78f0cae05640c0910790821f6a882c7510a2d440e3bb87750a2e167c30e864ea2030fec05850ff89b203e479850fd89721cfa87dc6471ee21dec28a840b080a00f41b550f9a0623dcc20b90f789fa107a87ac5010f0143ce74880b0a1e33b647b98fe79fce3a52877c4d72001224e26b8892a1db0f1c338842ca1d709c4809830b06121d7c78950e98e8a439e380841ea1cb3db47f78e9aa1c700cc04550e18eb6145a2b7c56f0df920b6416847e8223044413950d3815a434a86fc0a30ca93c968688f251d354186264846f01fa15043818e9b114a229c42a85e306de418423f50c3a1863db286ec0310162003c04550db8e021e0277fc6cf1dfd10ae310842b079540fe168903ea1b30ddc21750d789b2400286ac351216d431e36790c6a1a70f1420350d181fe0b4409350cf8e023f72866c3710831432e2ed882b10f141968328764a193167c32650c7869e11fa862c3c30a2d223608b888ca1872334860cf4102b142fe270855aa17b00f477985a10b4a1de285dced910be154285cc7450ec942de28d86d91d2e42d675f847ea167178c4308550a16320ec42850af8f1e108428b48958902178c430854e8f531ea444a50ad81f21bf2087c10f003942ae38090a98e8a1e02853c4cf0aa942962e5873c84e709cc06b50a38b4a0da27fbcff708fd42861e0842ca13f198420d4ff189921b6429184830f9e178c24f8ff0a13b1c0c264846f0db2148c74d88a5114e21542f1838908fd426e1df8418a133146c36c90978a9e3afc24148c5918a124284ac74f0f25424e3d08856a1230e3442a5089a1121c9a841c86d2106421c1a786cf0921423e3cc87c2a11b1b6474d508b9e7e1552844c49b0731421e2e8872ea10b1d541855083905e21b42e883990936) (ReplayFast.packedGroup 6 0xc9c1864b2f8a0a2cbc95f818302ee4cac04f8c83003a15d41034c838a8612dc2a484a502da304e03e8142965f0a0c597850f061d2cbe25a850f05060a3c3668505030a05dc2a3854906160524609861f025200642bf92dd03360c9a282d27f165e0a2428281870aca081c04f92be8a0b141459782890076053a597c7c9190a2cbc9388186965f143c28285a30b4e16743ba920f19062cba93fd271030e168c9915271807600fc95f51fd98e2314c1058c9c9e57313c1088c8a994b15142a1927e990b32149648ca492bf257c4b0857e990b329419e8301190a4b74986825c990b0cf4180840f262a4b8c1484c13983232741178cc097f332146048bf90456304a62ed0ad05251f2699e91fd0652151c2a487c918ba49c463d8f2aa4e34b1c93885750a1e4b9499fc207061d4b968fe87c918ba0ca42a3854918f54b1e8fe87c918ba4b94194809f258d49c699e91fd06524b8c9959270a67b143c99dc17d02f60c3a99cc09f02514cde366857e8f9347f419492e525c6129425b85430a9205b40a187c903ce0a44138817d2656143c2a38327061a027c103857524e11e1e0b887869143035401086c711414cae25b827501ad47f68fe82f5265547f63e491fca66b30fc660822b19394cce02b8088a3fb47f499753318ada081a98ac50f0a8e152498a830aa3fb4b94287803b04fa061c8fe830ea65f31c461f821d19394cb619a8f390f094cae19485430a9205b2994c881066947fe04f91fea64f0c040a48296a64b08246195271a5ca0ca42a184b70a921294971816d028600c49384c919922316c1108c329e5714149718f2aa6473274629821919814c862d38186a63f00ec93e531d8aca061a98dc2f502d94c662ce93178076061a98ac2ab064d4c4e2de81a2a61f4c3c6008c09043a2fe2987d30f185e088c6195311801e081a987c21f0452316a986c54905be151c193530b8b7a0aac0d15309a5c6050a983cc19187e08a464e4c83990631c2981c59d03de4bde01a818683c7078c97b4c85a60608b41148c9098f709c41934c5d98ba31ec1958c84a5cb0ca497253058ada193a981cc33045e30ea980c1f50d72099297fc6b504c94bf61df8745252d320e64181cd19714bee2de81a6a5f314947ab52f78b7a015c0d352f58b86068a979c4131d3d4bc62878f8aa5df16f496d52ed80ae0692975c0570341483e9078c9ca5d3012403a52e78a0a129414182851f453c3e78792caa5cb14140a792e38a861524076816ca5c3132c84752df8506053a96ec50f096a151c25b854906160afc19352db834a004c2bf52d980964b1296bc1dd00ae4b562e181a4a5a7012c0ca52d182920a42967c693259b16b42ee52cb809e090c96252c9867a4b1e2a38549257a0c9a962c5b303254b0e144814ea58303b40a152bf8a0a053a95ec50f257946d626191b4a57b09c41874f839f06056295dc85d0fe94ae62e18874854313a439f429f8542127c14f52b78526121c1484edf80520d5476f80aaa56b018c02e842ea567187c7894fab8c32170c3548faaa5630e9477452af80ea4ab641487b4a557199c3c152a986e210fc20c52a58cc2110c0c04bbda54a2f44224844717794a9e30c864aa54b11242258bac8a63136c29886ef1f3d4a8e33a837d08594a8629783c108aa19141b08404a20b14d4882529f874e166c01b836aa53b165c2cf8736a537132c21f854ea533132c2aa50f989960dc421f86670aaa43e442f52978886197494a841f092a126c2a79131082d4a5646588cd10823e7420b84930a9d4a4e265844b23d94a4668b8d8b045a38322fbc5f70e7909ae363826aa51f00dc2cd83a706d14a3630f928b8b46193a944c0ef0915335e448886499a314c429a8ef2999f16842d28772838733440e181b9039e333a668ccd1039206cc66b52879e5a35ee94392891c2533466bd8cd0a51336441148d20a50f4a1c6cd821f1a5d4a1e10e82231a15023e29a86490eed00ce019808ea4ef49dc6c48d150452379a93bd277042e08446855277a4ee366a939d28724e6344410a8d04a4e7086c93952879a5636641098de2a50b4a1410b82291b0d4a1668982111a114a0e3538f229f1b1d3c7c65281830a1bdc149527f87f611a293ec5a3030d425e2619096a4f7096c1778340a08f0b3c823527988a6156a93bcd2f24eb084c6f35273845a3602903d2070e5949c603e801c9af706fc6bd5047899a174c8238550a287170c8a1526f899a1542936c18124d713c42a752698f261e5438b8fa8a4cf14742a752658a3a11242a744f789ee1282931c0c7018a0072930c6c5084e1af292fc03f0086122a92ec5710aea1a0292dc0bd02b147ee0828703099a47ec847d1d50aa1422e010905502b213ec0a38145009212840718345211d3bfe4368fc11dfd3f66266844b21163f6292cc17102ea0a9292bc8910d41495628f854ea4a713540924eff89aa3bfc74d525189fa105a77fceff024920f61df865d07be20f420f4f3189b23cc2927c4d90771493601c803d0915492e7f58794a49302740655247899e15427a7c75b1e9d491628a8404a48712ac25d83b6a36346c474a51bba3763a6a920c7091fb942ce28d90b2a47f1c24151523d8e560aec3b6523b8bba01d491cc7b310f9044e1df8180821f044c0875237898e13445595235a2ce1cb27f6c53d1fd9405636c9014a467))) (q (q (ReplayFast.packedGroup 6 0x37ce9db8df30a6611cc9dc93a3137d4ee6517831b0eb62fa4758865506194e6e2228a1e9be74edc9cd4dd99bb237ca9dbc3cd27654ed621d8a60a7670b7418b93b184e240141848291029e4eb604f803b01614eae72f8df1043239fa85cc6d90c7242e29cdd39b0dfe3d3c909539ba73628928e7c539231e1d3c3bd86eb239e1dda593d1cb23822c9a9cdd3ab0a3a13342a8885f1ee64eb44ec89bf273628ba9d7c2851c654eb68e58a2ca7571474266855110c21b647ae851d0c7227644df8c910ec94ea618d83408a07140c0b18a3aa2530edc89483b48a07140c51d53a78c721d929cec51d088a4e72547d0d706da0ed2281c167151d0f3e7ae85e30a4a131c36c847f079e140a85ac44506a242d42a74a8f93ce2a3c53b53a5886210d41bb846c9da73dcc8554be98a8e1d6c769830c97af18e43b34a8f97d22a3c26685250aa2217c4308f730bc6462406c80f920063c9c8558bd6918b23147d1518985ba0c5c13883410572462414843cf879e1d925f4ca8f0a4a13342a888631f82217c76c8541139a28a448f80fd170746f4868870305a2422c8194acd85a240ca462c4d911892a3e5478b131706059c5664b8397be2b3c42f8ff31ee64e945c18bdf1e4e4e845f453a581fa1c0c16891fb17d247fe18d8be1a30a099c1514b0b9dd21242547c167151d2ba60bb8290954b11145254a8f954a2c2c28e8a8f09aa1544431886d17c246445744be19d362df63678fb6954b46445be91cb15492df68c891cb16fa2b145f04b7d8eaa03f426a85390e024e8c5be82d123320a8c049826701b20c3c8ff814ea7471c04567885f1ee64e6a9d0c70127354e7e26a81270e5a019c2e581fca73b0e541f14ff79d3614841a88ff6a73732443c04acf8a3a491a562ca8323f628a2552cac5159e47ec5525399a0663f0c92353978a02055a9b8c24f14312b4e9b88ad28f5302f43d453958db244729c9c77927234a3414947a98cc24e3c3d486a0a65b093c380865f26594e3e3308112a02f405c199538d800e00240644f5f89be115c7af502da05a0a8a9c4ced91ee64e229c5cf370a023da2049c0ff024a024c3e685011ee63db28a9c4f322a5230e38083351ffa204428088c2a4330cd47fe881309ea13fc90c5389a1b6140482a53879db23dcc0ab850121b54d3629684d726994e1626a82d70e593b3612a8ecc85770aec3b253838bd217cc7d453819b1e489c6e54b698e061c045b44dd99bb21c946fb537f869611d425f4b45968a07fa4a8c4c712a14df6791859726094dee94484dd21464dca68fc27526f533e668f847d19f14dee08380d6a6f3042c0324e0782fa05e415f4d6b9c0e384423e8d6a9c9f11f47354d719c9e35c423e8e40a6ef0dec032482d80a600c4046472f889210f4531450388de14842814561905a0e6203dc79f0ac101e603c800100f51ca639484950e5d4dd632e87851fc6044a88ec521098e17441a889519fee1cba4a3c4c7223925164a289470039253e4a7895100394dce0778ee09eaf1c047ab53719e4e2aa29b7c52506a240529b6c6cf26d314b49b4536b8a5a1b3c36c8a7526d3135c07c8fa2a6cf148490652db82f24b6a977c17925dd411e38190469e4b135479250d5899643528bfc4d522fd430e08290c2a10f132c84353658c3e193a9b1c7091eb5425e28d9096a44f08249134abf957a2afa85bc4c3216d40fe26a903ea1a313548684375868a0dd29a5c5472695121e2d28486a3a307748e852838b6e4a0a93cc52924f148de26a9236a33f0b748cf50d38a6e434a80dc4e120354d8618f900a90d3151c434535f8a7e1dfa44ac4c30a362252907c4d7241d4d7629590bea6b71d547ef4f7b84ee3dea928c65d24a21e0a9acc7451ea54d5e2a6844b10ca224435252a784e2061495353558e2e1c4c7d48f870f254d4e21f8371082d10ae28b80a508553d1e38c8f468d970a6414886cb0df94d462a487550a6a145a9a7c3490a664d3607c848aa69711d41a584e90e1a12fa9a4c6f10ee54d1e25482bea68b18e431a8996a687231c9a0cf5d0ec94a262999288a0af0d241a69056a67b135c2938f9ea65f0d24944511d8db24472995c5452629363604393249afb19fc21a41c383ce061a0d6c1c31b1a06b46be81c119b54c961a4834b09ce0eda991c49f02a905fe0bf927304564a1298dc7550eed4c5629c834d08ea4c3e3aa8516a3d311541a4834d23d14a2626e9288a61b20ec4324db5869a0d2c8d94d8d8386338c6c681b11b694c260f48fd0a5cb07a498c52e38a66122a96ec4e908ea0d2c388810d097d4b2699c830ea58f1bc427482f920354afe4ce899306a226aa95ec2d724a54a9e15c819b24ff0eec1855271a54e192c30d878ea23b148c88e8482916b116445a520f8a4e122a243c48706d544de3778fb68edb17b489b47678ece13cc3b650998c6a1a827c0c4cd2131324627985011f01320e3ef88cf0f0531a60a48298985f32149974c2b985e31a4625821d185531a61059324985f316c6178211189130ee003800f016130ce6488c33043a08ac6344c33985e089461d436d807a16841b64505990a14149878c3318b630bc108822b18924ce46344c33990a14149878c831866082c1128c2b267230ea641cc850a0a4c3c10e820919224ce46254b2f896e129498445058a861524282931b0a1e151c2a48b2f257a) (ReplayFast.packedGroup 6 0x4e3a13cc16704f14f462e281a69afb15c41a58575069a35f29e7c00701614f360f38e3ca797014c064427982d609e23ffc9d30ffe26f25a2c3a507462d12899c043226507fe1b383651dd200dc2cd81fea78b0d440378ceea463333c1b2518d8a721d5419d918d1f6147062cf9364970318dc352488b9fe60a9a13cc9cb2462470444591cb246214e413c8abd170229f47d893bd8d9e4eee39588a51db23dcc87a9054a767468428b5231a322222a8adc09d0191222e4458a7aa14714cc2488ee31766456a462c53301f2231213cc16b04f139260d081a300c21712722c4d71f76428c9074e039c92380c34c8e4487c7159c918427991164d6c53d419f82fa09e40cf43dd87ba13c41f153439ee6436a94ac5d11cf9222e0b59343252a222a4a3c4c72005222e4a39343111618cc9d98e8d11161a243b083cd0ca14ece0a486330d121d841e6871f164e0a3c7338d3f275308a46d353a38eb60c329a1c0f9128d1f9e41387e702dd222e1948151111545de25584a9057e381c8bb437b86f602041db494782d6251a8ffc0530111433e3a290cea3db15942b986fc9c7b169c98b4947a3da0ca40a8827f0c6647fc4a383cd1c7a4a5474651ed8652054413f863323fe251c3b083cd0e3e2c9c8f6833b1cdd47b638f91ff0ec20f344a38b270652054413f8633276647b294ac6d914d9499e2d2803d1de52c9e59393c6a3ff05ac4a3832902a20f3413f863323fe38f4733833f1c562c2c10e8da6961714cc1458b0aa3ff0ca40a8827f0c66251c1e68e3d231247b672589cb23830b4451351218e321e52867d3432155401e25285169c7b1d843284bb38b3e16842484b278ace15cc325494786520544344888b82d6222a46dc4c709a22eca445c503111609fc4f289b9128e236c5934b7b877e10ec33392950f09236e26687030a3a27ac46d88df0a724eec74d86cf231e1dcc3ba89ed0c861d0c28a875123da10dc21d92a313c12c9e4f5919113b12c861bd83b8928f251c4dc870301b20b448fc8b20928f2c9c3a280d901f2278c7c0894707a242da593c9ed1e4e2762590c0f913c509fe44580d90a062c8413f8b2716f64ef48e589d097cf10ec9334b7b81b22c9c07c93bd27461b644e44b27820a2b3c1688fc324a509fe4e5888b16422c9c082870301b21354168827f01262dea13fc31b230a09fc71e4b7ba00e2f9a593c9cb0e06036416891f901f229b2590c88b0a0647fc59089bf0a06222c8ff8b21164e2d1e8c889d085770aec3954b27964e2cf638084cd1fb92ca604f80b0964f3c9c4e94b21899a147406c8acf10be21844318f730bc63f0481982c505b22c8459e80f927422c9c18d8b8916f644847db4b27964e47045944b3d899a036456788631f8240cc16c82c510c2178c42f8f730a3a0c5c79380f904e24644185874321b609c4184817b168e2f6c4db92a709061b3c1494b21899a036456788631f8240cc16c82c510c2178c28e9003167a03e4590825b27522dec9058fdc967b2b3c43085e3099a147406c900301fa218c7e0812300ce40cc16c82c5062e03e4138830b219e0c5c138830902f60ae479389ab167a4a9c12d819b052607fc2cc83baa3ff47fc7938a26a3ff47fc513919114f547fe44580f901b229f453687450c72251a803cb7d200d222e44589e523fe222c28189cb27964f148e58a7aa78b0b4426a81050e0629f48cc9197054e21b47e093c5207e3a6c09382ef0d9e06fc7db8b40a7974f2c18d91f50cee03345098d63017a298a9e5c2d1020a1c0c1e68a7d1f9a1d1446490e5100e1b3c36c82a304ce0a5c53693c98a662c2e7718b0aa78f167c37e407b85460a9c13785b500f5465e3ec9196a78b0b44381886d100e3a6c15186cf04ce0a529e1cde71b9e08746c453bf86fe10d29dcc74f0eed4ede2998516a3ff222c8ff52598bae14841a88950a3ff4edc5135177833200726f9cddb0432392a580c6391cdd222e6f985031602222c4dc84cd22ee499c22289dca2ef218c4368e9b0d9e40fc2e582d10e0613348bb89dd0bae2752445d1ff1116133428e92590a9e4ee49df53c18a6612428ffc88b23fd496622289c2a3ff4efc7a793a30db212a43678ee11391222e4458acf10c621b474d903f0a3a133484786cf05a2041426688631f82049c381853b1f6e496423786d909420e345e4488b959e218c4368e9b0d9e463c266870305a240fc2e59177020a3f04093885f1fe614ec8ff846f0db2128418d9185071a099c4458b32a3ff49645674b019be6140c8ff8b01137147d618d8eb0960303fc16884cd0a3a47d49dd903f1d36172c3678ee313d614e43b9862d029e02a41b6855110c2218c41b8fc121a2494c03383b5086e11641f183df08fa0efc58053bb8a3a45828fac4cd0a3a47d436786d91dc6278a1bac46f243a11fc42a80d506a601442da80df0f8a0dd28ffd1ff27764efe9df86cf1f6e27429dfd3a3277b47ec4e953bba3fe4eec36786d91dc627229ddc4cd0a3a4e8c2a893b990be3dcc7e689d2a747133418d8eb10cee4e8c933843b138d4e8e381886310da1cac82d82c5238226ea8ffc4cd0a3a2b3c847886310da3a6c367885f1fe6496436c82d10e063edc8ff8a88a2ef096c8bb51ff820a47fa92cc4cd05a2218c7e0903321a21c0c082885f1fe6496476c853b211545de17791769be737cc1e693b313b1)) (q (ReplayFast.packedGroup 6 0x4e545084bd785ae03f4296824f066a20544368fc1257a03640a780a917ae28b452785d1207d2f5e1278ffd09ea18cc9a092190db2111c5234ba788c602dc07e8541174e3c9c1e6940909aa28445058a19140e42748d44ba785ae03f45d393d915012e9e29693f5174e056476c881110792e9e05e93d914d122ee26b8fba909f325463682251979118e05b8463109e22ec5d388bb0eaa03f42968bd70d9e1de47838a2f2426286c16b80fd02a24f5419392bd061a036499c814e9e0f0b5c5f98a1b029e093c06c833520524af25ebc8bb17ae286a6cfc4df06ee115c1d94bd785ae03f4127833510222054818886d1f824e3c3948f2f280a29aa5d3c463109e412c541484f88c6213c05b4b9f86963c1a4a8cf5d0ecd213e16b80fd0a5a213c38088c327f221149c486cf114a1f3441a93851e5e4af42e5806701b23d7c0a78ee3015225425b2c27124192cae4fd86d914052546189822514e629a4290847d077e0f82427ca8905ae03f49ec446388c602dc42788bb96fa4fe2427c3cd28120b5c45d884f14a229d4517835127fa3edc9188e411cb20a2c10e8d9e909f1d540a88327281a0c342568511109d22ee3aa815104e2503418784ad0a22286c427c2d701fa14b441e8811102a3b647e08159257a02cc05e80d9029e3cb421a8a6a907b092419a4463816e118c41e483fa7c2465a41ec0fd09aa15041e69409107a48ac5449389114a1f349c28f2f14e628b4527846f232e0e34250483d879a502416b84d5107a4fe453a8a5124264dba231c0b701fa09c423186cf107a2a243eb93890f9a4af406c920d140520f61e694090db24dac48793d288c703f49fc8a89079a502416b852d0a4a29d452883510f9e254406c85d7029e28148a682df1c81044e1898bd6816f14b442784df016e20740898fb70ab61b3c21b8457147603f4a008a09146a3a6c41f938e8227044c42780b70a5a207426f80fd0a823c9c2318a3a8eff20dc7ae911688c7135451f8a1d146e149438182d10db22cac8314113a1de213c05b852d103a0f340898a3b26d2503c3678a3f143a1494319919a822714b43ad854308e6145c26f871906424fc43cb8be9061a18941e540b7909e135423180b7058a0b64168811314821dfc3aa87010d1214b41e689f3143a2d94138886d25020c3c50493930cbe1b3c3c287271196172c42091cd271e28d23bfc4df0a5a150451b855b086e115c2908701147e1dfc51a86330e8a03648be883c82274eec42740b788c6213c88e8a410e020e1407e84d50a8223e447a8a3708de2d944368fc1280e12843968125024e28d41b985d3117610f405b811296cb23247ad8a08965710dc51b9123147d118e42784d50a5a0f3423182c505b20b449dd90690eaa412c5d38b9f16ca09c418793892726212c367921d01b22cac0a75069a77628dc5208a3f0db241a29ddd0d726d21b3c5208a3f20d314948344463909e4474231904b1475483616f829488c7137c51b8521148248342318a3aa41b1c0407e854120c6459e36c8a3ea0c711bc26a90630e560dbc8b3511da6d21b3c26a93bb14812ea69c48ba8909f213c793940f27d60f34a04911d1461448e29086330db2448c39582bb01b2229c0a788370152454a88eca37223a1b3c7db920ca7d7213c793940327d6503e1688a1ca7d70f34a04884f1e4e28dc51884d5143a1c0c9b78a3ea77b18b41ee477f94821dfc51f520da72a28fa5f9c75504e24b22427c3cd281213540a893bd109e2fcc06c8a37241a2e447db86cf2712212c90e520d8a421354906884b271229025f9c7550a5a053c5f9811f185250325f9c3cd0eaa43745f9940c96572cac5b290b984e20a4418781831651213e51883cd281228dc5208a3f06a2148426a86d908fe213c45e90b8a77b0f34a0484d5281e28dc9f58b910e024ef47db53eb8a420d445be84d508fe178c45393eb0e55503e1e69409147e28dc51884d527d64dbaa04c0f928115036296854328174ecc63d50b1a1620f82a04c52d029e391626b924d1c892116380938a82271974089884510821f7c46590e782a6140487351cd88ae0ddc26f91cd1ebd418e26a872b114e22bc2f187d308fe418c093540789aa21b47e0872d024e50162e580671ebd50063a78a1d146a1c641df9400a8071d3c47b88fb0ef628eaa00d109017a28229ffc7b90f5d4ff616b80fd27f94dc69b88a80a7fb1c0c9fdd3e1102a0cd29a0c24f066a3ff4409850126814fe616b84d527771c049dd53f78c6e0f7a75bc0b30cae3ada9fac67708b62b7c2ad51158db23fd241cc839117a44529f9c7190f1d4fc629693ef88ae156a9f6c5ff0d7d4fae3808a40a7d308246cd53e78e060b2c39553e185ae21b47e08807207e3a6c95e8f2f05460a9c36380d527c14f9613c93e382a205b25aac25504922d523bdc5390eee419c3bd53e184de1fec3c353df81f24f5a9eec50b029d4f6e12883368d970a642cf86caa7b31494189863906623cdc7dac8130a023ed2834c639219d31ee1878c7b06191dee3a785390ef641a4788519b8e06135474d82bb114a14048cd53d78df63b829eac7cd1f823b647f9881502b20a9c11b8334a72f1e843f948b18e0222944588ed91ee6206c3c290db066a08ec9cb53d385ae03f426a85410e021d143c093891192233445287cd1e821cac79781250db2422a9c7c43d017a) (ReplayFast.packedGroup 6 0x433a8d4c523128d466e1ad9288a2bb12b428b511789a217441b8846f24690d861b0933c90131c0c08282a310123e747a09116a24713d474a511da7ce22944578ed91f3a445e74a911589ea1542867c51f0aa142e628f909b899a4822844c81510da1ca2834c9c30882271a7d6c0d920653ade3a28f689ce710ec84d4e438cee0dd221ec24f1421020e21e81690105385e1a884c70a4211fa445cfbb0a2d2136367883981da2132418c10511850dd638c83210f2909e629984dd01de4dec45588b0810710f413c80830a8e28e448c891d10620dd43a7888b14da131c70b8a2705961dec53b883913fa095c2e98ecb208120e607682cb0e0629b42638539123a246404382f51d8212c4083810b18fa3a4400e803b0532095441c437584f228e453d888b14da131c36c837513fa0b5470b8a270e06041482d88a51fe60a9c0c58a129c2f10f445c808286eb29ec4458a6d0db2131c2378525087a20c4273838504f228e408d8541079a021c70b8a270e060b2c082872b202a2294453834f1fe621542f182a705460dbc1d983b70bfe11a420883749c2f03b448b488b887a20c40418547079a11cc29980ef1e661d6c879814e9063247448c82791472020c21e83cd0e3e292444585390e9e20c44fe82d50bae3e6c536835124b21b3c3bd877914ee11b430584471ce6339e2d0836498fb14e40a748318106222c3a78a49123a246413c8a39087a0f347cd8a6d06a220c451382cb05ea1dec53b846d0ba2111c7218ea11c7d20c617480ed1426292453683510a421d3c48e891914720f343bd8a7708da1744223824f10621b3c14c8ee904c2385a418c4d11061222e53d8a4909a209e451c808318fa29b4793888b144d31f675b843c91630434174814286e73cb418640bb8e0648f2041c43d01760dcc0768f9b010622c416582d5144e245c4fe48b194da131c53e870111622df65be872a810702ec1b9843d1f3629b40768a7d0a720f3452483510eaa053c8a68083058a0b2c16a8a27217227f2041c0ed0a72053c68f87551f3629b4263846f0e021f24458872d0bae27f417a8ce718fa020c8794ce78e0224742a082f518fa339c7489069144e04148cb84a110da3eb2834c2f5021a09c40a18291007645da458c8b114253d5e380938b0662125c8ae8814922f043404382e91d811e6612889fc879f18b41ef40bb81763d5c53d8a7d14da29dc29286d90c66433a1b9c279147102ee21e811b0a8241a47ab8a4909ce29ec48b891b14fa29b429287010e8a42ac26386d9118e232446588cd219e178c1e7886d10823d0423f8483028a051c393834f005a0f4406f85cb0f8622d43cc8a6302060dcc05d88869eaf09e421e8a3909ba4dcc3678a7b14fa14941898f56a0d310f41c28eb714f613442928a7d2156231c2f1911514d93fde292831324593ade1e6883b8a661374077937b249a053a41cc6cf20511ffe37b86eb0afd1ea6367862d1d59118e22d8892887b09e49f28839016e14b423187ff138e20ec3a78eb7139a10f43bb89bd0c5a1ea275bc74f11b223543bd483b816e1ffc4e3883913a61c0441d89c32096273421e937517af02f44de48518f3a1eea41dc9c7087213441df852d21de272429083510eaa3edc367847f0eee2144316883b07b11ea612787a88fff20e41e6906917ae20e405b9069139a1d5429683cd13a61c0484489c9098e1ffc4e18eb7114a3fdc16282cb05aa26fc4dd827125020c3c8e693930b961b3c3934ff786ee115c26f89c9098e1cac39686cf0b963fdc7564eb78e023dcc9c38eb70f091ffe2e88447137a093c3ff5089a1de20e2834c8390a5a05449fa845b0ab6128c3aa940c88c709e423193e4907302dc41c89d0a0c7137c9f7483188fe21442f18831114e4222830c5d30e5140a6765872a9f771d6c5f4830d1ebf18a41e54ba78776145a41cc8390a4a118c05b852d1f76272426386d92052271c7af89cd0c6610f486789d31e4e2e9c4df50299072137c9f84ff7a39a16841d84fbb9072118c05b936d1ebe27343198fbb13a6149479389bf059604149a089bc9f7714949b690ce9ebf14b440e4ba78e060b2c891488b8e060b2c9b74839816e2e9c44592370a4a27244e183510db21744223915110712e9e5d380b713993c1e1a7934c974f149405b8ba7111648dc4e489c3138e0d4436c83bf087211fc428883b0c720f625d3c525016e14b49fa888b246e27244e989c306a21b648558f5508fd222e1e6940888c702dc4e042bb80ce367a05bc52d079a118c5d3881d17ae118c5d380b711163c9c78382d701fa13545038a190e064f8429286330fb2055428082bb0d9e1b649b48a109e0f0b5c07e852d049e3ff419a84f509fe20444098815206220dc4368fc1271e3cbc95e806701b2053c0548f070c6629a45168703280d3c1e1f083df069e10dc6cf83b51446172c81f488b8a5a207426f82d701fa135454085251e4e28a43818a1527aa3cbc95e8067111629bc80a847d20c23a6c22b88a514ca3b6492d488b8e060b5c07e852d26d23bfc36787d9102a3a6c0ac8335114a08dc4454ba7974e118c1e68f070d122f5a783cba708c63edc367875b2676150c98a8f2709aa0f34a04877b14de292c7fb8a2897af3edc3ad852d0eee167c2a1864f22061864257878e974f118c05b8ba71e4e0f34a0482d717ae28641e694091416)))) (q (q (q (ReplayFast.packedGroup 6 0x218c436880d282a03e47988e350d3e4006367849108020fd444e4e358896287c8fd8a50913b397c3b18e7e901b1334867886310da21847ae885f1ee6147c40691811d3628ba406c6d9062b28948fd8a74809b2f2c0d68329009a03e479886e3062a112c527431581f23cc42668555062a218c436869f9d361a7a371c7550df2400425294288d3f484c50f85d10e4d0c5607c8537282a11ec3678fa50922129420083f52852397c73f83150b16203444e86e30d8e38d418393aa809b2f2c07e81ad009a112c221869f0d9e43fc8fd8a25143e288c74b941d1d72217c32b80b31db23dcc87350ff94ea46ec517469f8a962f347db936a809b2f2c0d6804d099a1554431886d1d36217c7b993a1145d01365e581ad0d9e13342aa88651122218c7e0885f0a6e0f3407e854b0a82484c5e691fb26d62894756918d08de013434f885501b2195c32e836f18fa288c71fc3fb07de10b25e6cfb715112f2e0d68167099a1c7c18b919123de09c48cf82dd06160c2415c82bd23120d043a185150eba103c06c814901f20a4c36786fd0b3e16942cc840d1796147c867885f10c2218c7b985e31eba21b48018765230218cc5e64bcb81fa152c5e588631f82048c03383b7177a425c539472393a647ec4df43898a6e03640a491b90901013636d846f01fa13342a090330246225416c8723004a21541c4804d164f4abc1aa469f8a6e18b434f87252066036423e814f07f60db471f43878a3e13342379003216e215401685870b5e0e1c2ee835511a7208443c45cd8786081a0d6c75b0636151c0b384cd229e147c867885f10c2218c76c8f5d164e273479389bf0b9a271431981ad0eca173e2808e94835b059c4e686cf0db206b44e445cd8e061334867886310da423439385d10b9a173c4e188d321fe2722469c3cd11a6235c26690cf10c23d742f1851f200642dc0168355104e18d43b287490e8e215a846c6cf0db250a44e44b27a29e059c194854b02a23c9c846942702ce453c793908d099a433c431886d10c23d742f1851f063646143ad830d23960ca42a5924d1d3645fc51089f10c661dfc3b380a9164e4ea62999414964f1c7c512900301b250141428b27275150161778299251a3a32926d14f1e4e423426690cf10c6217c7f9831b230a099c3ad86cf0db250140d6c53302ce133438f88c501f20b1419f82ef16164934771879325ea024430581ad13e9423626690cf10c621b43ad8547284228a48468e9b14de1b3ca145421899a433c2a3875b06364614133942b10c23d7428f8c91284150ae26690cf10be3fcc36786d9280a50a629b8473282a03e47848490a80b03f4512870305a20a8a8a7c31b230a099c8e5816713a22a0407e8f27145a1c0c168914f14ba50a4a02514f82ce2744168870301fa13348a7942990be3fcc151514f9d2e15549fe8a73086e110c5278a690782453aa13c27f14b1509676c942381fa0562a10c6350ec904460748110a83f1b64393541d878211448aa541b878219ec7eb526b8fb63b64420885f24d61062a0cc54525463f5aa03c5150816117c28a9407029d4a869508ba686bb11541e092a30a8a0ddc8768fd70c8a0d747554fd78afe0eec7eb541789ea153a8a7c53706b63cc40a484069b6b46cc25c8db5229d49b63ed8ed91082217c9364db588aa145433b843123664a8c4348db50f2a017c19e80c90d821b0c00b8645270618228d9c3c108aa46caa0ac0f9029d411e12286c49da31be407c90a30ee52f2e2aa844915762f2c28d9246975b4c647684b33975a2ccc5e18b6f0a3a411a9abc5d126ad3f4e258810b1fa5504e1be84be96f714745bd46658cca424a820c5d3208150463a78f70a6ab4d543c8540f8b423bca281c5031729503636793e695470b2c16b8aa2a80f1034243c041090d50165678082a803095419953fd889615529f8c53527e14dce4529373115d458640787f4a0a71744829512d86e24a6442f90312259457e8af8818a0931c04824872d09e64582824c70120914fc63238eaca7df3a743bc53438642402a68fc8a509e64d0a073c0e71a3d4f9626693e4a7d704140ac53e5902220649b9cf731f3a4dca9ecc1b725b14f562e982570d4540960be817b06113b1e3a79024915b0e644568fda86231c64190879505863b1c188439b86e210e41cd53d38f1e3dec7c34f9f8b42167c7cf53bb81663b229ccc5a10c994e5626a82d10e0648d29c9c56d0c9946a6464886d0e4d1dfe28f84cd02a209fc31984490a9e1dfc4304f55a1563d548d453858aee193284fc371213d4dee28f9398a3cb131c8f2536f89a24dba8a0c4d122814dd65398a4f06a229729b9d22121b54dae53d91fb14592c761248251163945168a28406a683092450c4ffd820a3ff244cc85911314c7601d809f263a081a92fc6e3058217723fdc4cd219e21ac40d886310da217c7f98ed90e060b2c0828809223a3a54153872d066a05643688145009e16c40dc82370f4709bc3fd819281c309a406a88010f46038406f802d216d496638193e0a49b112c841523d81b248124a8c95110c148b6128825513fd487604189c491570b7c7a3435f9d220f2a02ec05d019101161af88ab249a497c02247dd8fba055290cd3f50cee116c284850b085a12e43c74faf88723eba906c9bd049e273288ac4cd0e0203f49c48c9110be44547525209899a) (ReplayFast.packedGroup 6 0x3ab2609c10b0eaa13342e88fd90e4e0b143678ead0532192478681870946304a4a9c0ed0a6e053c05780ad01ce1334431886d208221847ae885f1ac61c0c08285411b6a28c451b846f10aa0dbc51f851b09ce133436c90b70c6a1c9c1a787650b960edc3a1807f010e4cec4a9801c9b6b218c43684cd0ba21c9c8b38a369ac703b48fd84cd1f363cc46b190cf27fa2e3a6b1cfe50d9e03b479887030a6e218c43687270ba22e440a7875b0a8e0c725ebc04d0a964f8a450ce9711412f3607e92bc979706b45544bbd8a3e433c5c4cebd0ed51d2e0a8854b009a05b413f874a970b1f1c4124b678a3611fa58ec3c122ba10d2562c2611c5d25464a885168e9703b429b814f0e96287451482550eaa14143bb87e58eaa254478647cb82a21df43bb8f0d064e328a3a5c74b0d9e3f943f28a2c8e9703b429b814f143a1d2c28284cd0f961d6c18e8ac5198a145c1e083e91d0628a42218a22958b287438f91ed219228a45168aa1862618d4733495184c231ba3e5cb89170a433c189863512a11d2e26687011fba28b213fc537099a09fc3238aa10e9644743678eac8e9705442a5804d02da09fc29b86470eaa1de436794111f3628bc08d84cd0e0223c44768a250a363a5c438885f10c2218c76c8f730bc621b486d878508fe1c9c280874b0e9a16b4016858702aa1e9c08087cb01bd2a86550827f009a47eca088a409543013450e43878ff6133486788610bc6147c0a7941501b2251c550427f82a2152c026816d04fe1c0c51683870f921334867885f1db21c0c24f80ed0a6e053c5628a2506261b647a5850102a90e1e3818a1c84ff09fc0a8854b009a05b407684cd070e28b408282cb223a202444083350d9e099c14a82f516390e1e0268a3e863b14dc2398f09251109fe26690cf10c621b40a8854b009a05b4076827f0a6e053c28283870ff62b1418e872b0fcb1b64512431d8ff61334867886310da21842f1851f079a0b5418e8101144a400c85b86d916ce0384016872707d2037c2c387c70fca05bc1898f4b0e86145c6398c95050a30c25bcc0871d812d9e16a84cd219e218c43688610bc6147c80190b70db20384016872701be161c3e587c710521f941aa816f071e0c4c7188d97050a397218ec2d50d120f342a08a25099a433c431886d10c2178c42f86d906392b1629b847325123f941f686cf0a2e1d0c1898f4a870f01340a8854b02da1a241e68541143a04148fd8ac5146e03b42828537029e11cc94483ed0a2e1d6c520427f809a152c0a8811b02d906b626681ad0f9a3f0476c88630aa23a5c27a8e9516f106b607e92bd20660b445b3404d8a9605441948167009a1a2413f8387138a013446281ac975b2f5c4e341ad82ce06b41c38701099a3f744e84387809a152c0b3832902a21a2413f81ad23f62eb41c3919114410e1e2a5832902a21a2413f8bbd01fa1c042a08a5d070e295418b82dd01f24ec25ded1fb14412eb602688c5035a2eb438084cd0a963f749b54bad835a1c042668fdd1759203618b8271233e0c249a7817b10192eb6026892d12622eb4406c31705ba03e44068b32975b24c4496804d062e133453982dd1d2e20344318a0316663f0416c8fac970702cc3bfc3c123a50e1e26690cf10c621b443085e310be1b64393872b05b20e1a0d6c1670efe274c0d6877f0a96059c1948151009a1a2413f9411138906b63bf854b02ce0ca40a8804d0d1209fc4e2877f02ce06b44e94b7388e615141e0845525464a82562c4cd219e218c43688610bc6217c36c8ac4968f15148084b3384e214dc0a78291052a02bc99041ad82ce01340a8871f1b6a06b2562d05b063b0e1c39341ad8a8e13344e890cf10c621b40d689bf0eb60c6c846905b24f626ea0d6c9c702a20c744de80cd03592a6e6f98e3a920715141e0845525463aac322863f1fad1f46138830902f60c2c40680191d891dfe3bf854b02ce0ca40a8804d0d1209fc52f87d1118b1d547b847d18efe133454490cf10c63f0442f8ed9126603f42a087d1145e484c46247d18efe133454490cf009a152c0b3832902a21a2413f8a5f10c63f0428f8537127224d407e871f05ba0c5c138919f057a203450282d90fa24dec0938a5101b2019c22f8f31029e2eb41dc480d84e20ae41858537254e066c14982910776167c0a494068eff472c18d804d0a96059c19481510d1209fc79380fd099a1c7c2a0877f219e217c4318ed91f82203451089031705231616891bd21a2422c9bd480d8a8e14dc3ad8f4f061a12bc9d9477f82a229746da8151019a286453481ad817a358a026c167009a273402681ad158a01340d684cd0efe433c42f8f7327422a0a3bfc04d23222a02391cf0d0ef11a7e26685d127fa112c431923d210501360d68167099a013434f851f219e217c4308f730bc61c8c8c480d901f2400c54d8f3d15851a7e0b381ad009a2d1c3914315805a20841aa404d835a059c19484cd0a962f2c02683150a3e433c42f886110c63dcc7ae886d101a14cca0a80f901521a7c8c08e9b0efe2dca34fc54b0d9e428c771846d1c6a227218acbcb035a152c18a869f0df24dac544469f862a03e4299804d17961c7c2a588c521463b8c1778ead08da2ef4305929516650c565e581ad0d3e0c5487f469f8d9e2f2c0d68bcd062b0c5474b885f1ee64e82026cbcb035a133429b804d219e)) (q (ReplayFast.packedGroup 6 0x2ccc267851f1d2e217c4308f730bc64aac1c4845514cd0b9616e871105ce0b9439f86f325dd19960a8854b02da14dc07084ef05e61234332885f1d2e29cc28189c88ccb054476c8f73115224fc1e084550f521d2c33288ef1fce24d249fca6914d6288c7bb8a6091533dcc76c88a9020a3f9c92d8a1a915328b45178a070e8a4aaa3fdc35d16e62ed23d4c75f0ce2139a3a5c01300320d2c064842e8ccb4a8ca0c8f910be21ce2277c9cf150a2a1c2778a2a8a07133c86744ef8a3e133c84744e78a8a0f0422a915d2141040e043810287bf13349b943db81b231f21c3c0a9277909e607a814e835b094419a410185ea2de2070c1ad009a02d4282853901c213343aa931526763b445eb80ed18fa02a485e82791e4e1dec1c3851d0aa2217c4358865071640c440d88910202139c5148449140e093c9c78f4b144627c41bb8087076e172c5c04101899a14742a88861106e152c2368a250202287a13cc0ed18fa1d540a882790a723b443aa80ed18fa42f405484cd070e14742a8885f10c20e2c7b9883707b60f7c3bb862d145e28a486d844922a50f7e266851d0aa221ac40d83df13e2094481c43df85ea021c2ff810287b7133428e855110c220dc9cd8a25143e0d4485a87a907b90e1e1c58a208203147408043538d9e1dd20d6c04d016a03845eb81ad0a961d54282931526761dec28188b901da31f405484cd14661474224855110be218476c8837143a18dc1ef84ff1d2906b605a8bd701da31f43aa80e1009a05440d6827984e20b8463d93ad052106b605a8bd701da31f47cd80e70eaa4cec0268505262a14e407084cd02a22da45af8b911d2e218443185e310da31ec1939339013e0c2c3bc82810d9e499c70b872716ba172c08180850e95040e273924302850406222835107b6329c80640b5809a038413c8387035a036426680ed01f20e2c5e58f27171e2f6c28d885f10c2218c76c8f730bc63f045ea8481179a16443698343127e2aec56983530e024e1c3c290db0a021d340aa810302022a7405a8664835b13345cb885f01b203b407c8ab1035a3c9c5d4438784f2052c0a484ef01b2133486788631f822f3442f8f732156147c43085e3200603b407c83871e4e2b0a277c51f099a09e406c90cf10c2178c801804d09de03b407c8aac89df133406c90cf10c63f04026811b159a147c26680d910c2178c80180f909de2d8a3e4c75b0a8e0c349d98f2d095e1e5213cc0e1009a152c0a8816d11521f2450c84cd14ba14742a8886b10363d2c50188610bc60e2c5168917149e09e4539884d1c2d1f2645484cd219e1fec42f8f7321561f245d14f4b85aa407a3e4c4cd219e21ac40d87c89747281c7938a1a915328fc2668b9710be21845d18f5d1db23c9c50e8a331d2a1404454851f274d2e8e7b990ab14812e66165833497232d8c8fd8ba296bf2e648fd8b5e96bb2d748fd8b90972f433c2a8851d172d1a7e16b869e9b6b11d48e44d63842e373a13fcdb514d103860708f2704fd1f261248313066503860708d6317ae09fc02681510f923d1e17080ed022214dc3aa8c7d107209c498a933b015a02bc37b8c7b052200744398187094622c271ac2d520c1358e6b1827f17ae1c7c708c2e101da384441c8271238938c68e182909c2314dc0768839029e09c48f680ad267d37ce74b8a729b6b02f450c4d6384fe0d8c5eb4983863a31f21b1c2e102224a241b1834901de137429b941504e202b495b8edd02ee260a63bc2e1052131368cd8a4e982731f47db80d90d9e2f525edc4cd219e3a5c5c7cac1222a2f6a4a3c94714612ba664482111899260e458801c92a739946f2820f1c2122c603e88b0928f112c51d47a38a3e3cd2070c04d099a2f5c4a98bd70f46218c070886d04fe01344a3897f9e4e29024a3c5d1099a1c04426872681c32f5c0768537029e038442f827f17ae013405680af128e28fca018a40928f141429b897f147d22a636786d91fca28da070cbd701da14dc0a7827f17ae0b84076804d167a038438dc17d15d1038628288610bc60b84086853702a21c6c7a385050a3e1d8417080ed02360a6c38f8ba3107209c44a3829101c2169c63b86fd0eba502a38dc0af015a0b8408680ed022214dc23984dd27ae4cbc18e8143003a22a438d83ba8f472f5c02684cd0f46254e8678e97147e3e6c51b48098a6e053a3d1c85f04fe2f5c0768537009a254c0a782e1021a03b40888537015a02bc28287a31e4e20244bfc2e101da044441c82710eaa4c5437b829126760c3c00e818710e64e1c0cc807d095a02cc9bc47a3971e26044bf87a292a703b429b814f05c204340768111015a02bc59e8f47101101fe03f8ec090132e444c189850f473b043a5c07f003913be28f88610bc6133480184ee8b5f0f0421844ef90be3dcc5568f2727422e8a13fc74b04fe0e2e1c582cb099a0414440825506690e2e266911d05962024363810511020cd43fd87030a821e8c2a88e970aaa13d42778e950fb221b440384a10e5a0a9c1c585850b5e06e492f47a385960cd4381810510be218c76c8ff310da3a540ac82a70e5a0514027823704a216c43d1427f8e9609fc0268bd71476358c4a98e97146d254e51d84cd10c621b407687030a6e053c07380ad015e14144a98755262a4cec00e810b182628c42738b9f00fe3b04162872d0e56172c36783b907f6) (ReplayFast.packedGroup 6 0x41442f815314311e061ae8f270f020d740cd816706c61d6c2a3853710ce0f045a3847312e622a474b843d12a125ce29b835d0eb6066c1b180e102ce0c743c088670a3e1c342a38db51452041427386790cf61fea433c51f12e6147c43349739152154c74b854d088629848cd8a44915321ac40d8b5c90cf29945148a15020a02f40ac8ed910be3a5c94d8a6f2336292a3c0c35d1e4e066c0b38363147623dc28f835d01c20c7438684e90a6e151c3ad8db5143a04143c08a35168e11dc273916f253a18d465f44e78eb6151c27347818a3e110c2a9885f02a62822273cb47095a2c7485080b3086e139a38dc0ed029d139e7c18552863b2a147938a7f145628f4082831d0f0229c21b1c53706ba1d6c2a38db503360d8c38684e901da0be438d886686c70d740cd80e11e4e14dc3ad83631456299c082831d14e23a5c42f8ed902b20e2605e8a1686c719dc273431d8eb6151c29b80ef063a053a1aec19b02ce03841ae83631512066c070816706ba0e241b18b630336059c520848d145e2a0c53a81050f03130c4408b5c87132a1c1b1c38906c61e045b1848d175d1e065b184e90f0212344d187450a3e28945378a610e12430c94980b31d72291a3fdc4e901da0be438d8f910e751e062468a1d1eee28da1b1ca8506c628f43c08ac31d2e29c23c0cacd1fc90e2620883890f021fec086871105da410c51f8271057e1a0c9b888a91c5a197454048a983be098a3fdca8115a628b23c0c51f0e8a2aec9ac84ff252e28521c4ca8506c634121aec35d01c22a140cd84e906ba329c086871105da410c8a485e504e20afc0d2805725810d760cd80e106ba0e2454384e90e220bb4246873b0d9e29d44548b608713066c1ae810d0a6e05443c087fb09d21c441769043091a45247bc8e070e7617943678271057e06941c480571716050c8678b831153036443847fb81c2066c0b3835d0f0225ec7084781821a0d8c274871105da410c24691490e7617943678271057e06945bc805722b221c21b1c3631c210d760cd816701c20d743c08a87091a29043fd8e9714e91fee29b886b103629ac1e084550f5224d449c831328320ccc2f88645208d1e06543848d11510d760cd81670a6e03845cd87fb09d212341ae8745176a3a5c8678497092a132c3c088cd1e8205640598972976b2e0c4d1c4c306262ed23fdcb9b0a6e25ec5618e97219e26944d18bd309961fea561c85f21e228aa4bdc53708f63f9499786cf158625ea5cdcd05091a2e6a682c51f14563ddc84784cb14e2466c5264ca7891a2ebc5444c1382ae05642808498975f2ebc42f8df2975f43c4516497394c20f044b94b838e8a217c76c8f7309321e0c53081590cae2e0a5b1c0ed16c313a408682ed02861c4429b8839029e09c437980af05220afc0eb818692e7298488c8a4686bb147c5b08a1d1eee25cc4ba835d16c522a65cd8a7511523a5a5cdcabb14223ddc5034b6196c22e6a454c8a910bd2e2e26584c3175d2d867bb8b6096c72d8c9708b8a910f217c9359031110d2fae79b833117b714048f0881284f709ec3b64bd78bfa1cfa5eac85f17973b647b987830f0a14049914bb59eca1b3c7ee8ba90dfe41141984ba9902220644408f731f3a488424c4ba3844e34125d0c70f0e7d2e7642f8552972f17ac39f4b919f86048a0a9d0311db202f40a984ff25492e3e3ae875f0eda0eec387873c97030d341a4840c833f09ec0cf4b738e8a1daa4bdc97b17422dcc5ce4b7994ea2aec5084b7797d613bc5c34b69887e29c47988a4c96bf1b3c79a4b5d86265002599c65f017a110c59988cb119a21047a0912a96671e0c3c28501093e126c8ec4ad38e1219742218785119a3e747a091230aa52b363678ac386263d9255dc74525562ab446684971f3a433a556caad25552ac62a5832902d92ab646680bd218124fe3a287828cb71f347e08ed910c6196a499d131083122ce1e093be90af110c05e866124da05620cdc19b02a2152c0b6875b06360c3429b85471e9e12bc5f488728f43197c6488783119a1b8e7ce8f410cb7491c27a905489df133c07e8709211e324427a8ea485cb3a5c75f8c128337066c371853701c2152c0a8816d232240bc54389cf01fa133c172908f14550b9627a84f30a362ddc15ec7091d490ae6267937a83370b940a8854b02da0384277831704e20c2c3a1819b137a27344e989cf1f0a123446691bf1391066e2a5815102da0c5c138830b0e860384267865b091a203442f8f7303361e8449c419b82a2152c0b6831725e2467c16e8271057a0c2c2898711097e045c3af82b9033606942de873e8f4324947c288ea8cb729fc50b8a85150e433c7ba8f84833709c415c819b204a4a9c7c8829289df0384277848d0cb6274c4e889c91eee26fa32dc0e109de123417280fd099e203442f886110c6219476c8f7311523d747e08891127e215c5448a2f14ea24cc49b8a1b1506147c74a8c9102b2051c0a280b301723ae4528844b00da196a332c06f116501b603680dd0245196e3d0824b0c6a42643b2865b0cb2199242bcfe7145228b479e8a06901b433c6f947d181b245f2332c6d50dba215a172c2e50cc90e262a283c108aa4a8c3d4874b1fae17c432287390b4a1012172c1510a9605b418b80e105ba467c138830b05721d0c28a875f0eba0b9440687d1142e273c5428a8714e2))) (q (q (ReplayFast.packedGroup 6 0x16e452a851d0892154c42f8bcb0cbe28423bdca6d010a14e49b089e3222a40bc538408594da16e452a851d144a1c243bd8a6f010a272426780ff0592154442f886b1fe63dcc40d82a70f0a0cd411c8a10810b28942dc8a550a3a14e40b088c513c64ed4222838b211e291c53884c10bf61d543bb91f7116a0214a07477b944a29b42dc8a55089214743bd84cf139223160b0855323aa278a3bdc5b914aa1124384851d0a9e217c7b98f5b142116e62dc8a71217a28dc59789c905ae231453782550ef629d419a8b7d10292cbe0b490bd0ef623142dc8a7514de28dc5388a6d1f6e1b3c266870104aa0f7c8148d1f1c6a4f9c1628a4713f628940438b2f26c23d1a2dcd0bd146e16e44e48ea7144a0b243bd8a75118a29bc12a833510223dcc9b18a109d4f16e486084e11d4d43064e488c514de1dec53a8a6d26c2278c64886e3119a19267c28a108b731bc417c85391d5a13a429c8915122219243ba87390e7616e43a850bd82ce42f268fc4cd0e0217442a68d1f0e4d42f64e4877b14ea46b4538816313c64454857c16b14d9428e07f82d1024942760b189e2a1330b247b3508d8e020b5c7b450839cce41866cd905b842a379a827c86b103610f419a477b8ef646b4538477b8ef64d0c512477ba396284451b824905961d3c2a38539122a24443bd826118de4ecc1878f11050238125beca3710da0b5c26a870116f9411e3cb864714aa152c48a891102ca278c0418a7109c241ba822cbcb209d3a6625884a31d3140e622a8eab21da4a8c808c6450afd106e37985970e710b0e20d871925720b0a806c343230d3e8e386879497672ecc2488fa30802136488f46e58b221b927b8c59b06d53c3e1e8839106a91b9623e8f05113e1b923a0c68d0826113a030c4ab05621d040d38061097d0e9e1d38f7082df3c3c0b75003801e00240464fef801e00240444d01a4e64a1411782191a010ea639a83a90c15164e2c9802b02dd3f8e2c4816e84db0a741364fad859248427c1c0bd27d53dd633b8feb23493dc62cd86089e97137c2ad4bdb89ea2f6a77fc6b50c15037e06a80de9da338c4894846c9d8f33b41ca8e589d7f0de41db4ea5803200340584e8b802e002c0584e3189ca13842364e17878e10d2349c6930d323a2a3eac4cd240d157e191910d1d6212f486f815e84db1fbc3ea92d30abe09b203cc587072a01e495683548a9b13342e8854d1e7e1c9a708ce270e4a38ba6f9c0491aaf007c03a4d098b0616c41cb86970bb934162c387871a070d5441087ec994f07c409d8088974716543f1c7e302dd087e10f8ba291171d6c2a3888a989b1d6c7d390df0619011626c8044982715246da4181a0623dcc0c04bd58db24fe25e9c4d505ae1caa5dac4e10a5a156a1bfc42d08620dfc0644baf809e08dc0c9421f975e2ed410e821f1a552ed65d78d1d04524a425d7c22b045a088468b4ba3975e2e8c681822f25212e8e1128ba2975f363c68482231b312e7e2e2916a97371c2415347978a724c6a20dc7190f2d060620d8181093643da5c5c85f1ee621ac40d8ff310c60b5c38080ff054e1e1419a823927c1107e0ac8157093a127c27f8501083a3f8c20f4b838eb61e3a5bcc01f0b060f5c5b4c39506a92d9e3aa91a296c738c414a4b619fde3f32599c0ad24052b4e3768ec6825b04bc096812b218d2b362fa85eb1f512b0e7b98ed91825125e0ac8157092e505a4d1c7db24da2104249841a9307147c2a9497b8022005c064497389862d9a38ac7152275236e26688da92a313149b348a985a23bfa433c177254d215e2a290ae8ff714e488147cb81fe4272341c53921f5169628f935889cf13448a8435d8a7e459218ed399080d03ae1ad8f331e62136486980d901d62e7c919812286234f7478842e5894e43f20cdc4f51e69054e0cd831105ca151c273931528221d5499d816702a61c3479385a5143a3edc047878f147628dc0828a090dce45bc26188571469054e0cd81670622054c1e082e5282214dc3aa854701c229fc51e825512a1054e0cd831105ca038453381531e4e28aa0a9c54709ce29c474b885f282229fc0828153142d0b9618880e10336059c172831d0a8a4c541ae431d862203840cd816705ca0c743aa8f710ff61a0c5358a61141e3a5c32f8bd48d07066c188875501c2059c1728f71063a1f2c3fd8151019a1a0c4338e9710be09844548a1b04aa02f43308d56915319745e5486794ea2ccc50847fb950629945378a150fcb3a5c3338bd486bb0d742748755267614dc07682f9029e1bc43bc82950e7a0a6432082770eda4c621aec755267614dc25784b50e1e1c2c28b93151d3a0f0c1ae47cb863a1d547b88a41147628dc51a865d0f532f5474b42e58eaa14dc54387a914ce15142738a710eee130c1728bf30f951ea654387a910be2f2c3338a168f533a5c53880ef23362da494c8a4c8f03151ca0d45a58a8e4c54a0887552676059c29b870d1f6e1ddc3738e9d1e9a0a8417e8135245a1f9463e44e78eaa03bc4c1436387821d5499d864708aa1ea448187790b4a50621aecf430ef10af608282bc863b03bc7e343118336059c29b80e106ba0d8c18e87810622139c33c867b0e1a14dc2a3875b1b6a1fea273c75b168e11cc539851b27e6139c0828a2c86232a043ad8a69088622a44338a2d021a09c418848a99d2e4a646268a7290cf) (ReplayFast.packedGroup 6 0x4276964814ea11703647d6507f8b2e1a9c32640bf847a013c76d80bf0f821fca83cc6190d56193a761c5170e9e3b0a833c59b223d419608f802100ed411e2d890468f0f16b42ee88770fde08fc3c3504f8b6206fc823c5dd25763b6a784c03d1e1243ca7ffc85b0cd93f563f7887d0f6a4b4c2ef82d100ed3c160168f0484db03541364131809616c40df81948113015409880889fa7077c7ea4fc990521ed403b4f8580ee1ebc3da882110ba0d5431b85dc9e431ad47904ba3974621e2536c5b114d9070e01a81c29f0700dc8b64f7d803e0f4c5374f6f83ca1ce27b3c0f927913d861e98a429e5f234c2f04f1f8ae6194a5c2cb8501c93a46328864f0a721d4c7484ee188fa021205ac76101693a9e76e848e915303fc4544e9d89ca1c44175917a9b331364048410f821e12fa6c5cc5718aa0a746204d818e023d6a68fd18b24dd308694d866710be40c47b990f726a52ea636c90b296d31c348864b1d89d20be40a14ad39ffe10d253ac6cf12e51fde29c87f70f2d29ce378918e918703f416b88c294e303e47704a6f8b0e2da2259c75b06460c321d0c4b3094e12ec256921b03ea0e843034a6d83264aec2ed4a618e021e1252ac65f1d4e3e22523c0e1010528de2cb864a917322e435d4a259cd2379c11f8dbe9423151429b8b1c93f71d141898ff921b513de3ed88410fb215041b880bd09ee1072090c1210aa1278e37889c985ee45c248ac24f142d244e91689f304a628ea488c9db010628ca487c3951dbd228e08588a2913318841afc35f0a2d225e2b19392820f041c7e943cb8c4210841e5487f88b60982406c30527651e9618f8f6e8ef7181c30287111e3d1da63b49229244e371a3b4cd8b1b32083c6c047139f722d620d7ce3b1b3606bc6df46ed9cd61c9473146d78c8647ca324c6ad117116e60ad80cc825f04fc09784be887b08e433642e78e0215320aac4cf1fb902160428a37213a033c5388085146e038485740cf810a28dc48a8911019e0c5c1798f930e2209c48cf82e70e7e1bcc2de927e819f2894067815513910a9e224855282ab05545368085146e3d4453a816309de278a0aac08502d628da067c08502ce28da042c2a7019e1b5c0aa808514e90556508871314e21bb453786d7144a192415380cf14da16e40aa8a5513921124164843d20fd1c4e3768a6f0dae289432480cf14da1334165904f0aa11bb615386d7144a19240678a6d122a2444376870d20ce29c4266855110c621b49f386cf0ee51bb615386d7144a19240678a6d20f2284453086ed14e213342a8885f1db23e0c88789e28ddb0a9c83c8a6120ee195c0678a6d122a24443768ad320e6295452393b522591b5e36b8f2714e91b5e15380cf0ef5192615380cf14da14745d442a7854e29d45088a73019e29b448789130e261da44e48b3d0dae29c451282ed019e29b453982a714ea28447b186cf1226243c3b489c90c9229bc28f871109d21cf42fe85fb13f6291c12684cb0ed7457c19947698e8a147c267908d0aa23f7442f88610e0e1c147b98f5d0f061dac3b486630b161b8644c86e08e270c4c53946d794e60a9c53a8745019e29b43848fcd1ece0b2c7ee88cf058a0b1c53884cb103627ec523887f066510f67be8f88854f10f44f182a70cb31c34887462f85960cc2153ca7114e610f44f1816113920c8c15380cf14da482442f8ff305ae1c0c07f8be0887b033c536880d019e0544194815502d9033e0b289e30a82243c3898a73019e29d421e8a710e0242ac0b488c9119a27247e08f4109aa03f4797908b257910f6296871314e6033c53a874502ca278c508843d119e206c3178b5d14dd18be29690bf02d2116c4e48a610c2f03f4556443d9f0a4aac5378a6108b642fa034c0692125033e0678a6f0e2629cc44b8a7102ca278c487891302d210f44e4807b054f3c9c512407b81fa135416b85410e062e647fe90291022205440c84fb09fe14040a293e10dae1b4476c8ff30f4a01ec0ac82a70cb218bc11e8616819f225c538816513c615047938a2514220414381852d02d24fd440e8a61019a291c91b80bd1f060dc461080ce912f1c4c3ad8a7302ca278c270870d17063c9c32b8a11144a041444b8a6f1f9619dc52a8a61017a0efc88484371769225e0b289e309c2093c0b48bb5139210dc1648f891022206c76c8f8314c2225c93c86a10c662952389cd1f14ea3c9c512904714de150c3cb862d0e2641dc5088657049e05944f183290b7205a452a89c9016e0b245388f8926ba205c21b92568e27245448884af0e261c5c74e87fa9a3f347c5388f478a5640ba68fd04714de347c5084ea79796204268fd32d05ae05a44e44ba98b7229525bec745213122ae862857e8b5f114c2d742c391560b0a031c063034923161968f3b1f0522e67a48757227921fe274851f122a2444300808704aa29bc4418a751f9a3d8446686cf1f3a3c548ab855282ab055445c8a2482ab0be4274816113c64b1c53989151222220c537816914da1c3421e815502a629520aac1050a3e1124319898310be21844328ed91eba22440aa86a50a02172c832480d816a29c2324ca6d14e6147c324816113c621fc5ae464994e61d1453689c9099e203442f8f730c911dee0428a6d122a24443bd89c902c2278c4628a6f05c23f240708a7090ff20445d4887f1ee62cbe24a90f4918b)) (q (ReplayFast.packedGroup 6 0x16e41bf809d0e3616e40ad88430d5e1ae41bf80a3085a12e419e850b0f1e31ea674c3c106fe0274671c53708152b7e6b48cdf023e376a421c33d04c1017e02d805f15be210c211855a99c302740a74cdb8e221c341934cd9860a145a626ccf91a31295652a89ea9843147c266921f21d12f8622d8bb4973b05943a54b7ba65601325b0c8fb124a093c4754357872a0d5a5a2c6b50ca11b9601686e480c312f40304b0f86463132585c0251a0901e6012807886c714d41b14b05899a41224afc52312bd2bc626a90a295df028c87a45618a421582315c7590c552bae2c68f0e9577147485a47378e1a1cda4d7c61920fd267e2c88f0483c30784985474b869a1d2a4cacd7d0099029e0538f5e930b415c02647818cf21e024b6c52f200125a63ad93d292c314247dd4363a3d20d8a433c2df10cd257e263901480db132403641ff968a07fa3a5c74b0099257626593fc8a4f149c722493d81f22c2a38ac75d0e2923ce29b85331de5237e01e836d0802493c8b646858d1a28a20e6c8df11e61a140e681cb19b523ce46f8cd91b62073c6dc48df91be23cc0db81b919d123ce46f8ce1037e37fa46fc1b5037a06ec671468788762992067cb05161e1b6458640cb95e22bac36c8aee809b1a1c06580cf02d601323f2c6d901091a1e47d8687123a05a46da875b22b2237c06580cf126223642a182d70fca24e41898f5691bf447446f80cb019e0134070897691bf0ca48c0404d809a2472343c0cb01c2033a065c8df02c645ec34388df0a924c544d680cf11e624f426a897705ae032c4b4870301fe25744af899f23ca22947f98f731f9a26bc1918be092bf152498a89ad069214cc2488c130d9e1d6c9f38b61135d257649e89690e0625dc16b89ad01b247e407c899e8197237c00c801301951a1e46f81630d0d215638180ff10a92436141828509211f9604286d90fc91a1e34388de91e7058446f46878d0e4d3c26c88f31272152498a80cf121a1c044ae851f11d63084480495d8aea15e42b88569132243e44af46878d0e44ac4ae8931167a033a4aec8f312711a1e479853712da152498a80cf121a1c04343895d16f625824aec90d019e13343438be71da6217a343c579019e1c7c2b48549262a1bf447985371336265436c895d121a15d42b886670d0e3a3a4b6c985133a243406784cd17ce218c43685490032004c98a917f27ce25b4065c0cb202526368be898c91e723cc25e910e91e70c8c00c80130196057a11fc27105ba2d8a067c0cf11e6237a068c06f1201033e06780d111f5033e0b580ce81a308fc0688f27127108fe067892b01a2440c07d890d223a24c43a28aad11d50346475890d017a0ca4067912d002615c40d4801911e6034406785750d0e0c9c6b08d49047e36d47628d4e819f033c48e48f3819e453a1edc181173904263a28ff6819f0424067892a84af1c345c140cf920e095c492890d08760efc47988df019e24c44c1885f1db240c447580bd225e496a067c43b069214c4067800d00323edc3cb86cf242a0f6c84b48f3921a196449c8549087614742a9885f1ee623cc3f2d3151261095e48689070876152c1a485750ad21a2423487e51262192c3198e75157624e47a8875b11f6095c0678d010a66304a680d28902d9095e1a4834b236a0d444328901112213941d885cb0c021a9412b88e49577147497e47e58d122434483843b0a9634047408938821324ac475810911be24341a48abb126214c406791790fca24e255dc10911be24344758abb224123ce3d28fcd11e504261a6847526a2042446c84cf1262433c42f8f730f4a23cc7e69121a2f224e2084c9310a920d2408492dd127223cc3848fdd098644840424157817a055a8bcc75b0a8e0d3423a9178a303141498a517f93561b644db49a193421b644d9517d8db226428bdc16511bd45ae07f9394a2cf379c709820f1ccd459607c93c0a2bb14bc997515989ae4d3a89fc4e505f645ea85ac4c321693a0648685750ae21a2432e867d08d23a02680d25d227d05fe0bf8d00a2af021c3009324a2a71314250410982124d2a8a8c4e11f95453e0b2891ca2770d241a691318a6e1012896c75b1b6b150c2968db4a2071c44881512b8eaa304a894c35119dd448e3b183d8a2431bd4079511d8a864c525d4c4cd01b22ea288cc4cd175103ce26e80f2a207150c270937ea1ff144c28784bea1fb14ac2ad50fb9dd63e8287bc585072a3c1239bc4e10e6d43d60ad93caa1cf00fc0c350db898a1744a0f50c785161cda854c09d279e49227e1c0ff05a2494c7e1926ea097433c24a90a89fa340d47e84ef1849e3bc27d7c80d061d232e46588411f5d1a0e8258fcb08c2135c341483f8e06041441f50c1a4b2205285ec2d101fe1c0c83993faa167145c1f490f297af1c441758bd6a1231c442fe82eb0e7d41ce16b932ca09b03645e6501d81fe1c0c81f909121a103ce079848e9ff304148cc8b9a9f8f43c4164901c97af13845eb40bb898e1b6405d4ef19ff21e0a6ebc325224135766dc8d5d047a375a0fcc17902ee07e25cfcef1173d1586262835108720dc42b04fa38a6a47c26d9d309052529be0128a6e8c5719bc3154d558e1a3e8c8d387908ee301bc826459b9b66355411e8dc685570aac97a436780820d9a07bc53909b614c43778fc720461cdc2cd907301ee1dc2857c45922a9) (q (ReplayFast.packedGroup 6 0x1d541874d639802384c6b18d20980330046f382231a2935869e18d6127d2384a6b0d21704163642689c34b069a10b402647698ed2344c6b0820b044a361a6b0cd8f043235fa689c769245208ac9c04d1183da4c6262dc42d1897437c8d0842e989348040c344c58a421312604c6c10b6e1b121efc3df23293006106820b1a5d2ff628a92a30ea1033e0678c5b1802085c62440cf819e312c1118bfc819f08341058c088197032c6888d13041a033a689cd111bc6088c6894d11844a089c1078d109a9f08dc6d54d49807a3dc22b7c5630add34ae88c80849a3b147c9ab4d1993fe11244fb4d1785e20bbc048407f821601fa553c5150f1610d2366c2770d990cce199881110322a567b98f9d20952a4e54a8a9305a60b1c5534d0f8856057a680c4e50e1a41c2674c7ff0ea23c42596d33d1ed622ea58fc32323092a662c6802906a92a5658f8a9515262a6258fcce9163e0b445964ce985922a4c5924cc38d5e1ac41dc4caf8b46070c1f98cae996b1ebc3dc80aa995f3b9c76e81e9077132b62b193048dcf1b9c3664ca789b60daa58bc17b06024cda303c52f168d05762ce81e90c0d016e02d815c8c0b16740f48604957f076495c4abd957e2af426184c9158d2c363ab87591f0e492a585cebd0ec92c261218dbe95ff450c6df4aef847a09046de431d863a1942576caed0d1e1a6c6574aed99761a5465645f785ee17da572c227191d25461118c9891b732c465e872518fd064611c819090ff0a7451448438ec632d223ac17b08ee11d430f85a30afd1e260dc8556855707541554191836a0a742d981908e331c9414e8a2a8e2f234c2ee466d88e612b425183b707720fd4899462b81520ba22acc4730109155e2d88bae806f00dca0745198b1206cc2d885dc88af08e49ec4425872a2c2a174c507029d0abe35586190d010ab6612811f17dd04fe611811f17d904f62519006826f16cc96591610cd904be3f987c10181033e1058d2a8197032c0678d0f0432345a067c22f0436371a065cd1d1b96085c706405f8ac6159433f405d82b607ec2dc8545067a01747fd8423025e0c9c3ad8b83097a12bc38b805f0192145c00b809d0146155c0b685370296032c23686b70c563dd412e818502fd032e22c810104c5017e0ad833d025e0c9c02e8ffb17061bfc25784bd09521d6c09f85b9084610dc2a2824500a6017c0b681350a2e146429b85390296050c162813708b2236c38f813d019e03842a78fe90195033e38f8a57148e033a09ec8db213640a452b8a4715d904de0b682f504c5017e0ad833d025e0c9c02e8ffb170612bc2dc855700bd04be2dc805d025e0cf443f413588e64eda097c13d02b60cf40b6805d1ff604dc9f985b9084a151415782e9026a0ce409785071a0104f619e815b00ba04dc0b6810d0b72108c2a28aef0a2e128c6be4137867a097409b81e503a604f425484ab06060afa09ec13703ca056c02e85b90a160cf4130845b02da043409e41fb80260064064413d9afa05b209bc5b900ba1094674813d026e0ab40fd82b5056e43fa09bc13d19d2056c02e850b067a15640b682e9026e34640fd413d80ba056c9c6833d0b72014c22b813d02b616e419e938d00ba014c22b8133021a329c2858d6088af05b422b808a827f01740ad8ffb027e2e0c09f85b900ba108c0ad84370a8a0cf405984af19b61c643c485170aae14e429989e914f2210c42f8ed927d628aa421c983236a2f62262c4c51fe904fe19e815b108604fc66d89e8827f056c19e85b900ba04fc43f816c827f3524421815b067a0c9c2dc805d084610947fd8ce90a8a05a4821810d161a2c5c572813f097e141c2398cc31612197c74b8b1110c2115422c8d010bc62bfc57c80d912a104fe2dc8545094604fc28b8aef84e22bba6a4c84302b60cf419385b900ba109467485450a260c0c6a4810d025e353c87f4d49864e05b42ac82ad0e7e27a2421c15b067a0c9c2dc805d084610942a2884308e614cc28b8d4902da114c22b9408855b0ab415790fe9a9314cc08680ef09ba43fc1578d609087056c19e832700ba33a405988430aae05b4821808514f22a1c74b8ac310bd210e0ad833d0b720174421845b02da03b4680c15b067a0c9c2dc805d08b605b408684230a8a09741748d61094612a46a4851699c314dc8a2437f9486112452440a589721e34216405d80ba056c19e85b9014a05b40768d010a1614543c58ce106fd340668082f504b934060768d010f1e12a425e84b91ac214242164d018cee0982052c5b9067a4864130405d82b61d2c19e85b9064e34046da816d0a5a156c25384a90956381c13882bf00ba027405180a51d9e10b495c85c303a60eec149859f02fd35261818d489a7334e469a8e7707aa39e26dcc3911ec136d60ad833d064e09c46da44298a8a12b421485169b6b056c19e83271a02353c577810d1afb03b46b04d399a7239fc1e98d3e9a730f441eb8d389ac3050c67093ca9a9f2bbc086815b095204dc6a4c2bf1a33338402e4aef821a056c285814b061e028c577805d268e050a682c0a30191340619e815b064e0b7c12e4cf9866a3ce43c14ce982b616e419e88430d721abc2a28ce9243214b42ad84a3094e10b428a83c910e631ea674c15b0b720cf442186b50d721abc674938d19f214241e4816d01621c6a67cc15b067a05b442186b90d5e) (ReplayFast.packedGroup 6 0x8ee2cc8c99193a08ec28b8cd90ebe0eec6f3867f02f22bbc4ac423b993a14541e383c907964cec7a18e69146e08ec733868f169510867298e1302d248342968c99193a0b7c71d82d720fe138438891ad0bee3bb4406916685ff44743f08e13033605940b4852d193232743f485db0eb6145c21082ff1357276c42bd07f155602dc51947e9a23a1f84709819b02ca05a42968c99193a19c4906875b0a2e108417f891505ae38ec64c8c9d0ff64ecc328830f04fa1da217fc52d05fd1f860cd816b04c11e4e0f381e922bd1c4e0668a931abd10863ad8793221a1084254855a8ce30ca42edc3271ca50bfe5da8cdb10ad066e0cd82ff063e43aa197c38508c90bfe0cd816314722f3c0cd82ff065e1e6412e8e12865f19640b082f71c7645c436791ad144e0b245658ab915921c2497c42ff979e066c197816105fd0cbe1978e3b02c219c2197c2f50d12405416281ab192e326c12281f103ca07cc0ed8ced1b36398c6df804b004616242d88fe30fc21fa43f7885d2102176c2ee838d065e204442a89ca8ceb16d402881928ce32a8c56382c916fd07e67969060836b4acc6af419b979e326464e819b02da394c4f281b5064e043470b912a836b279487c8d5f019a19dc12b912a8337066c18b8e528337394c4d589e502ce384c18d833b225606d42fe917103f21b3c0cd82351bce19c46af80cd25664982338c23b017a39a448e8a630cea19c47c8419b96b62d2487888b7235a1c4c0cd8b58836b450c2fd84e5036a357c9c680cd23fe47da4d5c245193232744d5816d1ca601746af91811e4e04344f28b53225629f451c8cdb09d241148a4806316112d4e4f289ab02da394c02e9181021a326464e8b5301062d5c70bccdb05da13a48a482711c2d46066af8e53064e279487cca13017a44ac5318b1b8cee095a0dace131ca6326464e831721f239246df8237036a2c6a5e7cc99193a1fec5e7517d9a5e399c8bdc22d1b35405680a8e12a2bf3b1c7314447888e295a422c0fd01060b5c4228a5ea29f282c03789ee9527276c50480bd14690bfe54982ff1c75450e0488ced1396292403789fc955f283405e8a5295572aac0418aaea25f48744e7512d89be43f257fc08314bd08d61188233046a2bfa895ca792243291c52b4bcf8ca22f3a3f1c5890fc61fb288eced708ce397a88cc09119da43a687489c097bf296c1a88a4c979f2f3c7334bd19c76366c0d781c525ae33b25e7cbcf17be18dc5e84bcf8c6a18e45e74f1f8ace3c7a881c1570cce46ba389c713169143e671d833b1ca543d679e8a08a1d327cc0378a30a19b1c0c07f82a2a18b275c12789e69a1f152468750c181fe0b5c860833095ff39a457f8d5ea16b0a146be50a5849227ba5dcc5d71771382e3928e0aa12f002484b4fa59f4a3ba20c0c65d0301428e83989d6a13f1c0c1659028a113422419b5097878a451275ecebd08091bee37d87daa0ff245451e443d8b6610f21e5c511079540e65bd91ce8bef1bcc2fb4a9386522a4a1abc58706ad3f5e3488fd680c312c40304d09837e342254cc3d715311b363ae86cc95d70094575501d8ce619bc33b804d0afd2e8e26a901c91730f0481c40bb8a4602ea015c02b17451e1e0df8786896f344c45c4107896e041a1e5c509079502de08d80b692c314444b0485589aa2152136c1bb04d902fe04d80be9faf090497947f78ebe1fda703c3c51fad1bee4208e0688571d6c809842b06e90d8637d83609c0f0efc83f419986960d347034117822e066415f508da61a0f6283fc439219941c633b913c91570eec45550578e1e3ef41dd90c4a0572d1c3af83bb1f7a504a24acf690662127c24a902a9197199c46592aaa0a30b4c9ed504b8e220b8c39e4665888a1992217c42f00993cfe3198f3ea0933bac326501f84921daa7e8c6f104e21b5c7e850158492284a808c2491435401e169901e916b17ec27288b49c2f018c15f470b9c2e119a373c7550e1609dc3734bcb85922f2a800c4532141018e25f85c500c53fd62568ec89fd342943524fbb9d2e217c7d4cf7326c62862429c85309053e1e2cb8fd29ef7093c3b54ef18cbe1d14778432d84a20cb2375c6eb1ef5245648a8a7e864b092450b42c3864a0b0a767c4411d9d0b0e08a82c320253dd62218894897b12f47d34f719802384a7b1c3231d613aee88784bd864612f40af400b8022002c0458eba865b0b1c1964f619f5244f27afd16f01993d5e1cb8d8e9e7f11243504eb78e023ada79cc0fd271520ce1658f888f571eac4194f0f8e1a4a749384f05a74a11a2779c51506153b4e28485150ee9352636284051a92102a586cb0d26a926ae19e8e52935326ac4d4801c9d9f02f484f4ebd8c7e4042747cf3f27cd3a062ce85a70e7939d66bd8e45a6723582703c435009937fe22f93ec858709c43ad82c28303110c0c04de38e060b449cf4bcb899e0cc427990989063197c5e544f389e6457a382c2cb10611b863a2908d0a3e133c7b190cf1fba217c43087050e0e3dcc7ae878316e6162c30886e09b973db46e3c2c920a12e7e0538cd8856f0ad415b8b9e9b7b14a45a34db5a41e0fd44494db199da366c0e48e629b5734bc7338d918436379a6a9cd911aa608f46d84d91846208cc6a24121899e04822abc2ef263d096611b82590aad363e02585b12475361e25384a90b9135fe7088e049afb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c83240a78d121ae43588e631cd20e5496640598566392201bc059026639640e585a1014e00dc1d583a503863dc21d5c1331cb2029c0e580370a6616846978c99193a366c1098de70c3e194c11ac7552765029e0998e590396168402c82352266029c7098c01074b187c86b8652814f04cc72c82352266010c6978ced003e072c2d081871ece074c0f280a6846b04cc72c81cb00b235ec69785a1070a366c676821320f2379c734861f25664d947908d5f0d12398c6d885890b5a37cc91c85dc839704cc72c80591a5e399c11a83a5251e072c72f8e630d2e45f41d586c514b10eae2d481c2846b399c697867100b204cc72c8d2f22f644cc26c85a9008633b400f818703a6079453880a781f2029c6df8e3b050a35dc3e1826d1c6506460518872814f11ec49e80f91c76029c6bb413380b20e146978133046a00d41d58e13044e399c2d185c5075a398c2c38f71030e187c94681ab03ae07ac32986a91b7e38ec29c8e69029e4b3c14188771c661fbc0c845c59a5e397c7b89303251a398c361842121be025c6af43ab846a04cc1d58e6707a7168c0e143ab846a04cc0f380591a5e072c1e98e5f075a0eac731821b0386379c2d393df081e39ac0428dbf08fa35dc1448e3b0e7206f43768b3487a7086c0e193031bce15947318f131abe025c2104235846a35ea15ac2b50b8904ce1a780591a5e33b40998e131af6089c73385a31ee2187c94686530be6187c2d18177076a179c3538d1319d10bfe0e7887b0f624b3c03a92e91cd2012c6af8fab1b7d04ce69780591932327411a82ff0b4604cc35b86510c9e0f2e29c8eea826702641a783851cbe0ed409986b503d21644328937d0de239aa17fc23519da34bc02c83851cce163454c8827105221f43da821b1bce103c6df82ff0796398c0df85b11be617746af868b21be39a21e5c6b903d2097a17fcced00960d3c1c283b51aae16740f481bb030e38ec799803f051602147278d76846b34bc02c8385193232746cd859522f6399c04c81331cbe1adc3fd865082670f4c76f405980b20bfc1e580591c26018c2a581330bb61c4c01a85a31ee2061c981861f03ae398c3298dbf0a7234bc11a8e5f0d5211947348411047204bc6af871b222104be04b8789009e04ba11ac235071e290a3f0c38f06a91c4e02c8d7a8cd316dc3344671844e384a334c1ef207517ce35986a91cc6142473445db9a5e016470982271cce35ec9468c00879701647098d2f19da018c2a581330796397c23686b30d52398c73485091cb2339c2d085331ed6053a284c1cf041a379c30f83950b0e4b3c43e87b31be60f567898d5e879734bc6dc82ff9cb23ba46bd42eb85d6112455241339a5e016470982271ccd016669782ff07aa016435a86b70132398c72f8f830842396202cc3d505fe34bc031854b1cce0f2c72f86b108ca45ec0f380350122023402c8053086a1424099814e88430e3c2ed43cb846a399c2108e6314860e3c1e54421845a4c0c6cd43d585fe34bc031854b08da397c11a82ea85ff34bc64c8c9d19da0bfc1ea8e670d6a1adc04c8e631cbe0e5c2ed8e591dd2339c8b68d9b0a6610822edc3d30bb3161c76f44218012084c4398de687ab1a2467680630a960f5472f86b90d6239a4210841108c9108e2c183d7121d10867318ced00c60f2c30885ad0b06007c1eb839516f2261c40f8827201a216c442887d0cd218ec2ee85d90e02147c0e886d121350f561ea842114850bfe031854b05fe11b472f42ff9a5e0bfc04c84231cc633b403183970bb6112452545db872e007c5d580ab0d221eec73488231efa39642d091248133026404b81b51bcd108e2cb93651bce084c656815d1b350bfe697806305fe399a210c391079739641168ee91b350bfe2a5846d1cbe0f54175ca590896290a158c5a1223d08ee1cb83911cc6419c72c423587aa0f4c7338f831cb1072e1ea83d71cbe0e9472c419b99da366c6d881b10b2e3f4c6df40a7823e0392031c19b02d2029c296823b103a024467681cb1c26018c8528169046909ee7098c99193a399c8b3822710e6027c69741cb82d60972031cc99193a07040db81cb039e366c6df8e3b1cc64c4c2de859d05620acc30484e100c508ee12f8e1302d6244a11ac16b2231029e0cd80a702ca14b464c8c9d046a08ec0b587132432116c2ad84a704f643b45b382eb0ca617cc2d186c3250e3582175d16718961b0213dce13193232744069167180235841938eeb0b462fcc329423b8a5a326464e823b101a394a11dc2351c2605942968c99193a09248b38d6113ae283477585a30106194c8d68324846b394c296881d0d12326464e805d101a357c6f382351cce1adc3558e5f0ab639a42538413048210cc5074235842a366c0f381e903a63ba46768e631b7e3b1c2c1904e814f066c0b587e11c26066c0b281690a5a08ec83180cd1abe2a4c90690c5014e3c9c74e88451229029e0b2852d20c603346af8a93218a05a490684df19323274338875b0a2e029c4b08de7061e08d413d8cdb0c021cdc140873e84f7245405b90c1144108ee3f08e1316c2066c0b281690a5a326464e911d05fe108411d902513b6215c270871105d61cec39f85990bda0eec28b830b078e09ea11dcf27223a2d840b281690a5a326464e89ab09c22ed438882eb0e761cfc2cc85ed0476357c4bd8423174d) (ReplayFast.packedGroup 6 0x3048b58441087e29fc9ae8a76839700ac03c8d2f003e0f3422b87ed0f7202ac04a81288383187c2d181d9189101e61e68401263e39640d5802507220704731869d14de161c03c8d8f104e36fc43e81d50bc238ec376811f051e35da0e0c025035634440ec8e3b1b7e012c03a87ad0f5e1fbc41083550aba16449698e6b053a4eba0dac02b079a0fcc1fd8e591a5e3004012861f038239a435490df1abe012404b80ab0f761edc41187bf14de398c0da85b71b7e08dc06084110d01070630f802b07f634bc1f98e59004a0fdc2848e630d663e840e08dbf009606dc22b87f30f6601d403883850eaa1dd41478d77023e38ec0f687330c15070630f8fa10b7a07648178f22836b1a9c2db8619157e0764781815d9d721a020a0c1930462379a053ce131cce029c1138d2e814f399c0398e1322ce3cb40158e69014e04ee1ff83ed1932327409bccd91ca5029e72c858d19da00ac1e680a71cc6073c05fcec714de234c0e540a78c221a3c012858d068600ac1e693191a22076471d8dbf02e2115c2d982390fda1fd43d3886f0f8a2084407863b06aa0d6433586d50726148c7358853050a047c06f8e3280e733b401580a71af6384c6cd81c100460f341fd84011cbe39642ca839106aa358441487b525d206d2031c76103d2057430281871dba0e1438f86f1007e396473586e51aed00e69598c00806f1ab4334402b80c600dc0158039017e01cc6cd81e7263d01ce64e8c99017e00e401880b10282398c050809d1652379c0398e5f026e1aac32882eb195a14e486c8ec2826f162472f8d5f1cd21a44209861504823a7c444887b026e06ac0e38fef027638ea09bc5ad026e17746df838503ba400a0a0c6b50b2e3a42039c0bf007200c4058809d1abe02845948de70a96326464e86b705520504039865108d2398c66793a51cb24b5c0178dbf0b621f8c76d40c38d3a096205fc03901864c0c731931f03ae36fc2d881ab0b46384c018854b1932327459480b11bce025404e8e910462357c3448789009e1fcc3fa87c1101e0cbc72f80bf0182104421d8aae865f4c0c73185a3256208ec72c8e690b0e3a7c8238411065d030e01c80311652358201ccc99193a030c01c803b263e4b942d181ab03a6398c83c8e6900e6397c3488e691b7e00ec59480b11bce289404e86151abe0bfe209813680e71adc74880b08073366c0398e630b1236c401c8e5f19da008c0618c99193a3a9474582ff076a00f42d088df11e643cc1bc861b0ea2194a17fc397048a152c17582b106fe1aac72c8e690b5a177443c882114de0d5c28e84c313ea096c3b58a3080e7030c64c8c9d168a0f2c79040598f6201ca01ccd9b0186152c35b805908d2194465685390072186483c859f0eea1d3c33f42b399ae499201ccced0ca214e41598e6305fe167c6678e6b0eea396428a93a5013a02c401c8d770b2645cc87b42ff8ca214e464c8c9d1dd6193a159cc99193a3bac79040c38a96030c722423b8d524492061d31f0356168c01d8e1319da326464e8b290162379c04e8e911abe08cc0618e5f0476398c36183970c32194c5478a0a8477384c01d8b291bce02c404e8d5f04664c7c2ff823b1415030e1198ced0d12168c64c8c9d0d521acc7348e6301860e141598e59226623cc86b8efa856700942c392e924724b3a061cced1dd2119472c8ec7082200942c382ff11123a7a015c037005600c406182b303ce4f340588edd1cd6400c7f78e59070a046c0768d7708fa267c0168b8485670da46cd4141835600c464c8c9d0552398c0e381b31c7636fc04491d100ae050404693d1073e0acc25f43699cce00c4594905a85531ae41d6846c818700dc015803106d1029e7338e130442366a015c03700c633b4015803b06ee4b9473180a7035606fc0e88e3d1dba061c6df8e3b1cd639642b1840f04fa0a241a1802510ea379c7198d771abe05cc04d80d521ee012400240a799da152c73380a7070a4b94731858300762ca40588de7013a357c02482a91b7e16c4827823d1db61a243f987f50f8221742ef80c30d2e397a061c03b016202542a584690822038406142a9807602c400781d3030e158c0d240a79dd239649728e630b0600ec59480b11bce02743098d5f0092029c1548e5e814f11b423286890d62029c2088e6910ee16b41208ffe86ef00dc015803b06d32ca48b342a99dd208ec72c8025255e2baa0f0c68714b104ce22b9161087900ae733803700c6366c01582211c2500ae6cd8ced1cce326464e82151bce027c01581ab1b6206c40e28dbf1c7616f40f0887303460aa4802402b9cce366c10a8de7013e1954734858f19da152c099838506d2397c5948039007a35dc72c83771cc600ac0e543779652027c32a86b9073a11a48d08261086a058c9c64369870a08546f3809f0caa39a42c780231932327421b83691abe3ad4024841300ea1eb43da87ef109221749658741039636fc31c8e6303be2cdc29c887286d3027c32a8f130c52455485441339cce163c2a581331cbe2ca42368039007a35dc72c802b014d04ce04f86550266396401e919306d104ce11d8e691cce1a3421b83d115d62cc45d588290d761ed45948133007235da030caa70cfd01666cd8ced193232740d58db10362071435c8dbf1c7611a423685bd075201841bb8059097d072e34592cc8267077c0f98dbf1c76)) (q (ReplayFast.packedGroup 6 0x396412e825f0d121ac472f838f208e357c0b391fe8137015c6cd83cd008e36fc04d8e5f1a1203cc43c8e3b104207945378edd1cb1026e7968de7079a0fd472c8425047a026c6af40f3809616c4684839710ee21f43f787b325a6419414e8d77050638ca04dc6b11ff6058c130404780ce170c0e981a51dba011c72c8ec714de009495740598002009c02c8d2f1cce026c6cd859d03d2364405fc6251891026e000802700b201e6697822d1ccd016673392e503f1015e796905a806707cc19f8262804f000401583cd1cd2015c01383d319da00cc73180591b7e06fc03c8d2f0132007c04d8d5f256628940da92d88137007c0e040798b5a33b41e683fb0802397c72c8ec70d22161c38b8a6e80b300cc731800100ae009c1e9802b079a074c98f8edd009334bc72c8ec701321762019c00100ae009c1e98ced0b4639a401583cd25ca07a469781871dba026400f803f1cb235dc1a180331bce05cc30a80491b7e28942d9804b00b21fb496c81bb1c760a2c13e8e6b1c66164403c405982e60d0c410879b1df203549d78e6a8093009c02b80010b4607a40c3803f1aee001c1e98ced25ca34bc00f80990d6a00ac1e68f171e323f4c97d8d5f05c60e140248e3b0156047c02c87ba8067009c02b80010b4607a40c3800d25ca34bc35a83d319da00ac1e692b3017e476c6af8dbf0a6a1d5481787751dfe0a2c1c28e3b0376063a013c0571cd200ac6cd809b1cc600cc6df80271abe4acc6f382131a5e0fec20080531cbe39644138691071e21f428c40279b36026c73180331b7e06cc2c480571cd200ac96587ed1042014c697802702dd014e2c483cd07f6100472f8e59005e1f82019ce690136398c2d68d9b0b12015c000802b079a00cc6f382131a5e0fec2008e5f1cb21a44017838f06aa207c413885b10fa3f5c2ee8d5f00a636c2019c09b1cc6366c02b8e69000200ac1e68c99193a4acc6af933902524684697800f012a009c06081dd25da4bac2e3829b086a03cc72f86910842104c0558e590f761ef43fc89f90ffa212418381c7089e38cc71d8269070a00cc6bb40f38d6e097a060ce6300560f346768db1031e0e5c76383f31cbd026e6cd80571cd2000401583cd0d6a026c6df80c11bce28941098d2f07f6100472f8e5901e633b40fa825e81e7165401781b100960e4468192c4818300ac00080571b36026c6df8e69079a4acc6af804f048603cc6978099004e02ac3dd87b70f3a1efc96580c1035e06c42098ced1cbe0cfc98040f3a672015a04dc5970d6a39a41e68c99193a3c5c0ef85bd1fa6357c1c2941d009a02fc6f382130482026c69783fb0802397c72c8413005e16541aa881f0f7e03cc67683a103c64744086877a81e7012406040bf9e3216f40ef81790b2e1ad430f8fa125b64c4c7a1871480af39a4000802b079a399c30880bf0272379c0b9821b042a34bc6cd803b25ca4f340f381c31cc639ac76e85630b0216b472c834300ae4bb40538dbe80af39641a18e671cd2398c34587731cd60f3402b8dbf144a04ec023804f011a357ca0e924880af015c8e8808d034e410c079903d167504e67338611079a04e40f393030386103c76e8e630aca16042d38dbf1cb216b47898e6b02e20d0c6af804f048604ec053c1bd1c760a2413e80a71aed04ee0b8868b0b5a18449628a6d0fda21bc41586d10c7504e67338c99193a366c11680711a5d02fe7348e670c22000401583cd19da04bc09c8de702e6086c69792e51cc6160c2d6868b0276396476380bf004a40340d581d11c7a38ec735827d0d8e38ca09dd2e51cc63b741fa81d31cbe36fc1cb8786827333b4733800100560f342078dbf0272398c2c1868b037e02fc09d8d2f003e06440a081ca8323007c0df852f1dce0e146c74141993232740c84139800200ac97281e91dba102435c825e825f366c73382151bce08b4697802b193a326409791a1027244c2097c09f025d04e604f83f910e502fe67680bf1cb104be1ff887280a707740299249283a20b2053ce3300f33be436391dc80e3027c01cc53710e5000601583cd193232747098071014e00e472f812f027200d42d180791cc6061c0d581d71b7e000472c83fd08020fac09b8c00800316c434e8587071e177443b88790fde20843c483551abe000486f814080f301e409cce75014d04be01c8e5f014e01c4709802b079a39a468986951cea05dc01a85a32606061c73181ab03ae36fc11c812f1bce3dc430a840105fe39646af8587071e014c04e92cf003a03a443c83151aed04be2d18035030e075c6df82392606398c99c8d2f2566357c209812e8073029c0388e1300560f341f983fb1cb234bc0148139006a168c6009303030e398c0eb8dbf007239a486f8d5f012e06d43c4403980e204e405385a3006a061c0eb8dbf035600ac1fd8d2f07e6396401483cd0072072e6af809703834b2c0dac851015500e6053802b07f600e47094139814e00ac1fd8d7a814f00ac29b827a80f34c0c038407380a6023201bc3ad006d00ce09c803280e3384c01583cd19da01cc05381b51cbe01e46978c010c3e01c473181cf072e0f540c7c01f012e32d46f9407199da00ac7098073014e06d472f80791a5e007c60083cd192e326c2e581c11b7e012c0db81cb1cd21a9c4d790df1abe025c11b80ab0f761edc3ce87b10f7e19d40c78d5700e2) (ReplayFast.packedGroup 6 0x163e2c78b148c2318cc58592648c1717b45d04609850e1812303ccc5195611f461446059de6157418445f381022c82210cfcd119221b47e0880708410b6616c82cd1455179e38784e5172d07166d28e47038a33ca2f0c7010db246a485545dd8a3602122edd12113c917660708a7a8b9b3fc404245c782d6272a2e2ccf719de11f466645ad81c226e22cdc1051f8a3f322cbc33f1c4d16564ec80831441164e57f89ec8b1f2ddc568458983f626522b0c2990ac20a522c1c4cf01fa2e44923448f85063e94247456185063a9a2aec4052672101a273c5d109ce218a293c2271c11146638190da8a1314d49f744238b96040a167c5d3059e391a078c0f1084511ae47d8883147911a60be903488cb03645b1444f9992348c0e88d3a884310840c48238887b11cc303442f889617443ea442b9a76348c3928d40884b1bb471d442383060a62210c0ff1bc50f161e285cc814700ec051423985a208e2018c0311dd10eae17183aa80b3075c02c42b188020ac21f8d2e7185d0f962a2902a87ab12bc82b43cb8c4a2c5a00bc0171c0d0ebe29c8b66875b152421543ab93c63f421d4ccaf22650e96366876d0e790e869b18a9e873f494c45090d0873b170c361439b916e2a5445f439384920cca1bfc2f70de646aa1bcc48d01090dde16488c486d335bc70d847d1c510d7e28d863517123a5a08ec11d0e4212821acc1f10e7d062e0c58db686af458c7508738865f0b3450e42ff85a601bc17f401f8042007a18ac5cb0d9e158217fc4d30f560e6a157c711021a0bb415f42ad820a13fc88442ab84c2389a154c0f9010909ee2a58269922228f212cc53d222d0906237915284731c0c83542339f123cec92d42318c6a09545ae87dd09ea3ed210ad36d0109084e7fb8249202d07e629f870922163f320f9c52310a5078e12489bc83c3148c5af41df949a01bc4e741dda25e26e20eac4491465073e28e86648363158c0d841cb84f233820e0c5a30ca506d620d8fbd1ef106ce0f08a76836315b432941af8c3e168c62441a9894e12e494e41a186960d34217419b801e3f3a0c8c539261d027604e9100831f33ec692847d1a59029621680a506fa4692046c4b1028502262b185652622069203ac3951e5e29ba039c0750b3500be39887350112417c01740378096355a01ac035006e0eb4235808d00e622ca0bcc1c3260605be2d3873882bb136c2728ee682b7142c77a41418a16444a09dc59d1ddd04e614e8c72826f0ab463c412f8dd24072053c0a71cb5043e6ee8d95042a3942079c1a30342158c003818681bf06840d1800f2661032672d8d97045a349a060c163019102ae6448022814f377c10a8d9681474c640c382f3236d026e863873e813315240874097829a0d7a03ac0751a9a08c46a340758466353a031c5b70b3a182202dc1490a4d016601a933280af00ec021840c80a712bc289878e809318ac60340478146016a018d1330746224a017c08d012213a4451402b82b605b2013cc95190e11f46124023829a145a00fc11f01bd0006000802700ae1aac30c802307a6168c676864d0062398c00f81ab037e061c6df800725a9007e000802700ae1aac01185a30c3219340188e6307a633b401583cd005e34bc04c801f008e36fc025804907e6397c1cb80ab27fe01d2024c02b079a0004013805700460f4c35585a30c3219340188e63005e0122018c5b700c500be1e98ced079a1004972931f1cb2398c0e981e50f26161c0128a6f1b7e38ec40f88271052012c2d88fd48047009c00080570d5600ac64c8c9d1b36008c0d58bd1005e33b496b8dbf0366398c2cb83a11e064a0c1d783ad0e62397c25f80591bce029c0188088805f366c30c86ab00ce06c46d8819b1b7e16dc78b815c8047366c02b8027000200ac0118ced012e397c02c8de7014e366c2008e590b2a00bc355825f03ea398c3f3805280b3015c01380010056326464e93390252016469780950a6a0ff44d78e590842398a04bc057004e00040158c99193a0fec1fb8d2f24ea016630c86ab27661d543ad805f0c99008e6cd80570056019c02c8dbf012e397c04d8de70046029e1098d2e8047012c01183cd080239642ca8391164d026e02b80270056326464e817b25664ce409491a11abe34bc00c80c10b2e16dc88289ae812f019c6cd805700560fec697927500ae00ac1fd8d2f07ee009c00086ab1932327495993b31abe1d5487d80c080b3019c01380570c320004355802b0b860abc33f83c100b24ad479381a880b3000402b80270b860abc355802b07f63eac2288d2f1abe3e1c0604057804e00040158e6700b2398c02b812f012e06ac07980270002025c0d5809a812f04bc0158001004e399c02c8e6300ae025c67681e7014e03ce76e8408814f079c04dc6b104bd025e0158001004e399c02c8e6300ae34bc2c1801f013636fc04b8e5f0d2e3d5a04bc0591cc6026c6df85b1005600040138e6700ae34bc00f83cd193232740538d5f012e108c0558e590f760f941f8879d1db604dc6f340a78002009c0158e6700b2398c02b8d2f21be364204dc02b0002009c02c8e63025e0f3402340578b060f347968de702e6184c02b8d9b013606ac71e8edd1cd639641a180f319da4b5c6df85b1014d03ce0df81d11b7e38ec1558e528137015c6cd803b1e5a379c2c1809b19da4b5c0f38dbf1dba))) (q (q (ReplayFast.packedGroup 6 0x3042b48b7b0dfa01341a4834d0162116c68980d10a5226142ae8e6b1bf61aac1058e2e81a315e4060856916f61bf42ba8019040e194c7358dfb04323a32058c0d1016206640268575069615c433f900081a302c40cc816501a102c62b48b7b0aea192c2bc80c10dfa003400c9345040e39946fb8217016234f20cccb7b018201341a681a1123a07ac0cc898112fa25d44b886d9157625bc1558869215e195c0fd42ab96f606840cc8981018225f44ba86d903d625c42bc85690dfa15d43258fbf12f106660cc88ea845b03043f2899883332dec498819902f207ac48e822d010a1b64266804d219e1c3c42f89651ee642ac721899c845b066448e8179099a0aac026834d045a344c85784370a9e217c7b990ab084e1f9448e82ab099a344c21b854f10c621b49f3845915760dd44b3445986ea258a213c91d16f6003400d8019002626a48bf8abb132508b60cc8179009a195c33b87e503f707ac48e80c116f615e42b486fd009a0d2473d81fb1d06308422c92be83f70d240608b7b0af215a437e8e7b03d615d41e886531d1906660fd85750ae2066433f865701822dec2b481eb0c9624740bc85790dfa01341a480b5045a1dec4cb894d1cf63a341e88e83084e3aea159c2b31e7d08b612784cd219e21ac432881b112220cc79f8f2712c907ee0cc8657123a05e426681eb16f626cc4cd92650892093c4358865103622449ea86a320a6255c2e589911b1a250c16b8334833324740bc84cd05562dec6898199086e153c42f886b1ee6206c11689b31b0226dc0fd8dd7106625aa150c0e1129d08b60608b7b123a0aac0bc856903d615d432585790dfa02140cc81fb099a344c21b854f10be3dcc36c8e8d045a265c79e8f63133908b6319892483d7030449588eb034207ac12488fa83d7013415084551a2644ec35386ab06920d3429b855d16f603042bc85690dfa00341168e211c4e3874708838f1c0a26346b083b503d6061a150c5750ad22dec32682a085572dec28d851f134d0a8606081a116f601342b8856905421dec89d84510c060aac3c389b5154225f2155cb6105550a8606081a116f615e42b486fd16c22b12116c0c116f615e42b486fd054238ba0d0c91d0aea15a45bd81a10c9a185400680190ed602c4116476b8aea15a45bd864d0af2030437e804d069215c4009913b08a2180c3b58e8d1cf23a143bd8787134a263c23e83951af233d407690e28f0f2dec2e8898c8ef72dec06089a113611dae31a89248e431c94714422da68a15d400c8d3f1cce085c1038df8834318542bc80c10ad22dec37e804d001a15d400c876b08b2081c0d080b10ca61c840658999010a096c36c818704591dae0d0890102f2021486a89068e430d2469c41a1809a11540d0816303f518565bd893082f3030449540d1809a15e41a585692002185476440c181821c840268be112390306390876b0182013426780d102f21d1447d90cf10be21847b98f5d0f06195c68984551fee241a0bcc9390e422c6c02640d18e4201341a480d11f4624c2068c48d02f2003400987210ef6022c3b58349120224c4483808506a233bc06889e311c91dee026834911691dae0bc88d88e4315d42b4872116f619323a5c53717011c862ba8019040e03042c4c2610d0d0a8635b86ab1a2503060608f510b1203045bd8f5105423a9429b825f0e2f01341a4834b1d561aac71f42a1869200341a685750ad216240c382a10ca6193429b86b7080d16260b18588818300342ba801901821c5c05887348e2f3d4438b40c196f601342ba834b003215a400986530c9a46cc06087308e2f058c38b458984b616220bcc16116f605a439080ed05f20d24026834d0aea15a40bc85370e832e0420384550c9905e639085750ad2194c15081790e950a862ba8019040e05fa0bcc5690aea194c006818722ae11b40068569030e17f439085750032081c065817905411cd610380ca854313a478d82a08d0f1a1c8b38dcf043238aa390c00d00321c840b0871701611cc6026899508aa0682390d1791d491c5e026858908aa1d2a38ac8eb04962492389c3c31e3903be94480ef0a6611cc2a3875b1e12053a387c4cd1d1e4822376c0e701da14dc8c1914b0e351b963798e81053118463ad85471f5e461214fc17102ea0a7a1c3c53918fa0e1c75644b985a6130c28d855110d6206c42f8ff301fe2e6c19a81b720e90f1e261851b0c210dfe431886d10c23d7442f8f73233907e62188433078e12e41be8f91074904be75c941d0166195c6419422825b0a64981904a81b7180409640939392095c1bf812e80a31d14264846f05923fe40fc80931f72430c02885b501b603740a39397175d062e724818a8da3220481b43a585ee0e92358c6cf0ec63fa2356d2ab1d46107a34ad0ab27f223243678fc1209a22ea348c153075714e43aa83ab04e20b8c3788c7b27223ab2265c371087e132c07e888725311a36112820f1bc237943928dd28d0f459c10582251bf11a0684186811b4e08646c44681842208ac6fc46758d161a3473e4671860230aa335c229042e3622334ce191ada11f47124665845e38aa247c285091d08b66d48e8d045a35022cdc51f0e8a0e6c3b242cd859a166a223c2eb1492111c53b463b9aa6352a075c43701d518ae1a4804d084e101230ac97b03f63d7a309c0d901f234aa2c9c593150d) (ReplayFast.packedGroup 6 0x297c4f680b7150d03a607a80e900391f961e086450c951f8e72c8e5f1a5e36e467647e19a6e089468d445780961fac22b4767996632c428b408d89460232376c5b70dd91c8e3aa87228d2f1f843b386970d3642223f0c8bd118221b440d87290d3a0cda3eec31320a11f561388c7689273b6442f87db10822f9c2498e728c43151c310913c86eb0bf41ba47c5810a28c41a88a3287ef15a45c143e787ee0f9a3dec7c10f7a0e7a3e0ca39089228ea3dec7bd0f8250740ea8b948f831edc51d47bd94ee2e4ca0e87b79472110c51a479d90d2145483846ef8a463cd22fcc7550619157e2af84b28afb32642b0cc17044631ba298c4a308ee1e721e1c56d078617e226dc5a302ee0534775928b209215f478644959eb225ca1e4c4db0dea158414a82990c02123a15acb8b1d2d084e3778531199e2cb2039c7bb14ee01cc3de41f38626084a050c17d02ee03b417c829080e705a44e6852d12462a0c490891f147613842a1848d1e8e021454084c90e8a05944f380fd00a228a4388827105c6044403980d901ea028416989ff0bee045c50a801d155a29941e4824904c20c4c0f98c590d9e19fc28b40a18e8a0c4c24a40739476247c49189cd091a02147a38a8113ce0144514852d00e6053a028c0fd0e8a132416490f11ff2372c02887cd0f6d01ce4e689e701fa3d1c5408745124228ec270871104e20b8c14886e5142a2ab4532931704e20a4401d81110a86045c302801d22b60984056809f01423acc189807321ba14bc09b82b48f7f05a44e647bd8f7628ec5418a7f14ee05940b489e7139a230c3eb93f9271227fc36787cd179a03641248b65107e28a234acbd50d2a02123ddc16b14ed1ee618b8f8e87c71e5c7db8cad07c6187c2cf850a8f6f06dc09347b5900a48fa3d8c26701b242723d7c14f01b2488c27a87ce8f573edc3cb859f224a014c3fd469182a21a423cec6030e621cf23cdcab5178a2e345e088c315ed0826628879b04160824618479b98b20844616479384e20a4a3c4ca9716460b4459f43118622169c98b828f18f91e1e19e8d308f0333b466f821719910c463b985a3030e00fc98f831086d338e43928e60831f063c1b48223044a34cc69e847d19f90da61b4822f1899115622a87810432254c7058dfc8f0337346e287251b91063e6b5818f044e35d472b847d1cc91bb6312850a801b003437641f9801a07e2284c00d0a111dee0069262874b00341d241b5801a06d2052c00d01491db600692688133003404c476b801a3d823a8c00d11551d2e0068ebc802f003400b43d5801a0f521f2c00d07c91d060068bfc8e6300347de43cb801a0f2a397c00d161903de00680f68e4300346aa4717801a1ffa083c00d020d192600686488e2b003445c46d1801a2b32353c00d0f011a7e00689028cff00345c7464b801a506231bc00d12d1067e006819e8c5700348bb4623801a4e0a30ac00d1119181600688668c0700343b645f9801a44122eac00d0bf11626006916e8aff0034441457d801a1d422bcc00d20dd15de0068f908aeb00347a14571801a3d222b4c00d1fd50eee00683ba8a5f0034311450b801a15fa00ec00d003911661058dd888ab388c3908e0083f715ac9c241c99d02439a0e3c1c90baa174c5dd40c9838e03220e4cbb917b9071e0fd822b045e341a0e2c1c508aa071c0e48cea88ab33546c944278caa05fa1cfc94714710dd6274873c869b12bc25a8f0c8697317c82e8c22869337ec6b4847d1bd90aae09e873a8543074c98b422d801a225c32685770c323d8203cc0791b36342c1178da680f301e411582291a7d07ee6d082291a6d07ae51486370c6a2dc20d9cc35186e145a0d0c1b30e5e06842218a5683431cbc52941998eb64cea0bcc14901a305ec0bb922481831d5499d40b1902a3f044088f731db2415459790328117133c030cf9509e6372a026c50b248900ae006817b23bd006e08284c30da100663a68132802703fc168839e801b2dec49880b122b224740bc800d002602c4904885f1ee642ac9a784a90af215f42b48939203a3e9a009c01b01620d24944915902d900360588349251202c48ac801901624d3c05880c1069200342b885690026136404584470c0611b473e8e7719e20e544804019803605e4058915901a21c540d08d1300321d2c31681eb005626044bb8d1d12f100ae00d80b1269e12a48ac915d009a00ac0d0879500c206620f5c01b01624d3c254915922ba013401581a10f2a13640308990803315d400c83fb040e16220d0c04d01a202c4297834d0aea15a4326862a83330344058934f09b24564297915d02f2250c4c889ad0d3e26ca030c17900c2482448e406182f2217c7b990ab12710136058852f009a006c8ae915902da304c068934f09560d342ba834b0ae210d4030815e81a30134058852f069646cc398834901a21c5c1a6845518b645648ae801b0056358448686048037006c05891591239006e0bc80b106924a240b1801b01c224ea00dc0b1269e058c0cc886310da05e41a4800d0036006400991650d9e3a6c0d0919f128906860708178833306649048178833305e4006801b0032004c0b182a081a302c40268349069a15d42b4852f0e8102c65bd8931016203440cc85750ad22dec3268985045a030449581990a961b640418165129503460cc804d08b62e72058c1990af2)) (q (ReplayFast.packedGroup 6 0x1ab2058c6fb284501be03780390a5a20740b280050a9602c40d68a5d13d6293c04180fd09a62a145f08bd714d228b41b8817382e613ec27c82bc835b01bc296881d02ca00142a581ad13ba290c04189e3149906b60d681f3a6b602120d6c1ad007201bc058852d103a00140f9821317be4fe43678fb2842714b440e800508f648c40b2877d0a8639b46558329101a1d5463d41f38a5a2074002847b246206b401c806f016205943be832913be27a41a882d71c820b7c1938e6c835b278c03741738a7e1c242509196816314b440e816502d214fc002854b13a207744e189b917c213848488213138e26fc04283710e120414120919680df00e40b28169000a152c03789d103ba23540d6406f807202c40b4852d103a02440b2800513d6277c4ee89d500de1b5c9ad836522520212058c1f302e600e4002854b0162280c4fb88e1010628040d6c4e10af102c607e80390a5a207400282d3035a508c82a84f509fe1404128833519f2204c40a80b1082620dc7e080d90ee2053c5278a4301520f3c3cb41ad85a63b6440881ac83e705a4296881d0072001422d8be1112607cc048808504f228045428bdf2462077c67742798fae291c4fb41f388b6224c0b4852d103a024401c8165000a27ac4ef89dd010a275491893c482e705940b9803902ca13840f9852d103a27e407e82d304a20cd440a8fc10ee229120f9cb03129215e20b9ca6713c21f5c4fc40518e22123417180850e760c5439f403983e62f843a2816502d2001401c8a0d13be271430b8a52807305940f98be1019a14b440e871f007213843a28169000a150c0b988cb13c2271c484890b091a021413c835100a235947368cab14460adc5cf8dc1047a37b20b9c9bd13ae23a4473848d010a0144503909105c627bc048914f02e509e61b3914d029d07ce3a2852d103a05940b480050a9607740f987010d2a0b5c4eb89df13ba232c9b789e108c602120f9c0050e8a285c0f98a5a841f3fdc52d420394ce0e244f4417982ca27a201cc16502d229345f0803913b905ce1698cea80731d144e18a4501fa2ab4505400582ca11840028893010900160b9827902d600e40028a4122a228f43418a3f0e8a1b648728a1d05be11ec13883a718f61d742328f54807305940bc91510d06080c5428745062605cc84c8a2b02e645444f480fd0d062a143a289270a52118413883a7142e0c3c556875f0072299a101c17902e61a0c16b870102ca080c79c8eb713d5080e18989eb2682230a0bcc165000a1a0c544831302e6454454382d7126a0ca4294846113da03f4808833710223b6450d83a724b631ec535875f007105ce0b491510d0600140b5817302f2274a0f1d369010905e64e889cf03c627ea0b9c16913810136628804d04160864633404d98b2083c64740398782192c3f2869f0b521a02002c1650406001490c91510d0605cc1228039142e2a1453389e906263c9c1bb8a2a807305cc7e584a90a52128c2a180390eb61e3c35593b30d0100e60b98fcb04f212a42538461112614a440e81771dce074c0f480390a2a1d5c026874b0d56172201cc4610a5220744498fcb000a09e42a184a909463b9c869803902e6079410182d70f1e1aac54d417388c23f2c13c8529103a224c25191510d06150c14b93b302f205cc2d18ef682e71a0c8a885291f9611844498279103a0a5c251854309524ecc0bc840702e618da203c4a302fb0a1430841798d064544230889302e63f2c13c84a30a86489435f876882e705f42b581770af605e40b942978a2a1d5c6a486450dfa188c0be817702f20a5a101c0051f96138c90c868313a205940c4c9b9019a2eb41898d5e800b00147e584a922a23d3c51e4005800a3f2c271816b13810016002816b01af05944ed400582d63f2c25584a9094e11844498529103a48648a886831e4e28740028189040602b406b4203a12e080c6708041029d080e28a83eb084e1e3a0c4c00508c214a44498fcb24323c9c50e84ab0952129c8a8868321a6035c20484070a2a1e3c35591a12449035e057814901ae05f42b5857b02e71bf414b40d78e060b4407e8151019a2a4ca1187d91f82201c86882a30472019c133818901ae034e032801c800b1184294881d112605447e5827924323c9c50e82d10956129c25183cd0a8605dc77390d322ea16f405781490c76074c97291d703ca079c0668a93141201946ae8ccb1a96356c6a28d591a860074010839702e6080c02583430b0e0d5406980048c7705dc0a886bf0d821b1479681ed03b20334549863b14111afe3228f0d0c471cbc311878b0d8516f6203851523424b7c187436b829235ea13ccfcb09ae137c251816b0a5211842a1825d06d6425c13c803924490dae0b5825d08c20dac98f93190d890dae341816b04ba0dac6b0439d8b7a0e7213ccedd081209e493e422184e214442a1830f101a3bca10ec21d185a30e41128c30843b088410e822b18cd0886647822118b115766228c470ec6310a205c5130a221d9c4218c8c874f150c205809f0072128c7e5436b8a86027c23085292342157401e87e7007205940668149040e15cc2b2915108e61bf41b5817b08f20074258856d1e5a4ce435f8dff074e4c649bb900f01bd102e8d0852908c2102c0948fcb09be135c84b47eb99da33dc3b18cf48fd315dc36647e7a34221cc2568c5a816f) (q (ReplayFast.packedGroup 6 0x321c64a8c79191a301c62183d70e4a06f459a400380060a0c1478289095a128c00f8137076e0f4c00f84a3095a000c144828f050604dc1db81e7095e1cf4007809b00b208bc10d8c87192a31e46468c5107ae1c942078b35037a310a02cc00305120a3c141801f026e016464780e501aa103c62841378b3a0902072c003051231fc1418c75188a0a7425784b1057e0a3c25684a3076e1cf446d8cb103ce1194592409b80060a3c28985070ef2007c02c82830512003c25784b1182a301c6018c051816304406a876318a2103c15f8bfb053a07ac5b8907b07a22e1c60687250d72303a00fc0590006007c23080e3180e009e608822517fd007e25784a300060a2414780270e7a12b41d883b700b200546288283001e06140eb801f01c6026c23a40e381c62b9462c40e3844608bc633402780b20054628800f095a128c98183b3004e046202cc1490007144c001828505d2016418740d58432085c608409b84761722013c6b32519000e013800305d201646288c6d04163252013c2e900b2314425684a325ca0edc1e98c99043232fa001c2e900b2003c1c280270696308c62f899f005a207c41287ef0f8e308c628803b009a446c98f8c1d03560394071800301aa315413e8c57027e4c0c0eb8c65188216c411e8192804f026c013855881370ba402c820b18a1016600793ac8053301c3b18c14801f141c014814f001e0fec02c931903d20462046c08d191e316409b8c930d1e273202cc00f07f600ec014845f02ee11e425684a3076e026c026809f00b2007204dc513095e141c25193cd03ce1de4132809b19320cfc2398cbf190232dc66286070e4a1d8c5ec40298a22141c01481490819046665f8c99044a31ba02cc37b263900a61418289051e003c0bb8477095a128c2d183fb08c200a41db85d50482187c01ac01518a100a6257828f0512118478a800f07f603b4141803f08ba117c1e6838502ee11e401a805901020f4c00e8095002a31448ed8761003e046462f8c6d18ae3154632859100521b1c3928355113e1b7a08cc223190e32542c88ede803f12bc25882bf182a30146018bfb0e32303a00ac015180e082c5ff4015842e083462c400f895a128c1d993030761001e003800f0ca247047db400f83820cf40e08007096a058c0b5812900121aac8fa91a104b6007c35b861f1e424acc0d081671fde00040d285bd281e0ed40078c7d07863eda007c00f002a046435586b708623c840d88f1f0ca60e0c2cf841b0532138c275871d0296080c87f8c850a2e306c1148bf68b7b06849d441a5838212d40038129001e096c8c881b1034a3e4a25ac33f038306840e08539096a155e0a7828f1f6d13e61118d7e838313e4003861f0ca6168c2cf81c1068113e6177801f096b06846bd401f800e187c2d183110ca5001e0d08d63000e06843c340078342001c00f85390eea1d4c93b85a30622096c327401f800e000410b865104b619ac76e84611ece12d2003c33d0b3e000410b833f09f219ac1e9831108c2061c14281b1000e069400f44f9867a0684000833f09f20a1493b44f9842e49dc1e9828f03a6007e27c8d671baa33746e8826d0f86007a286cc3d187e145a271c425085608a46c98da90e4a36920e0c301052506860d0833f267206842ab8d60834306840e086510a7232b43ba85130a1e052426d829883834ce4271850d03824c7c12d857b829a186c30e857b19323274775457b8af6008c6288579841631ba286c1a118d1138e0d08fb6896b0d2404241a1896a068499c85390ede138c28690f300763582286d0b51855138e85a8208884f397c1f1c3e31dd6318c1058c4e87c731441058c60834312d43b785390b3e41e40b5833d1d1615e421383e3034200ec64284e28343109c0d085170a1a32622bcc4b50c7a475c2a2c33d0bf114366288211187906862a2850d0a8606846528c8b0366084462744b58b3e194c25a91ed08e6186c30e861f0ca215e498f825b23fa008a2bdcc53041631c22bcc473185e008a25ac61b0c3a187c32885790046129425a8c2f0e7e17f498c4579894612bc64c8c510e7e082c10886b50bfa4c7c616456b80be3c02298c249049628ea13fc27f13d514a61ca8a6f004a3f2227ccdbb042e36b2271d11b21e6124c7828c9e896f321411a4493886e068475a844688f734644fe44698622476a232cc7f037a3112069c4b1095a11e406943cf894e12ac032410f879e043a053c0a708ca08641158d8488cb37bc1088da088c3168c87344278ca21874769859f0c9d104e75887910caa12bc5f444078a5604f487e43d5843234fa1e7c3cf043208446ce43cf9b0608ac6f443c3850e42121d3ce130cca34821c4c6b90d66087a009c0ff066a427c408881510323fcc4368fc11f3a0a8c39690cf0b0a004a1bbc335102220647b98f9d24423db20d4c70d0a5a138485f86490e7d04261cd8108814b41c428a8677096e10b40d480a486cf0efc21d80bd0926056424b849d12650a9e28e82a686cb30ec836433788d219fa18ac57b0fd105ce0828172857b1d6431042b78aca0f0a0e4c4690a6106e614481c8818706e4061429782f61bb2078c2f501e1027601d809c84f3030481c4231829a22620fbc313046100be0fb802e806b07bc01a40a5814a1db2128c4b507a909062348db284270d4441a884b224613120d6c0bd0cce) (ReplayFast.packedGroup 6 0x23e4013801f00b30b5c9f2883c80532374014802b82c623e2014c8dd0cb2237449b8029125e009c474802b009f4d84478402b803e09240454029926e007c189839311d1009e0b088d6803f246c014891b004e24a400f8f47125d007e01589231236007c47c816911ae03f40fb4049817a23a2015c0271252246c00f88f90a5a23441a1800500de05a45f0881d02ca241449b88d7121623fc46e81a901fa0bfc17b88e2804f246c0138923000a0594482808311b9009e0158703004e23c2015c91b003e23e4015892f0092235c16b834312be021426a8471068a224c0b288dd0a8203f40419235120a174422e88fe809305a448d402b923600ac48d801f11f2012449b806f124614fc01388f10e0611c41a280ff09aa12844648f5b11d1012601388f1003e23e448d8169231e235c26a86cf0e060d0c23883450df202145e988a5114e21542f184ed08fd009e01380439e4e24da013c91b004e00ae0b488d6804f246c00f88f900de248c013802982ca2372013c2551185007e0b5891a801f156400f800f07a6168c0bb8513095a12bc283814f00764b9415080290b9211d41878285004d00a62898f2d20f20c340568058804f007c23980211dce181a00fc00f095e0a0c23081d303d20a3c28984ad0a0e0c3c23a85c90d561dd48ed400f801e0a0c23980211dce003c1428606801f003c63a8507004e323c0158c51029e103c6228029008631fc14e817508e600847738ca906860a3c02485910d8e09ac401879f0fe21e9c00f860f1e26307a014c4770b6616c465d8cb10b3a0a5a00fcc45009e008425784a3032e065412181ab08ca32ec0dc80631961003e013800f081e00ac628400f801e034c25784b100860afc288850708e600847738027081a144c0328081011a0a3c14e8779003e08bc6438bef07ae2dac5b88395026e102a00fc47300423b9c605802916e20d445b7400f81a612bc2588043057e1444283847300423b9c013840d0a26128c0f3828f0ef24c0c04681b9001e01241178763003d034e01382e8811b30141178c78810331cc1178c0280cb310c1178bfa80b301740694027807605dc2898479095a12c4187830b004e103c04f8565003a070c02e80648087079419f825c804f144c8eb830e8043008401381e50085008600180211db9010e76e80028043000c2399133095a128c010802703d2079c1dc845f04c100ae06a8c8f0436301a013c119000611cc1b6857c804300843b08473000611dc257802b01c6005401391db1ef22d8c1808340804f000c01580e3002a068425881010042010c23991330b5205dc23b84790946009c1fa809f003a17cc04080590bfe0a5c427808d0ec6319c6138bf115da047c4e640e3800600843b084730b5211dc25684af09460ea40e181e90cda44fc00086fd01c500ae001802108e616a425684a3051e0a0c01583a9026e070c336800101c701243b18cbe809330541178cbc8057000c024804302ee11e400a802b03fa020400e809f0af900ae00181a1095e12c40248283057e0a3c01085ff0056213c2ae80e30c6a1d8c09c8a2881c703946334049804211cc0019133095a128c0e981d903ae19b41dc83f3004e038c147802918210086010804900b3000c239929f051616a423b828f1dba00ac14285ff03d2005414b808d027e0164633413f844a0392024c0210006010c239913302ee0a3c0d240218006008402481ed1db901260018043004211cc89981771dba0a240c9402781c6009c024402b895a11cc251800307523b7400a85ef08e90086015827100560a0c258800308e606c494f8ec1074611dc89985a9070a05dc28984af1dba06ac78a81d90bfe17542f781e90c1e14240d08021002a11d41808297011a2bb41a0832b174900562398c51009a0db400a402188e6308c6368c4117da04fc0b8804b004201dc5688aa912822b043d686db0da621640c68a9c8343068462b41b180560a0c001804308e644cc0bb81a583263b720d0cc7908e608940d8836d18fd064e23c85070946053c8c183f50be6007204dd371147d00ae04d82450006010c239913302ee11e425784a31dba00ac02680e301ca089463c8c73180e0fd404f8c89003a1a6c08b85f30bfe0764514829d188500ae001829501b212bc76e8f1501360914021847322660d3c0bb8479095a12c4251836d07e6005462884750bde0ee42f981d7003a00ac15f8eb9034a06c40d08193053a31cc1118c02836331e41118c04834b2fec1118c4283433b944a8801e832728a412a8085144628740b58f75144d03960018edd048a010c23991330b5205dc23b8479095e128c63f8c75009a038c60883f5013e007408b85f30bfe076414b8c4515da21fa04dc0030a2611cc25684af0962141c25180e51dba3c540c983a9026e074c3bc8c7f18ea236c15f809b1889064e00180e51dba06ac1c2847318da315c62a8c670d8e0db400a8c5108ea16ac2f78c650e4a16142ef82c10dbd03960728c7918ae000c2d4822f026e070c3368c0481cb144c283862d0ef2000c2d484af09623b7478a8059026e070c0e9866d057e007c1178c98803f30546018c0f003e2fea04dc29d170d01660018edd0c5a010c23991330b5205dc23b8479095e128c02680e317fe0fd404f8c61003a045c2f985ff03b20a5c6c5868518d5007e14e8725170d003e25784a30e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2de0b280050a960054134806f016d035610c8dfb1bea1c9406a410d9cde08646f540f7a7ba0c2a075cc99187a08ac65f40e5947a0c4c54240e3829a42ca06ac2190ec60d245ec40d39bb608446c9408f9c9608bc691408d8452305a040c009030d00de1ca887d0f6600da026c425009208646fa40499536010e74687251d0900be0b5802f00860982023c01505a60b244f8403183ea0d62017c52d009200bc0cc84e10ab600c402382570ed2087c2a386e90de616245b48b9f07d23362023c4e1005e1c34023828b0e7d011e01785a703321c84399803109c2156c02480430a8e1bd437482bd0a16180c7a685b70b76486c2f385151dce0134023843508ce4c64206404d805e06642d386e9009200c415e8603262e032a018c049005e11dc02980310b320a5c0264031805e1c34270873f0516014c02487690062475c10f4065865e0052031c01501fa03fc4ec404989c21c3494e802f00861bc4116403390821072017d01b05ee00ba018c6250c321da2017c031005e1cdc021875b204244f4781813b043e4c9c3b44031a0361cdc0218032805f406c39b8199008617d4300872106721c3402187370bea17ac0cc86d10e421dac1e584e1231e3abc78780cb00861cdc0cc86d10c02406c2fa87210676098c2f5876b09c2463c7578f0f0e1a151c1e58769006200ec010802f1b3e08c2021c75b26761c3412b86730cde15dc18a85710e6d00e636786d903c5005602489c1002a274402189d30056272c01c89cd241a26f432f831304c218d4707856b1c1901262e38049139e058c2d640498086274c03280630091019602189d3002a27444de81631372092c12389cd13760bec8b881530d9e271431c859a80c7058c4dc801513a20cf40a989c5000e2c02024c01513a2385418b8063137d010e02186590091010e0248065139e01242a3875b058626fc021801513a2147c38792090d9e1b64430886b010a20dc40d93a92852459409a862f015227141a783bd20b101264dc89bd009209244e0816b011a272a024c049010227040b589cb010227044dc808d9ea203844e74081865205b41948261002a274490c8188809301244e0831b1c29012600a89d10626384a00ac015138226f412485390006274c3a788d520723c447c6826118de05f473a40158006472c4e94003809226e429c80031382005498d8153000d005600185c71381000e02489b90102273c0708049139607740378003002a2732040c32900923d1c0b640498092152465183ae8093058c4e08043063e26fc4de8249009246b44e7406582c62702024d3e5173100564e389cb0a5a235400a89d30e9e1ddc0478eaf0c82270c834856906e23f844e38165064226e44df8bad055a45a200ac9c71396010c32e89b91e8e273c53088cd1e822eb420f4003939601bc2a183290782114c0c884ad21423b2402490df04c2270c1048015000501264e584530a860f04021877d032212b48508755087a14b4194838503963cb463d404382ca272a015c02b00860c4c02480651eca04243678fe5010a3ddc0a98a2080cb27649208b3d09860de44f440639eee0de2024c04905da13a41cd810d01da123458e808506260784096404f89d20bb438886e5021a2c7413887d5055e075c97b4049967a0e6c4f4883902a61b3c0898a5a80872ac4015c02b02c226fc9208b3d09860de44e7402b8f4a058459e89ce80531484295874125463e643bb83bd0d9e18b40a784c5015242c2013c6250d79007e00f802b126e009c0148343008624a424680850a36130c74b908f10c223c42f18a751071010e01380e1003d00ae013801f00560384494402b803e009c01488d106860d1c015892f0a3e054c2bf890512460a9c3198449211900ae9638029805224dc015892f0086472c47c4043804e0544558801e805700ac4788029126e007c01388d7099e05442a5853b08e20d14867885f10aa24a47a8816c8057010c014c8d711d200a44858027003e13bc47884cf11a21e8488a86e31922248c49488cd0e221e0c32b802b284a217c74b90cf010a03dc497402b9246007c1a18347016640643bf88ff120a111428e8acf10c220dc1ec862d0c721e5c4974029804e012400f8027099623fca12802701fa007c26788d10f9a217c5678e970aaa24140758084804f2374013802b125e013c49b8745003e00a4485850310be3dcc95588e8809f2374013802b125e00a448588dd003e0d141a3850310be40c402789230886105c20c8657016612f2027c02b125e007c28188610bc6217c8188029121623741a18345068e013c0598e7308324aa4482843711fe14dc03186cf12e60214798835b06461822031c01f068634042448929216e0212027c02b125e007c281885f11ba007c29d8471068a1964809892910aa23c2015c0291216007c1a283470056248c221806311ae133c2aa885f2062105c33088e8805700ac4689038805700ac494804f226e0212027c755003e14e41a18e9710c2178c1a98972805700ac47c801f00c6235c49b88dd26b6021474b8b8b009d018e0b088dc8057058c46e402991ba00a44948063126e00ac013801f0a760d0c23883450eb601944978503216e217c042885508e614cc21e83ad11e1019613c892301021c0c0324081803e23a4127801300cb0b0c478401385ae1334009406391d200a449488dd02c6) (ReplayFast.packedGroup 6 0x17f405f931918d102fe06580bf0311032e0d185f10bfa1ae41c480cb030e00fc1808294817f06ec2f885fd0d5e032c05f821e8377068c19e86c0834717ec2f285f10bfa07040c483410d72068c03c9303030e3b7401f83c9081206ec69c89f6837701e476e803f08121f8c0428d710b8a06ec686822f1b85070638890271e89062603c85f10bfa061c01f83c903823b740c441c18bfa09720dec1b91bf208bc68a41b9842e0f52021ccf51cf23a1469f8dc3008600da0d8c1d11d0906a61e68528834b06947438e850d1e389a0d2c6931c561a2c34c8e2c804f009c06541a18c1615d20cbc61f0c99065635b8892825f04bc1d341939c3a088c69a418f83d23dba0c6c455031a1a3422c8368831b254c112820b1bed06260c7808482fb27f40a989d482eb482c36c922a822b1da410f809f043a30cc08a41718b1e2f8a01bc587006d04e60f8825c826f174426888ac825f04bc11382231ccd04be69f82251a5d04560a6887281af151c9d94037872a16c401b85de816f0a1c185409581062832033c06d0ec228e450e80b71466019c51e811524122184431883710da3f0404a80850a6604e400a814f1d3640fc86888a901521d8c9ce84d91461025650e91bd02720052033ca330a3e287402f88f7091a15fc042801501fe025406b8a311a02019c37486f327ba407489e40d780be23dc2bf8015143a2aec0e786cf139227ca033c05f11ee15fc00a870d1466340427285fb0f3a3de437486f324ce28d4162901d08761dac74980671d7d02de29b876100be02dc32c8323147a04543e4814e816f28e402f88f713b605b4070846a812b017c38680d9228e28c4680828d1ef101b651c806d147a123404284c300be287447b90cf10be3b6404a857f02c228ec4ed85cf06bd02560368a3d00be19640b6406d80be1d6c51c8a1d0a8e4824431886d027200540b68e9b237a0c8c367808514e211cc2999429095212ac6878fa680d718642b4405f80be02142468a3d027202da02fc05f1472130c28d8a4100d6287484789db02c2017c51c84c3148201ac50e80b7235a490451f406b80be01ac05b87a502d901ae076804f0275017e0ba806d02ea02545f08a3b09c2017c50e8165025d017e06b808502ea02545f08a3b00be28cc319852514821d140b289db02d201ac3678765026e22da06bc48d02e9025651a8a41235a28fc3a280d71411017e002805f146a05f48d6817080bf114c0b480b726ba28fc002817502ca276c51d8169002a03f42968a4100be02cc04a815880bf13843b0800502fa28d447b85af1d9212ec256805f07c904be0b4801513b629043a28fb9218613ec0598189025e3b24518836f09a60d720c4c9db14823ee427f84f521e222dc42588350f9a05a400a80fd0a5a1d1451986330eca1b3c5388085099206241f087d10901062604284c9069e11f43e282bb024505f60be8a41147619742088a3f0e8a28e43db851f0aa60f6c94b885f082a40c47b9925082fb290451f874502ca276c0d68a0882eb05a405b41138a6e402204ac7df119e43d2035c06b016e0b8c1388295141203643d289db02261c44520801501fa28fc29184c90e8a02dc0d68a35012a43a409185830f9a28e44188be114750256272873a80d702dc035806da35a28fa035c0b705c61c4447b827116ca045c07488f716ca02dc17187930e2229043d289db01b2061478a8a3102ea06ac14d871f002a23d400f809500d628e427083a5066e081463d406b8a461d147a982b90cb6160c0a282db00da01ac4054175802a132405b8a41093e03f44ed91ad147e3f740b28a3881af29040d680d6816f05c40ba8a41147e005451e80b7147604fc2a582691d5e28c42e884d50bc2021407c8db5275105d651f8a3d1482059459e8a3882e328f409c8112827f28ec022813f148205c450e8703002a0b4407f874f0a7228e47ef80850a3610bc5188175029e02a474b907510c2218c033883710da3f0481f8e9b15e2172c367847d0ef218b4547843707f60f74519417594721d3c7ef8085002a0b4407f84d501b2479a0b8c97f027f01143be8113822607ca05bc01513b6290438f80b7222a28e2089ca41235a28f43808015099214fc237813f13b605b408980fd016e28cc51d8a0923c63d6c28088c9119a2ab42508f41146a0dbc9dd8158827f46b451e80150a72059451c851b26c2287468f86cf1f6104ee51e813982c205a44ed80e1147104de4188a08822b28fc3098a38808b28fc51c8045010a2ea451c8a3f147604dc3678045010a147c26681711d2d011651c804502c203844ed40458a6604dc3678a3b147228fc28f84cd11ee005407c8139143a3c9c52082e702da28c42a8811520263cc4022885f04e602cc3bd81d5224e28d209cc51f0e060b442a690b914623cc40ea4137826e02147f28138826f04dc6638cc5147628e451f851f099a04ec06c8171027e153a0b8c86110c60dfc2f1886d148211fc793834f143a1c0c74d90410a321cac393801513e628c41628422827f28ec51c87b7073e1ef40ea8eb921be09846fd8e2f041639aa09dca391f024d7c3db81d514820f0429b90e0827304dc00a84d501f214cc51d8a3f14723b8c248839f14620d3c2739254826f28fc36c8085275203e42998ee317660e7c44e896d08d904b6296814e8227276c5238a3c812f05347758f0d012d)) (q (ReplayFast.packedGroup 6 0x100c086933907de168c19d817704a2079c29781e30982182a0f3c28506060aaa0f1c10d02d605dc2d18035000e100c128913f062e4ce40dc831b0a5e225c01481d683bb054c57d8ae724822bf20ebca51149e29249208a1e837335f41428fb0809b0cf408640378e4a013201ac10d067a05ac09782ef021a0c6418b80370636064c0b393a90a6e0054042814f006a036414791710372054c43889eb0db227a20dcca7b14fa289c2108a788327001c097411f834a1eea086d27b021a063c01b830923b6064c000410d82ee07a40ee810d023e027c29b82ef040e06e41a0411f85de0d040a4816703ce27340008adf03ae2a6c10c811f1af104360f4803b021907760f481e300760774086cb29021907a699c830d0bf21d7c77e41e3a5ca34441a041dd821a05dc04f8f2d0a6e081c0d281b98aca15b42b9800f190a1d420d4c6030e620dd2028d0a702a6260c5484037806e001c29a8556806f04bc1888183030a07a40f3800100a24c6c3b98cd1051e00da028c31104b6063c003853500a20cf4184418f83520a14141819506024ea40a785372266064c0c741a9800e0a0c404418f9cd639647708d768157168c8ed861f04b6312202dc27d0156016c13e828504be1ce435a80be81570a1413e818f00b70d041808d6280970cf407b403783ca074c12d81ab006e080410b81b90f0202ac02d8d0d1a4633fc003804b023e06a2067c76901a2001a01acefd23b6186c30e80cf006a145a0ebc00119be086467a41bf837e075c2938d2683af08bc3f041bf9cce387c1118d36821b043400041bd843237ea0d8c2030d79066e39c842503d906560de8daa832739bc1178d30818735446d78df51b9e030c6f840f5a16a3eda068c681032603d40a4829901a230bc3b78f0d0a8a08220c9c0d102630cfc6b040f581a2151491240138e06004a068c0d104c23582068c6470d0102ee19e830c81631d3c203408fa4ee187c18e850d0452306460b83e680ef33d474281bf1b85010e0478043089e08bc0d88cf4806f06ac0f481d303ca00dc0478043816202ec1178cf51cf23a146e18043004a0e54025828f00ee35e43d6826d050a38da05dcd351a7e34ec6648d0d0b1a0e54012804b0b623e12058c0b1045e1e1a058ccf50086047c1478d78806f001c2d183cd006e065c29a8050806f1e0468a8ded1bb636bc02d8a6f009600dc40f85290fde0b4409840ab9a6a085c6f6405b9bea085c69d4051801e168c25b8196805300a431f825b070a0ac41fd80af23ae059c055800100a2016c1c88cdf04163392055c3850652075c0f791110156397c6af8e631c26030c6df40ab80a2016c1c78e27041637d202dce1d041637b2028ce21041637c2014c25b070a358c0b38029033604a2014c25b1ac614dc1c280010ac2053c07a80f901560f148a28ee719b21acc0c98cb9072a2fd2002c16b02d200540b2852d000a152c40e805103d600a40b481e300b6021401792190c5a14b440e801502ca00142a580b105ae03447938595062602ea068c27f03b9016e0f5852d103a00142a18473032a135c4498f9f00b603443548eeb07ed078e017816503c507ae0b280050a96081401782690a5a20740f58005281107ae102802f243200a4296881d02d200540b280050a9602140f58a5b1486297452989df0a7a3c9c55785950f963aa20f5c08508de08140f5802f243200a4296881d02d200540b280050a96148410689e913c227744f5853d077e0dc421c821310aa3c9c2ca420d82d214b440e854b000a05941029219005e020c05842058a5a20740b4801502ca00142a5805180be01bc5288a5f13da03f42c9820517c213840428a6b06a20bfc502805105ee28bc1ab82c91c8108162a5800502ca017c037848d0b2500a63cb852d103a05a400a8165000a18f4321827900be01bc5288a5f13da24d407e820508b6118c5f08741010a2a1c7cc852106a20b5c36787cf01b200a438b420582ca01bc4f680fd0a5a2074528800514be152c535935b010a0d4417f8a0513c6164a101c12f1e5a1a1a0fac4dd1b3107c637e90ad25c507ae90c802f02ca07ac0f6c0cd0406357a0f5cf8d02ca001473381eb13d618e44ef41eb82ca4864002854b010603345578d5e83c7001413d40b1840600545268a5b13d202c453341e1a20e496a0eec01514ba27ac53480b1149d076629593b883ab285c50980e113ad074600a81d1005605844f541d182c227b20e7c745177906de0db8456839714ac99c93b882bf0c8c25884af161e057a0e0c0ff049e40b47ca41b39f36021200bc6550b86005a055c34105120daa04ec28f06d5025e04b8641000e187c31e8539194a3bac04e8261041102762568619013a008438540978c82187430c861f0c7a186c2b68539012e150c0e580ab09b600840078ed7084d02ae05585390c36186430e80970396190431e912d1dad02ae29c861d0c3e186c0d98ae91e563baa04bc61d0c3202ac8aa8641000e187c30d85390a0a435c1b68097027a12b4010820907620ecc0fa92fe81571904003861d0c7a186c282844701560704320863d000e141422385390c3e3bac00783e28383190431e861f088e07020e5c431085210b20e0cda31cbe08446f841bb8d9e0d3c0a491651dc235ca0d1c0790d02027c76291a101d64cd40114189813e21ca05fc0bf0e71032e79686bc817f) (ReplayFast.packedGroup 6 0x4ca201bc12b029d009e2a380530f1e3bac2b44011a3420c3a007ce750229001e003833f001e35ec003833f001e045499c800f0262001e00780070d0200440a6800f000e027c99a80eb10e50046013800782d600ec0038537029e00443aa8fb7013a0cf405b4011807600440078037000e14dc0a78e7524ee0cf430f830b0eba00fc8648292807f191462e4037800e058c0b3800f007e187c18083410086096c35a82071fde00da021c0070a6e058c01f8301060e104c30f8f130076003c44b8fa121923ca450891a1011e066a01fc04b007705ac99c800f185e004400380d108020fbc201814905320a44365859f08e6122c09e904906060d0412d86b50076003c01f8043060a097c6b04043807e097c1a0403f80761d743af8163015a02bc008800f1d8a4b44181816702920a6434084010c8a4f1c0cf81f103ea00040e280d3140203dc00a403b801e00ec19e8149052219c418082091e1a1da201dc14906160c3400780110532475c8d091ed07e204d2008c03b0022010c12d803f112e07ec20d83bb032e02ea025c00f24ed010e0078043022901268d0807901d6475c1fc889a8087010c007868100f24cd407580708087004412d800f009215b430585e71c62010c22391d7014d0126008825b1ea2003c0138c3b02c6456c02491a11e52124c78280011b4608ac73f4049801e1a0201fc011001e00fc3cb404389ca38c422380c8807f001c32080d10a6a05ec7d881a10946129411a4011801e010c00880cf0f2e3edc99c809d18f900460218011001e0d04024814d007e0874619880d0ed100fe024800726720fec200803f041230ac3894049a44a087c20d81968087004412f403f88361932008c01100770d04007803b06020a4404e829280770d0400782090ed2489461580071e1a052418182908023059c008402982f649da008c029000e18fc35b86b50022003c0b18037838a05f2008c2e5012213940da83b1002241f2014c001001e00a419e810e8053009c0078c2f2342475c313800f067a008c61e822b1941009e03c800f80520c4400782f3006e009c051805b015600ec05f828f009500ee01b800f0052028c01f40278052009c2ce8187006e00240949319025d009e01b800f005200ec0218049035e009a024c46905e61ce42d38187078a14dc02b4043801e0bcc02183170681010e01480370086003c179803b000e009c02480df0399009e17980270e721cd42d380808093001c021803b006e00a400782f31dba05dc024854b09c21ce439f85a70e62189408f40499da211ec0df40438052003c179816f25ed00ee01b8029263900de0148037000e168c2308113030d00de007802901460652007c16b006e003c0c7803b007f00a4234825f025d00ee0248308801f00fc01493170b4e159c98c803b263e00dc76e831102c6059c0a49165047e003c021804d140201440c687891652038407b8a8a809b003c01493170ace3b742d391650622052411f8167007e4c6401d931f067a280401a804d165101467018b2b1401010e56e8a7701c22d0a007c029262e159c76e85a722ca0c440a4823f02ce00fc2b1931900764c7c0078365165230ec0008a9b034e010a007c03700520c4401f814d00ee4c5c2d38149052a099c2b38edd22ca08fc0b3816326324c7c02a81530f76094c0448035059e174c1838b750cd200d401d800f190a3cb48598050811305c45f28b7f059a2b1a03bc31b0f9101560148163007e27a498b85a726324c7c98e803480a33b542e98e4d0cea3a1201fc029262e169c2b28563263200ec98f80371dba0c4419f833b05120b74178827d200a0c2c1848ef309221d6c5948163080a013402a8153007e114433e81a5145227345888b13237a2c1a01fc33b005209f4779931f200a3b7401d83091652101421b816305e20c4401b830b0eb64c6498b85630aca0cfc2d382dd05121244026805500a2218c4368153157a0b1468b860d007e3a240ba872c80ab1eec0d282530cfa165c22881c6809b058c0148311002a2804086815316822ce436c8e70806f01540148077011200dc19f828904fa053c184931f2632032a01fc1df0fd62f8c0a98b14806f022402a802902ce00fc0c385a30b3a013401b80351402035454d40378052022402a803f030e013406180f3190a003c2ce85a30aca01dc0b38edd23ae00dc439404d809a1ee2086cad515b22b848de8ada81ef1e240a982d115a9035616c801481870d04044c02900aa0cec19e803f030e168c2ce81b080ef05340a5818f01ee0cec14a40558052169c142828f262e061c0258113032501360448f92807f00ec01f818f0529012619e8d628087035403b40379fde010c0004035884a012454d8037037900a6014810d009a00d402a814d0186046440640c398e232741128cc080ab00a402686868053043419d816b06320c5c01a831b02ee001c2d1840107de4ce4201814902ce06e40f181e700aa128c25284a7027a41243a183030eba1c540f48f31000e00a40ee8bb1177e2bd40d68b4c80ab078c08680352672001c20181b907f6100486981490b460cec026803b02ee4b8c0f48285060609d413b801d00aa15ec2854055800e0d34201933907f60fbc19d83190ada225c2f4839d0702192c0cd81fd0b72015419491fd018615e425f41e9a38e0c3a0f3c4c125c62af20f1c035000e))) (q (q (ReplayFast.packedGroup 6 0x1c83f40a1800e141204ec00711e9026600388f6812f001c0b6408d800e28f203cc007143901260038a388083001c519403d800e276a01ac007147d00c600389f28053001c51d4021800e28d200bc0071411003e0038c7a80130124004800f000e008428287f8801f0124004801d00f1002602483fd0c7e16841f9800f003a005c01a8e75001200a439883bb029e010404b80310079002600b801d0052001c024801d0b42005c73a864724ee0c1c1dd808d02720022046c293256e15ba004c04907e6191c00b801d0b4200d473a92770eba04a400486ab001e0ff41f593a9228a1bf404e81db052500d635a8034802f01241fe85a107e6003c00e808d1dce4b0c2ff81770e86143c323863f036a028436180991ac6005c0fe80870eba0c1437e8605014610ac27c8424814305dc2ff81d303861aac04e83ba813f001c072409d9b0e3c2a046c01d01f24f72024c049011a117c773801d275102663c5872e811b001c00e815b00921414010853727660652024c01d02fe4684671801d02fe2fe40244079a60e0fac03c83fd0ff214340468c98801f001c12e800e812f1394653403da0463c2c243400f9dba003a01ace7502b5007604b809d02ee16a41dd83f50802025c04e801d006a302400385bf0b8243fc33985a902ee144c01e81c319863b9c24780ad013218541938b32806b027476e85e907ea100435d401d812e143c28983ff03121004343809d02ba3b742d48177012e1d0c20083ed07ea00f40f292e503a6070c04f87730d7600d405680a10ce64a8c0a4829516ca09d400e83cf019a0584051c00700be00540728a87213228aa050c1770775027e04e8edd03ca057404b828f0d920a142428d7d16c5027620081a2812f100404b81a3004311cc0108ee6812f001c1f683ff0a0a145a049c0bd088619844d1815902ae125c24e84ff126500ce0d68501017a06b40ab910309fa1f6c24d803281170c7c7c5407b9e62000a03bcf3f0cae3ac202bc1e11d9d012e569843280870b5c866400b814215fa001c00b0005009632883130085002e01280051495000e0128a4b000601dc0258a4d001601da001c003004a2f1403b805700162f1a037c70303810096012855f00dd009601289dc80eb12cc3ad854702be4eca012c08b143e01dc03a838b149a01bc0128a73149d009603d89c309d223f403b80750a961a240a98a0b004a0bac236883b1486260c042836710be130c00d8a451db20acc4fa93eb0cae023e05981f880f701d403b8255007501d60378a49005e05a403b8105002a0b245058f89049e08cc4088a451fe60a7c526801f010601ec5218075149d022e793806f80062942012c02500ed014608281f6804b093c5054003804a01dc028800300ee01bc0054025804a282a034c74506260d7a012c00300ee0094045808f00d2002c4e6408b804a022c048c1690029022e012807700d2292432f8003091a2acc74b87a910be2a347b987a50741022619a84f319f102066e39362804b000c03b8025149201bc7a38a4b149e01dc01fc3131de10096012800300ee1df42a5800b0116020457b8a2902a600fc5d5810917850206003807700061234282877d0f422bcc5738e9704e20b8c42f886b1ee6206c79e900715f62b5c29c900b26921bc41d58d7d250219040e4880c804b000c03b81650f4a29240458a1e800701dc526802502d20224001800700ee2934012806f0efa05a40b2805101021e6a044c00700ee2934012806f0efa05a40b280510f3602440448081a0e60202048c077118627ec55b408f80de1efa044c077151a2be40b48024810301dc57188c3169d01762298b47095a327c630805d1d9101de0038a3080eb0f0422980b080d31df4524806900ea130c0eb8025009e293203ac1611492021441d815313b901a60f980c10a720094524851b09860584076871b00b601a417c86f126921b9c14c8097263e168c0d4406995f2423c5b6405b8a721c6c5f98796804b292401280e113b900960b08025002a41cc505402580ae292a005c05b00ae2924246800b1e4e013c03b8025156e00ac5244025949e00944c5898906261b82012c50310c63f044308f5d0bc6217c7b987450a3e133c17182710f4a1a2404086cf0dba1b5414a80d91fba126449f8481024604943838343004a0b4c03485fd062604241998b7300ea089c0dd8d2880d32b5c58c85a50cc6051403440818a0621847ae83130f4501a6281886b1036217c2d28ac3028e01a458c89550172424a034c2d3200e41d44ad806880ef2f2403b8bb6809f03b402740778a3e130c189901f16a1002e02d8a490102002c32c8a50801701dc50f89dd011217f417b800b01262942044c01513ea00ec1268a0a8103292402d8077143e1c245278155002901de050857f14a2058424680851d2e217c76c8f73143e3f347f38afa80b7015c29c902f1499015e524871f0096016c528805700e3058400a405780b2282a025c279149e01c402b8a4900963c9c33b8fa709521bfc50f920910c621b4165870f23ca1b3c538808480e3015c4ee405b93ba293402bc0e11491015616480ff0f69014612a8a4a809b001c130404b93ba012c524804d167a2942026c04b009a3c9c50f404d94921c3c36786d9010a1d6c191854908e614cca14888a809705944ee40438c72399a01fc0070d2100ee08284cf0592) (ReplayFast.packedGroup 6 0x1d0c28a83bb0f060df44668f4120aa056427a80b308fe3acc76493748097004c5448015009605a40b0808514f61ea44f5401b803628b404480a8811f401c50c408980ae006c3d28a2c80af0014044401b800a29ec0098a89006a006c5018087099e015c0304087806a0b1c0098a8900960214261837700af093450c401b8356006a025c0150dea3f9200dc01315121c2401a800514f61a2429f848d010a11bc28d84c31d2e423c42f886313d63fcc7b98fc102c23db43c280150e9a0b2407f80611f5a049c5cd84a101ba115c1b88132802700d402b8a7b1432026c4f58013002a029c5168095004e002c540809314d213a4082804b125a1234042801b1d2e280c42f808701723b640a9846d011e056204dc01300e1012e00980150136002c54084e9014e28b401a8a1900ae29ec496816101da0be458e848d13d644e407d808501263a5c28d84c3003629a442f8861140602e476c85e302b202cc06d804a8137026c0134013814e28b401a801310d6206c9a08f9480f71234013401380ae29ec26780351432029c516892d1d2e429c2a88085086e147452e807b14d202dc7988003049225740098a81014a009a05bc05714f63a5c154407b80ae29ec26785510a3a297474b8085214e10fc07c807a814f0b0c4f5805714f6029c0708026814f029c054c04f0029029e161811b012e015e0178056813705a40b0809a813f1b3c04b8fe5010a1b6404dc5d913d5015e002892d00ae2a0204ac9eb071629ea045cf3717b60cc202ec8a500873fcc0214057807201ac0b48015004e461413380571e4e28b202bc03505ae1c0c0e08a188073009c0b4801509aa14b4002854b0076014c16b81650072015c4f5854101fa020c52e875b064228b404d8a190e062e647fe909f04660704408881509f605143638a6904de21b47e08ba300ba2004423844c80af014c013803b02ca0c8401c875b00ae021404589d700a2281a045c6d902d2018c00a84d5049e07dc84f89d880af05a4031801505ae150c2a5813500ae27645038595046610f451140578e0605a400a82d709aa00142a593a926d24d3436783ed205243141278094807305a400a800513ce2a047938a29142a00e405d405382ca009c2a580a71d5e000c029832100f1014e0b48015007a03f400280290a5a0b44381875b00a600841e0813d24f1014e12c844106e2021478381368077014c00280290076092c00b40538076001412a80af142900ee8c781d90b3e150c029803b02ca00f48c781d90b3e1b3c0138169002a135429680051e4e01e416890ef010a015c0e580f501a2449202bc0fd0f5d014e3a7878f00a61fdc2b4403b82d200540b2800500ae279c07e8a150e9e14b43c6803b09be418c75790fd14ca296421b91ea8077001402b8a15004e000c32b8169002a059400289e701fa463c0ec859f09aa3c9c5148703011600ec532408b89ee496a02bc169002a009c16b84d50a5a0764316918f0d9e40a419a86ff102a205c83b886d1122195c39486a10ba210dc7a58002804f022c5438f27004e28aa01dc6eb0b11009e01d8169002a03fc0458a87000a02c42968543124e02343ad816513d20144542918f03b2167c3d58eaf142e009c353800300ae299a045c03b02d2005400280b1011a09540458a2b1f8e05e2045c03b000a02c4046825502d200540b289e901fa07dc54287550a5a150c110804d18de0642044c11b012d00ee0468a7900762a1404f80891456022c54380a9002a03bc042816113d23a5c8d888610a023d740a9820e8153023453c803b150a027c0448a2b0147140c435881b1f2d022e5e5802a811329e401d8a85013e0234044811b099e140c435881b0fba28047938a87039e025c316831f0c0a068a044c03b150a29e4046802b1e4e2a1a01dc08d064a14e401d8a7f14f209e49ad8a87010a146c2618089002a0584076871b13d2054c8478a2b04e21f549d68d7c811329e4046803b26b602142618a7f04f22a1c3aa811b00c228ac045809680771a24051803b0d123c9c04440a394f21a240518861106e02f429c808902c203bc793871b13d202140a98a2b0152146c2618a5b016e11249fb40a392ba3a5c05140bd81122a140b089e914fe02347938051145502265438a79011a022400a802b150a06cc53c8a870112005453f816113d21ea432f8a168147021400182a72336296a044c11b017a028c53c84cf01122a1a051ca7f14f22a1c05980a314ce046c01d8927011a0b141698a010222285c3d089e9018a031c3bd80e9030609c414840a38886060405f408994fe02340518a170cbe022201dca2b0076025c00a808d059229e42678a7f01862a1c88791850dfe099c0e08a16807700540468a2b059229e4267803b06462a1c061c0a306ed00ee00a808d145629e44f480a3007502f600a8a7f14f2030c435881b017a023405183348187133c4ae90a724ca000c2218a5b1d72299a05fc85f214d02f60468015059228ac8098096815702ac020406b83b2463c2cf8fe100d6425205dc70305a2135407e8e9b2052229476c8ff302b208dc11c40b98e1a19e433d8577074902de27f84f121763a52058c54b00e600bc53f4007800e04ea032c00700c902be00385308137001c04d405f800e017a056c007027d019e003806680db001c0364045800e0112055c0070f81029e00382688147)) (q (ReplayFast.packedGroup 6 0x85200fc00b00120b24007801f0e8a1c241898f68803f002400582c9001e00044f680110236018c00986cf003d004e005811b0002004c9b48096801700440048001001e00540058025005628bc4f6838b004e12340a9808514be3a5c8d888610a023d747fb4025802a03b40088169144e003c004800b14fa3f34467881b118e3d743a2802f004e24641898ff7065a295c4fe91350019002e012800b004d0096016816900220024000800f016a276404f870e801700b4246808500163a5c435881b0012003c0128b5d0002054c4f340258012003c1898651004a399c31a8a58805b00040b489e50022289c0178027001600b453b402f800205a44f28011144e0414004800f0596027c00fc3130115004e004800f0626004a00dca290002015a009c0850036007c01684c9001e148c0508011001200043ad80310a9600bc01385950db20b5c00986970226325409680e31cb900c60088009144e3dec503402d801e0144004401f81fa046c00785230012000400f8beb0db2009c014c02f012d007e08d801100120b5c1648047004e2724514401b810a046c00880090002006c00f82c91452001404b401f802200247bf833100e620440028a2721e229f200dc0fd003d00460048011003600bc002871f01620004007802913da00fc4eb40298022006c04880fd0043001438f80b1003f00240fb800e80370044000804f012d00460138001002200540b4801b0bb6246408882e101da460c138800d10721f5408985a7003b061c31588b08037009c008800901c23c9c0e840118002046c04b854b000a004200bc0090d2a003a008c009001e3c9c039831304aa0134709400980123c9c02f4009801e005c00280290c6a004402f8053000200f403c8105004e00242a0809d27464614133801b032e32843ad853701ad006e0b4801505a2135438183cd0b020d84042846f0a461b64917895f23ca00b445288a7115e3fcc42a8f5d0fa60a943b281270b6a1d243a387cb2019005e0088027001e019c02240118012000401e805f005e054c0244009800200f404c805f001e01040048437002202340178049015610ec05280208023010402f80830a9610ec05580211c86019a004c041000200f400480270106009c00080e10079002602f80091e4e01e2004c05f005e0124386800f00821494000803d0536123404284c3236a21842f1800901b203b48a38483002a000c36780110571002602f802f001e0a6c0338049091a02148da886511220104014863300da1c34000803d0ca2005c02680af1c3e1a942368e310b96002417b81ff02061ac400a8c91078d002663380170536017c2a3818b006100060078001053600240b28067003a02ac00d401d80be14dc03a401b8012059402480010536003c0338045011a123404291b510ca2244020805f02ca019c0148049064601dc057801680230b140328f15006100260048659004e00043818161002a0b2458f8267001e0044042805d23c90046191819900664ea2004c071001e0c4c000800f16fa00240b28a7c80130004051800e80030594007800100f20c4c0008079001e289c00d848d010a002451480690cb228ba004c079091a021474b886b1036058400a800913e2401c5034009891a021432c8a2f02c2005426481cf0c5a18e40d1801d144214dc0048809028210341418010803b17f417b81ab091a021474b88611eba196451786ef0daa1b3c0b080150992073c2c5862d0d121c7c47788ed0a92007c31c8631034628840c28537003a0944366873d09461d442d590cb0376395200dc00100f2003c013801b02ca289c904886b1036058400a82d7066100ce2a4875b096604d4314803309524f7c2b440338eb60dcc3ca401b8002006c03c400180020b0c02f40018002006e189800e8027036407c85cc801f0184042800f14f6001401980b1009628b400d8013151200d450c93710101003e00d80131512012c51680350066009c00784b905ee280a030c03300f5012e019802705c6003a019c00f058a004c5448035006629ec0028a81265a2862019c01b09aa003c1628013151200d40198a2d00c22c141ef8245056a2e2c2e586cf010a429c29980f9086e1a740a78bb30d8a2a02019c0350036003c16f8a030066021474b886b1036023a019c00f05be280c0098a890036135416280f9160a0f7c2eb86cf1dc6000a00dc00f006a00540b4801b004e058404a82e11459006e00a816914f6003c17682fd145a021c501400f80262a240078027006a28640198a81000a29ec9f2801b05ae4d0419a401b94f6006c0a8801303a200d2019c01b001e009c0098a89006a41cc038401b801e009c0098a89006a286400d854b000a05a403990730029006e4f5800f0bb2009a007c01b1502004c5448035001e280c0198a2d1432197c02582d30f4a2952019ca8100262a2401a90371f522042007c00f145a006c54080131512123404280331f7629ea019c013151205a400a8fa9006a0b244088f891431003e00d8a8100262a2449680350e22013c13887a5002a045c4f58a1926e21e84418865f14f6212c447803309c229a42fb800f0b9617b4351852f1e5210dc68281f8801f28640098a890f4a27ac0198a6909c2013c00a848d20961b3c044800f1a0a024c7fa8dbc8127021452e91cd098a000a044c085099203f40098a89125a) (q (ReplayFast.packedGroup 5 0x24757800280131c7c00080c1000e003c2a5800500e6017c12a8169002a0b5c2e8801f0d9e3b2c3944007800e058400a80010016000c0098279015a003416b84d500024d849ad8011010a127c24d87031d2e41d451488630012112c436882f240a0e6423e90868027000c000805f26c2484c0088a7d144e004c3448b552179004e00093610006004451380ff26b6021423782d709aa004c36791951e4a427c4528ff31ee63fb45cd8f6d00322982009c00126c2289c00d8772802300049ad808508de0b5c26a853b1fb2146c74b885f10c2218c41b886d1f822f4c3968ba30d9e0024514812127e2036400b8a20801700542af8013002a157c02f84d500021dcc0059361002229f4513801b80021d5429c8a1304923e5402a881504ce3f04845909c8023017c00087550a72177400d80110f623f0a00dc00126c2017c5178059140d004e1c286cf00be0b5c26a800100164d8404292130e5622944578ff31ee63e743e98e9714fa289c5308fad1e4a427c11c80dd036d00460428e970086217a006c2d7163e099c000827914ee4d8400840078e3e00040608097000e004c4f285db1f3603b400680850216131c00d800300fe040417089fd0f32289c5cc8705102a29f44368279208229da00dc0130e3e176c4f28097000e000400d8f2704f2289c53b81d50e060b2c7ed8cd31f11006e0008f9b010a131c53e801d00b6006c1658a26803b03b408991830002030400680e727e20d8c37b8a6306e205cc51382e10faa09c400e401b89a229dc2e88ecc8027025c00d80e1099a1c7c00380010eaa03047cd80ed010a3a5c431886d0042040448b801313b2503407840218e3e001c0008f9b010a3a5c431886d01c213344ea82d5003e1b3c71a919513ce09e44f6401f9f6e000200dc0e10e3e025c003800100063e6c00d808513aa3a5c16a85d710c621b48a08729109a276200dc0010eaa030429c80a11f3603b438d82f5010a3a5c42f8861206220dc00b89df001a042c03e8e990286008c5a38723056e0ef44f087172552067405983ce802f111455d83510d9e0e1a009c539020e00da008ca1300de289a007c03b00d5002e9ad8000801311bc267853b072a0e341cb8495023a2252000c00b00220024000800f003e2764477801b004e02d416b8a27002e28bc01c8013230a0a041898e3a8037004400f800b0042006c008801f144e003c005850310c23d7428f80110002007c4ec8c9102a6288431987650d9e004a010c011003e00044ec800b0236018c010401f8016000408d801f00520664005800905920004008811b00c6003c0138703012e00e48c2826705463fcc4528e9b23ca) (ReplayFast.packedGroup 1 0x400191ad004d000e38f80010182001c007854b000a01cc02f825502d200540b280030b26230c8514003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32275 : (runProg 6 (evenMask 217) (s32275,get4 s32275 0) p32275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h72 h78 h80 h87 h90 h93 h94 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z4796 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1988,Z6056,Z1988,Z1988⟩,⟨Z2674,Z7648,Z2674,Z2674⟩⟩,⟨⟨Z177,Z3801,Z177,Z177⟩,⟨(R u90 Z1337 90),(R (R Z4899 u8 8) u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2177,(R (R Z6566 u64 64) u128 128),Z2177,Z2177⟩,⟨(R Z2836 u87 87),(R (R Z7841 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4016 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1503 93),Z5292,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2311 45),Z6933,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z907 u26 26),Z4584,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1830 107),Z5701,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R Z7414 u94 94),Z2522,Z2522⟩,(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1108 22),(R (R Z4841 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2025,(R (R Z6165 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1382 u31 31),Z4996,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2225 43),(R Z6614 u31 31),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z4034 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1611 93),Z5357,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2334 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3054⟩,⟨⟨(R Z983 u87 87),Z4680,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,Z5776,Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z7475,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,(R (R Z4867 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2055,Z6354,Z2055,Z2055⟩,⟨Z2768,(R (R Z7753 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1411,Z5045,Z1411,Z1411⟩,⟨Z2242,(R (R Z6700 u64 64) u128 128),Z2242,Z2242⟩,(R Z2890 u128 128)⟩,⟨⟨Z611,Z4115,Z611,Z611⟩,⟨(R (R Z1673 u94 94) u128 128),Z5410,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1001,(R (R Z4741 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u109 Z1918 109),Z5811,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z4883 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2089,Z6470,Z2089,Z2089⟩,⟨Z2797,(R Z7787 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z3986 u8 8) u72 72),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5206,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2274 107),Z6819,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4416 u87 87),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1774,Z5665,Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R Z7149 u31 31),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3158⟩,⟨⟨Z1024,(R (R Z4777 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1968,Z5865,Z1968,Z1968⟩,⟨Z2653,(R Z7600 u94 94),Z2653,Z2653⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1096 22),(R (R (R Z4816 u8 8) u72 72) u87 87),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1992,(R Z6068 u94 94),Z1992,Z1992⟩,⟨Z2678,(R Z7654 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z188 u72 72),Z3821,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1347 90),(R (R Z4903 u8 8) u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2202,(R Z6578 u94 94),Z2202,Z2202⟩,⟨Z2840,(R (R Z7848 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4021 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),Z5300,(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u109 Z2315 109),Z6942,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z936,Z4597,Z936,Z936⟩,⟨Z1841,Z5707,Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1112 22),(R (R Z4845 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2035,(R (R Z6230 u64 64) u128 128),Z2035,Z2035⟩,⟨(R u113 Z2726 113),Z7683,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1388,Z5000,Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z6638,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2869⟩,⟨⟨(R Z591 u16 16),(R (R Z4039 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,Z5362,Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z7004 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z988 u87 87),Z4690,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,Z5788,Z1880,Z1880⟩,⟨(R u113 Z2558 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1203 22),(R (R Z4871 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2063,Z6404,Z2063,Z2063⟩,⟨Z2777,Z7764,Z2777,Z2777⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3883,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1419,Z5049,Z1419,Z1419⟩,⟨(R u43 Z2246 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4226,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5527 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7087 u31 31),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z1005,(R (R Z4745 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u109 Z1931 109),Z5816,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,Z7573,Z2626,Z2626⟩,Z3418⟩⟩,⟨⟨⟨Z149,Z3763,Z149,Z149⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z4887 u8 8) u72 72),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R Z2099 u72 72),Z6480,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2808,(R (R (R Z7795 u64 64) u94 94) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z3995 u8 8) u72 72) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1447,Z5254,Z1447,Z1447⟩,⟨(R u107 Z2278 107),Z6843,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4496,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1780,Z5671,Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1028,(R (R Z4781 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1973,Z5871,Z1973,Z1973⟩,⟨Z2661,(R Z7608 u31 31),Z2661,Z2661⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1100 22),(R (R (R Z4820 u8 8) u72 72) u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1996,Z6086,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R Z7658 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3829,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4935,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2206,(R Z6588 u94 94),Z2206,Z2206⟩,Z2846⟩,⟨⟨(R u107 Z554 107),(R (R Z4026 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5307,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2322 109),(R Z6962 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z958,Z4616,Z958,Z958⟩,⟨Z1850,Z5760,Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,(R (R Z4859 u8 8) u72 72),Z1149,Z1149⟩,⟨Z2046,(R Z6314 u94 94),Z2046,Z2046⟩,⟨(R u22 Z2743 22),(R Z7699 u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3864,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1394,Z5019,Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2876⟩,⟨⟨Z599,(R (R Z4044 u8 8) u72 72),Z599,Z599⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z5382,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2361 109),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3087⟩,⟨⟨Z992,Z4712,Z992,Z992⟩,⟨Z1884,Z5797,Z1884,Z1884⟩,⟨(R u49 Z2579 49),Z7502,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1212 22),(R (R Z4875 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2076,(R (R Z6446 u64 64) u128 128),Z2076,Z2076⟩,⟨(R Z2784 u86 86),(R (R Z7772 u31 31) u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z3895 u8 8) u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1423,Z5054,Z1423,Z1423⟩,⟨(R u43 Z2250 43),Z6781,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2947⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨Z1742,(R Z5558 u87 87),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1009,(R (R Z4749 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,⟨Z2645,(R Z7580 u31 31),Z2645,Z2645⟩,Z3434⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3771,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z4891 u8 8) u72 72),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2816,(R (R (R Z7817 u31 31) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4003 u8 8) u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1451 90),Z5275,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2299 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),Z5685,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1032,(R (R Z4787 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1980,Z6014,Z1980,Z1980⟩,⟨Z2665,(R (R Z7622 u64 64) u128 128),Z2665,Z2665⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1104 22),(R (R (R Z4824 u8 8) u72 72) u87 87),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2018,(R (R Z6100 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z7668,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4949,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2221 43),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2853⟩,⟨⟨Z559,(R (R Z4030 u8 8) u72 72),Z559,Z559⟩,⟨(R u93 Z1601 93),(R Z5331 u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2329,Z6975,Z2329,Z2329⟩,(R u107 Z3044 107)⟩,⟨⟨Z970,Z4640,Z970,Z970⟩,⟨Z1858,Z5767,Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z7457 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,(R (R Z4863 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2050,Z6334,Z2050,Z2050⟩,⟨(R u22 Z2754 22),(R Z7737 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z317,Z3874,Z317,Z317⟩,⟨Z1407,Z5031,Z1407,Z1407⟩,⟨(R u107 Z2238 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2885⟩,⟨⟨Z605,(R (R Z4048 u8 8) u72 72),Z605,Z605⟩,⟨Z1656,Z5403,Z1656,Z1656⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7026 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z996,(R (R Z4734 u8 8) u72 72),Z996,Z996⟩,⟨Z1888,Z5807,Z1888,Z1888⟩,⟨(R u113 Z2603 113),Z7526,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1226 u8 8),(R (R Z4879 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2081,(R Z6458 u94 94),Z2081,Z2081⟩,⟨Z2791,(R (R (R Z7781 u64 64) u94 94) u128 128),Z2791,Z2791⟩⟩,⟨⟨Z459,(R (R Z3976 u8 8) u72 72),Z459,Z459⟩,⟨Z1433,Z5202,Z1433,Z1433⟩,⟨(R u107 Z2270 107),Z6796,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2958⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4382 u87 87),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1756,(R Z5579 u87 87),Z1756,Z1756⟩,⟨(R u80 Z2479 80),Z7130,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1019,(R (R Z4772 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1964,Z5860,Z1964,Z1964⟩,⟨Z2649,Z7593,Z2649,Z2649⟩,Z3463⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3794,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4895 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6534 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R (R Z7829 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4011 u8 8) u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1455 90),Z5282,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2307 45),Z6905,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4576,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z5696,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3209 u94 94)⟩,⟨⟨Z1037,(R (R Z4792 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1984,Z6044,Z1984,Z1984⟩,⟨Z2670,(R (R Z7629 u64 64) u128 128),Z2670,Z2670⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1045 22),(R (R Z4797 u8 8) u72 72),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1989,Z6058,Z1989,Z1989⟩,⟨Z2675,Z7650,Z2675,Z2675⟩⟩,⟨⟨Z181,Z3811,Z181,Z181⟩,⟨(R u90 Z1341 90),(R (R Z4900 u8 8) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,(R (R Z6568 u64 64) u128 128),Z2178,Z2178⟩,⟨(R Z2837 u87 87),(R (R Z7842 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4017 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1505 93),Z5296,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2312 45),Z6934,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u90 Z923 90),Z4586,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1833,Z5703,Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z7415 u31 31),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1109 22),(R (R Z4842 u8 8) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2026,Z6186,Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z7678,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1383 u31 31),Z4997,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2226 107),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z4035 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1614 93),Z5358,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2335 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3056⟩,⟨⟨(R Z984 u87 87),Z4682,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1875,Z5778,Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z4868 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2057,(R Z6366 u94 94),Z2057,Z2057⟩,⟨Z2771,Z7754,Z2771,Z2771⟩⟩,⟨⟨Z326,Z3880,Z326,Z326⟩,⟨Z1412,Z5046,Z1412,Z1412⟩,⟨(R u43 Z2243 43),(R (R Z6706 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2891 u128 128)⟩,⟨⟨Z615,Z4116,Z615,Z615⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5412,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7043,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3105⟩,⟨⟨Z1002,(R (R Z4742 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u109 Z1924 109),Z5812,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z4884 u8 8) u72 72),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2092,Z6472,Z2092,Z2092⟩,⟨Z2802,(R (R (R Z7790 u64 64) u94 94) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z3987 u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),(R Z5226 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2275 107),Z6824,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4480,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1775,Z5666,Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3176⟩,⟨⟨Z1025,(R (R Z4778 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1969,Z5866,Z1969,Z1969⟩,⟨Z2654,(R Z7601 u94 94),Z2654,Z2654⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1097 22),(R (R (R Z4817 u8 8) u72 72) u87 87),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1993,Z6074,Z1993,Z1993⟩,⟨Z2679,(R Z7655 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R Z189 u72 72),Z3823,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1348 90),Z4921,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2203,(R Z6580 u94 94),Z2203,Z2203⟩,⟨Z2841,(R (R Z7850 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4023 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),Z5303,(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z941,Z4599,Z941,Z941⟩,⟨Z1843,Z5755,Z1843,Z1843⟩,⟨(R u49 Z2527 49),(R Z7425 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1113 22),(R (R Z4846 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2038,Z6300,Z2038,Z2038⟩,⟨Z2731,(R (R Z7684 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3861,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1391,Z5013,Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2870⟩,⟨⟨(R u80 Z592 80),(R (R Z4040 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1636,Z5378,Z1636,Z1636⟩,⟨(R u109 Z2358 109),(R Z7005 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z989,Z4692,Z989,Z989⟩,⟨Z1881,Z5792,Z1881,Z1881⟩,⟨Z2575,(R Z7492 u94 94),Z2575,Z2575⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1205 22),(R (R Z4872 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2066,(R Z6416 u94 94),Z2066,Z2066⟩,⟨Z2781,(R (R Z7765 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3884,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1420,Z5050,Z1420,Z1420⟩,⟨(R u43 Z2247 43),Z6738,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4232,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5547 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z7097,Z2435,Z2435⟩,(R u45 Z3117 45)⟩,⟨⟨Z1006,(R (R Z4746 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1939,Z5826,Z1939,Z1939⟩,⟨Z2628,Z7574,Z2628,Z2628⟩,Z3420⟩⟩,⟨⟨⟨Z150,Z3764,Z150,Z150⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z4888 u8 8) u72 72),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2100 u72 72),Z6482,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2809,(R (R (R Z7796 u64 64) u94 94) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z3996 u8 8) u72 72) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1448,Z5271,Z1448,Z1448⟩,⟨Z2294,(R (R Z6847 u64 64) u128 128),Z2294,Z2294⟩,(R u90 Z2979 90)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4508,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1781,Z5672,Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R Z7229 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1029,(R (R Z4782 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1975,Z5872,Z1975,Z1975⟩,⟨Z2662,(R (R (R Z7611 u31 31) u64 64) u128 128),Z2662,Z2662⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1101 22),(R (R (R Z4821 u8 8) u72 72) u87 87),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2006,Z6088,Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3830,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4940,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2212 43),(R Z6590 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2847⟩,⟨⟨(R u107 Z556 107),(R (R Z4027 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u22 Z1534 22),Z5308,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2323 109),Z6967,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z959,Z4620,Z959,Z959⟩,⟨Z1852,Z5763,Z1852,Z1852⟩,⟨(R u49 Z2531 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,(R (R Z4860 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2047,(R Z6316 u94 94),Z2047,Z2047⟩,⟨Z2748,(R (R (R Z7704 u64 64) u94 94) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1395,Z5023,Z1395,Z1395⟩,⟨(R u107 Z2235 107),Z6676,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2878⟩,⟨⟨(R u80 Z602 80),(R (R Z4045 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z5388,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7018,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3093⟩,⟨⟨Z993,Z4716,Z993,Z993⟩,⟨Z1885,Z5802,Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R Z7503 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1214 22),(R (R Z4876 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2077,(R (R Z6448 u64 64) u128 128),Z2077,Z2077⟩,⟨(R Z2785 u86 86),(R (R (R (R Z7775 u31 31) u64 64) u94 94) u128 128),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z406,(R (R Z3973 u8 8) u72 72),Z406,Z406⟩,⟨Z1430,Z5056,Z1430,Z1430⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2949⟩,⟨⟨(R Z746 u16 16),Z4276,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,(R Z5561 u87 87),Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),Z7108,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1016,(R (R Z4750 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1956,Z5840,Z1956,Z1956⟩,⟨Z2646,(R Z7588 u94 94),Z2646,Z2646⟩,Z3437⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3773,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1283 90),(R (R Z4892 u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6498 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,Z7818,Z2818,Z2818⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4004 u8 8) u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1452 90),Z5279,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2300 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4566,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1802 43),Z5686,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),(R Z7260 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z1033,(R (R Z4789 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1981,(R (R Z6026 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2667,Z7623,Z2667,Z2667⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z4825 u8 8) u72 72) u87 87),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2020,Z6110,Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z7669,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3843,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,(R Z4973 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2856⟩,⟨⟨Z565,(R (R Z4031 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1602 93),(R Z5335 u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z971,Z4644,Z971,Z971⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,(R (R Z4864 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2051,Z6336,Z2051,Z2051⟩,⟨Z2755,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z318,Z3875,Z318,Z318⟩,⟨Z1408,Z5034,Z1408,Z1408⟩,⟨(R u107 Z2239 107),Z6690,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u80 Z608 80),Z4056,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u80 Z1657 80),Z5404,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z997,(R (R Z4735 u8 8) u72 72),Z997,Z997⟩,⟨Z1889,Z5808,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R (R Z7531 u31 31) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1245,(R (R Z4880 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2083,(R Z6460 u94 94),Z2083,Z2083⟩,⟨Z2794,(R Z7783 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z463,(R (R Z3982 u8 8) u72 72),Z463,Z463⟩,⟨(R Z1435 u26 26),Z5203,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2271 107),Z6801,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2960⟩,⟨⟨(R u80 Z758 80),(R Z4385 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1768,(R Z5580 u87 87),Z1768,Z1768⟩,⟨(R Z2482 u128 128),Z7131,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1020,(R (R Z4774 u8 8) u72 72),Z1020,Z1020⟩,⟨Z1965,Z5862,Z1965,Z1965⟩,⟨Z2650,(R (R Z7596 u64 64) u128 128),Z2650,Z2650⟩,Z3464⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3795,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,(R Z6540 u31 31),Z2155,Z2155⟩,⟨Z2830,(R (R Z7832 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z512,(R (R Z4012 u8 8) u72 72),Z512,Z512⟩,⟨Z1457,Z5283,Z1457,Z1457⟩,⟨(R u45 Z2308 45),(R Z6908 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4578,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),Z5697,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z7399,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z1039,(R (R Z4793 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1985,Z6046,Z1985,Z1985⟩,⟨Z2671,(R (R Z7632 u64 64) u128 128),Z2671,Z2671⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z4798 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1990,Z6062,Z1990,Z1990⟩,⟨Z2676,(R (R Z7651 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,⟨(R u90 Z1342 90),(R (R Z4901 u8 8) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2195,(R (R Z6572 u31 31) u94 94),Z2195,Z2195⟩,⟨(R Z2838 u87 87),(R (R Z7845 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4019 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1507 93),Z5298,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2313 109),(R Z6937 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u90 Z924 90),Z4588,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1837,Z5704,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z7417,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1110 22),(R (R Z4843 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2029,(R Z6198 u94 94),Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z7680,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1384,Z4998,Z1384,Z1384⟩,⟨(R u107 Z2227 107),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z4036 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1617,Z5360,Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R Z7002 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3067⟩,⟨⟨(R Z985 u87 87),Z4684,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1876,Z5784,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3327⟩⟩,⟨⟨⟨Z87,Z3688,Z87,Z87⟩,⟨Z1201,(R (R Z4869 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2060,Z6386,Z2060,Z2060⟩,⟨Z2772,Z7761,Z2772,Z2772⟩⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨Z1413,Z5047,Z1413,Z1413⟩,⟨(R u43 Z2244 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u45 Z631 45),Z4206,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5413,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7085,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1003,(R (R Z4743 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u109 Z1925 109),Z5813,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z7568,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3413⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4885 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2097 u72 72),Z6474,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2805,(R Z7792 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z3988 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1444,(R Z5232 u87 87),Z1444,Z1444⟩,⟨(R u107 Z2276 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4484,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1778,Z5668,Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1026,(R (R Z4779 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1970,Z5867,Z1970,Z1970⟩,⟨Z2659,(R Z7603 u94 94),Z2659,Z2659⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1098 22),(R (R (R Z4818 u8 8) u72 72) u87 87),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1994,Z6078,Z1994,Z1994⟩,⟨Z2680,(R Z7656 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R Z190 u72 72),Z3825,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u90 Z1349 90),Z4928,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2204,(R Z6582 u94 94),Z2204,Z2204⟩,⟨Z2843,(R (R Z7851 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4024 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z5304,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z954,Z4600,Z954,Z954⟩,⟨Z1847,Z5757,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z7429,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1114 22),(R (R Z4847 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2043,Z6302,Z2043,Z2043⟩,⟨Z2734,(R (R Z7686 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z282 78),Z3862,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1392,Z5015,Z1392,Z1392⟩,⟨(R u107 Z2232 107),Z6658,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2872⟩,⟨⟨(R u80 Z596 80),(R (R Z4042 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R Z1646 u16 16) u31 31),Z5379,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7007 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z990,Z4704,Z990,Z990⟩,⟨Z1882,Z5794,Z1882,Z1882⟩,⟨(R u49 Z2576 49),(R Z7493 u31 31),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1206,(R (R Z4873 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2071 u8 8),Z6426,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R Z2782 u86 86),(R (R Z7767 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3885,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1421,Z5052,Z1421,Z1421⟩,⟨(R u43 Z2248 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2942⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4240,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5554 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),(R Z7098 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u45 Z3119 45)⟩,⟨⟨Z1007,(R (R Z4747 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1943,Z5827,Z1943,Z1943⟩,⟨Z2633,Z7576,Z2633,Z2633⟩,Z3432⟩⟩,⟨⟨⟨Z156,Z3765,Z156,Z156⟩,⟨(R Z1278 u26 26),(R (R Z4889 u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2101 u72 72),Z6486,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2810,(R (R (R Z7802 u31 31) u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4001 u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1449,Z5272,Z1449,Z1449⟩,⟨(R u45 Z2297 45),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2983⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4512,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z7233,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1030,(R (R Z4783 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1976,Z5982,Z1976,Z1976⟩,⟨Z2663,(R (R Z7617 u64 64) u128 128),Z2663,Z2663⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1102 22),(R (R (R Z4822 u8 8) u72 72) u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2009,Z6094,Z2009,Z2009⟩,⟨(R u49 Z2694 49),(R (R (R Z7666 u31 31) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R (R u90 Z1356 90) u94 94),Z4942,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2213 43),(R Z6594 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2850⟩,⟨⟨(R u107 Z557 107),(R (R Z4028 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),Z5310,(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u109 Z2325 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z960,Z4628,Z960,Z960⟩,⟨Z1853,Z5764,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z7453 u31 31) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1152,(R (R Z4861 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2048,Z6326,Z2048,Z2048⟩,⟨(R u22 Z2749 22),(R (R Z7722 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z314,Z3868,Z314,Z314⟩,⟨Z1403,Z5025,Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z6682,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2879⟩,⟨⟨(R u80 Z603 80),(R (R Z4046 u8 8) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5394,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2363 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3098⟩,⟨⟨Z994,Z4724,Z994,Z994⟩,⟨Z1886,Z5804,Z1886,Z1886⟩,⟨(R u49 Z2591 49),Z7507,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1216 22),(R (R Z4877 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2078,Z6450,Z2078,Z2078⟩,⟨(R Z2786 u86 86),(R Z7777 u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3974 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1431,Z5196,Z1431,Z1431⟩,⟨(R u43 Z2252 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2952⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4277,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1754,(R Z5577 u87 87),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7109 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1017,(R (R Z4768 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1959,Z5854,Z1959,Z1959⟩,⟨Z2647,(R Z7589 u31 31),Z2647,Z2647⟩,Z3439⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z4893 u8 8) u72 72),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6518,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,Z7819,Z2819,Z2819⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4009 u8 8) u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1453 90),Z5280,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2301 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1807,Z5693,Z1807,Z1807⟩,⟨(R u113 Z2516 113),(R Z7261 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z1034,(R (R Z4790 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1982,(R (R Z6028 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2668,(R (R Z7626 u64 64) u128 128),Z2668,Z2668⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1106 22),(R (R Z4839 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2021,Z6122,Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z4977 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2859⟩,⟨⟨Z567,(R (R Z4032 u8 8) u72 72),Z567,Z567⟩,⟨Z1605,(R Z5338 u87 87),Z1605,Z1605⟩,⟨(R u45 Z2331 45),Z6978,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3047⟩,⟨⟨Z972,Z4648,Z972,Z972⟩,⟨Z1869,Z5771,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R Z7464 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1160,(R (R Z4865 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2052,(R (R Z6346 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2762,(R (R (R Z7747 u31 31) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨Z1409,Z5042,Z1409,Z1409⟩,⟨(R u107 Z2240 107),Z6694,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u80 Z609 80),Z4104,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u80 Z1659 80),Z5407,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7032,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3102⟩,⟨⟨Z998,(R (R (R Z4737 u8 8) u72 72) u87 87),Z998,Z998⟩,⟨Z1890,Z5809,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z7536 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z4881 u8 8) u72 72),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2086,(R Z6464 u31 31),Z2086,Z2086⟩,⟨Z2795,(R Z7785 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z474,(R (R Z3983 u8 8) u72 72),Z474,Z474⟩,⟨(R u90 Z1440 90),Z5204,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2272 107),(R Z6810 u31 31),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2963⟩,⟨⟨Z767,(R Z4392 u87 87),Z767,Z767⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u49 Z2490 49),Z7132,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1021,(R (R Z4775 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1966,Z5863,Z1966,Z1966⟩,⟨Z2651,(R (R Z7597 u31 31) u94 94),Z2651,Z2651⟩,Z3465⟩⟩,⟨⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R u90 Z1335 90),(R (R Z4897 u8 8) u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2175,Z6542,Z2175,Z2175⟩,⟨Z2834,(R (R Z7836 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4014 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1459,Z5284,Z1459,Z1459⟩,⟨(R u45 Z2309 45),Z6913,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2993⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4580,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),Z5698,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2520 113),Z7406,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3211⟩,⟨⟨Z1040,(R (R Z4794 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1986,Z6052,Z1986,Z1986⟩,⟨Z2672,(R Z7643 u94 94),Z2672,Z2672⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z4814 u8 8) u72 72) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1991,(R Z6066 u94 94),Z1991,Z1991⟩,⟨Z2677,(R Z7653 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z187,Z3818,Z187,Z187⟩,⟨(R u90 Z1343 90),(R (R Z4902 u8 8) u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2201,(R Z6574 u94 94),Z2201,Z2201⟩,⟨(R Z2839 u87 87),(R (R Z7847 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4020 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1510 93),Z5299,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2314 109),Z6940,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z932 u86 86),Z4589,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1840,Z5705,Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z7419,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1111 22),(R (R Z4844 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2032,Z6218,Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1385 u31 31),Z4999,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2867⟩,⟨⟨(R Z590 u16 16),(R (R Z4038 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1623 u87 87),Z5361,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2356 109),(R Z7003 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z986,Z4688,Z986,Z986⟩,⟨Z1879,Z5785,Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3328⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨(R u22 Z1202 22),(R (R Z4870 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2061,Z6394,Z2061,Z2061⟩,⟨Z2774,(R (R Z7762 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨Z1418,Z5048,Z1418,Z1418⟩,⟨(R u43 Z2245 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u45 Z633 45),Z4208,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5417,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7086 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z1004,(R (R Z4744 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u109 Z1930 109),Z5815,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R Z7569 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1254,(R (R Z4886 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2098 u72 72),Z6478,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2807,(R (R (R Z7793 u64 64) u94 94) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z3993 u8 8) u72 72) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1446,Z5249,Z1446,Z1446⟩,⟨(R u107 Z2277 107),Z6841,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2973⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4492,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1779,Z5670,Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R Z7219 u31 31),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1027,(R (R Z4780 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1972,Z5868,Z1972,Z1972⟩,⟨Z2660,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2660,Z2660⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1099 22),(R (R (R Z4819 u8 8) u72 72) u87 87),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1995,Z6082,Z1995,Z1995⟩,⟨Z2681,(R Z7657 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z191,Z3826,Z191,Z191⟩,⟨(R u90 Z1353 90),Z4933,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2205,(R Z6586 u94 94),Z2205,Z2205⟩,⟨Z2844,(R (R Z7852 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4025 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z5305,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u109 Z2320 109),Z6959,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z957,Z4612,Z957,Z957⟩,⟨Z1849,Z5759,Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z7430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1115 22),(R (R Z4848 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,⟨Z2736,(R (R Z7687 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z291 78),Z3863,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1393,Z5018,Z1393,Z1393⟩,⟨(R u107 Z2233 107),Z6662,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2873⟩,⟨⟨(R u80 Z597 80),(R (R Z4043 u8 8) u72 72),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1647 u31 31) u64 64),Z5380,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z991,Z4708,Z991,Z991⟩,⟨Z1883,Z5796,Z1883,Z1883⟩,⟨(R u49 Z2578 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,(R (R Z4874 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2072 u8 8),Z6428,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2783 u86 86),(R (R Z7768 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3886,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1422,Z5053,Z1422,Z1422⟩,⟨(R u43 Z2249 43),Z6779,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2946⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4246,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1731,(R Z5556 u87 87),Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R Z7099 u31 31),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1008,(R (R Z4748 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1949,Z5828,Z1949,Z1949⟩,⟨Z2639,(R (R Z7577 u64 64) u128 128),Z2639,Z2639⟩,Z3433⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4890 u8 8) u72 72),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6490 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,(R (R (R Z7814 u31 31) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4002 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1450 90),Z5274,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2298 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2984⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,Z5678,Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z7234,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3189⟩,⟨⟨Z1031,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1031,Z1031⟩,⟨Z1979,(R Z5994 u94 94),Z1979,Z1979⟩,⟨Z2664,Z7619,Z2664,Z2664⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1103 22),(R (R (R Z4823 u8 8) u72 72) u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2017,(R (R Z6098 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2705,Z7667,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4947,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2214 43),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2852⟩,⟨⟨(R u107 Z558 107),(R (R Z4029 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1599 93),Z5311,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6973 u94 94),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z962,Z4636,Z962,Z962⟩,⟨Z1856,Z5766,Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7455 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,(R (R Z4862 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2049,Z6328,Z2049,Z2049⟩,⟨(R u22 Z2750 22),(R (R Z7729 u64 64) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z315,Z3873,Z315,Z315⟩,⟨Z1404,Z5027,Z1404,Z1404⟩,⟨(R u107 Z2237 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2882⟩,⟨⟨(R u80 Z604 80),(R (R Z4047 u8 8) u72 72),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5401,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7023,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z995,Z4732,Z995,Z995⟩,⟨Z1887,Z5806,Z1887,Z1887⟩,⟨(R u113 Z2602 113),Z7508,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1219,(R (R Z4878 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2080,Z6454,Z2080,Z2080⟩,⟨Z2787,(R Z7778 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z3975 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1432,Z5199,Z1432,Z1432⟩,⟨(R u107 Z2269 107),Z6794,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2957⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4308,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1755,(R Z5578 u87 87),Z1755,Z1755⟩,⟨(R u80 Z2476 80),Z7115,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1018,(R (R (R Z4770 u8 8) u72 72) u87 87),Z1018,Z1018⟩,⟨Z1962,Z5859,Z1962,Z1962⟩,⟨Z2648,Z7592,Z2648,Z2648⟩,Z3460⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z4894 u8 8) u72 72),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6530 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,(R (R Z7822 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4010 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1454 90),Z5281,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2306 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),Z5695,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z1035,(R (R Z4791 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1983,Z6030,Z1983,Z1983⟩,⟨Z2669,Z7628,Z2669,Z2669⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1107 22),(R (R Z4840 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2022,Z6154,Z2022,Z2022⟩,⟨(R u113 Z2714 113),Z7674,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1381 u31 31),Z4993,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2224 43),(R Z6606 u31 31),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2861 u64 64)⟩,⟨⟨Z579,(R (R Z4033 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1610 93),Z5353,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2332 45),Z6980,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3052⟩,⟨⟨Z982,Z4676,Z982,Z982⟩,⟨Z1870,Z5775,Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R (R Z4866 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2054,(R (R Z6348 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2763,Z7748,Z2763,Z2763⟩⟩,⟨⟨(R Z321 u8 8),Z3878,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1410,Z5044,Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2889⟩,⟨⟨(R u80 Z610 80),Z4113,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u80 Z1668 80),Z5409,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z999,(R (R Z4739 u8 8) u72 72),Z999,Z999⟩,⟨(R u45 Z1892 45),Z5810,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z4882 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2087,Z6466,Z2087,Z2087⟩,⟨Z2796,(R (R (R Z7786 u64 64) u94 94) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z3984 u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),Z5205,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2273 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z776 u77 77),(R Z4414 u87 87),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1772,Z5664,Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1022,(R (R Z4776 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1967,Z5864,Z1967,Z1967⟩,⟨Z2652,(R Z7599 u94 94),Z2652,Z2652⟩,Z3467⟩⟩,⟨⟨⟨Z176,Z3800,Z176,Z176⟩,⟨(R u90 Z1336 90),(R (R Z4898 u8 8) u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2176,Z6554,Z2176,Z2176⟩,⟨(R Z2835 u87 87),(R (R Z7839 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4015 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1464,Z5289,Z1464,Z1464⟩,⟨(R u45 Z2310 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2999⟩,⟨⟨Z883,Z4582,Z883,Z883⟩,⟨(R u107 Z1828 107),Z5699,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z7411,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1041,(R (R Z4795 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1987,Z6054,Z1987,Z1987⟩,⟨Z2673,Z7647,Z2673,Z2673⟩,Z3559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32275 ok32275)
