import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s10212 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 1843423) (lf 116560447045686) (lf 1161938600137375748)) (node (lf 1302559) (lf 1974385) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 3178765) (lf 105565935550622) (lf 105565935550622)) (node (lf 132506252353737) (lf 131951059927056) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 5033271307) (lf 1990885) (lf 9298086854736732602422) (lf 5033271307)) (node (lf 15302172804) (lf 1135043461982863588) (lf 15302172804) (lf 15302172804)) (node (lf 1035941177416278150) (lf 3350935) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 103367511432038938879508502) (lf 100066161770526) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9346855575561) (lf 8121098345) (lf 11007164452) (lf 9346855575561)) (node (lf 7583834161) (lf 1693419988130267224) (lf 7583834161) (lf 7583834161)) (node (lf 1062970472298791108) (lf 3318163) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16711950553) (lf 1409068) (lf 16711950553) (lf 16711950553))) (node (node (lf 1237139) (lf 68727060930605) (lf 104465416306736) (lf 1237139)) (node (lf 172631513350186) (lf 1711436586065756252) (lf 172631513350186) (lf 172631513350186)) (node (lf 53331750412305) (lf 3391869) (lf 53331750412305) (lf 53331750412305)) (node (lf 6510321749) (lf 139650191573046) (lf 6510321749) (lf 6510321749)))) (node (node (node (lf 1204359) (lf 12986944728738600517712) (lf 116561118134336) (lf 1204359)) (node (lf 10551960982613777367054) (lf 1085497268139327664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 3391773) (lf 175926223028272) (lf 175926223028272)) (node (lf 696403) (lf 123154966773776) (lf 696403) (lf 696403))) (node (node (lf 1155085) (lf 15906709733) (lf 7822320312737077985344) (lf 1155085)) (node (lf 15704875146) (lf 8121147447) (lf 15704875146) (lf 15704875146)) (node (lf 99135754527527676485877768) (lf 3506497) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023623) (lf 138549069316126) (lf 2023623) (lf 2023623))) (node (node (lf 7674566190327676371080) (lf 1117024664621465828) (lf 103365905481776) (lf 7674566190327676371080)) (node (lf 1378164161762451474) (lf 2056315) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1062970472298741900) (lf 3490145) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1007709) (lf 1687630) (lf 1007709) (lf 1007709))) (node (node (lf 10671546503) (lf 139104396091621) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 1139548161054572732) (lf 4362592311) (lf 4362592311)) (node (lf 62127843385361) (lf 3383707) (lf 62127843385361) (lf 62127843385361)) (node (lf 761941) (lf 123158724870216) (lf 761941) (lf 761941)))) (node (node (node (lf 13221798021) (lf 1013431976714764496) (lf 131954818023496) (lf 13221798021)) (node (lf 8191210140627843104910) (lf 2007157) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 21475369008) (lf 3440927) (lf 21475369008) (lf 21475369008)) (node (lf 9003002018649834406084) (lf 9298059812248247402512) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1171471) (lf 15906676933) (lf 7822347334334842257472) (lf 1171471)) (node (lf 103915728511147) (lf 16712130791) (lf 103915728511147) (lf 103915728511147)) (node (lf 7969930299079227113608) (lf 3244363) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6510288969) (lf 9371765731446508404766) (lf 6510288969) (lf 6510288969))) (node (node (lf 5704425491) (lf 1117024664621449416) (lf 1540256) (lf 5704425491)) (node (lf 1499191) (lf 1040507) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929432590) (lf 3228003) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1810643) (lf 2031736) (lf 1810643) (lf 1810643))) (node (node (lf 1220745) (lf 16980484269) (lf 1220745) (lf 1220745)) (node (lf 69823350956087) (lf 14093884496544902398014) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709085573321) (lf 86871082516496) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980386013) (lf 139652204838996) (lf 16980386013) (lf 16980386013)))) (node (node (node (lf 9731907717) (lf 1013431976446263456) (lf 138553498501216) (lf 9731907717)) (node (lf 15100813471) (lf 139104664576213) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276696404100) (lf 3162411) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 729111) (lf 116558836432926) (lf 729111) (lf 729111))) (node (node (lf 87420906365063) (lf 15638257863) (lf 9372026976508780085344) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 2039929) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 3539279) (lf 1663051) (lf 1663051)) (node (lf 14564368585) (lf 9298167906335885885470) (lf 14564368585) (lf 14564368585))) (node (node (lf 14295408773) (lf 15906726059) (lf 15570567272) (lf 14295408773)) (node (lf 2040001) (lf 17114816755) (lf 2040001) (lf 2040001)) (node (lf 1712209) (lf 3449251) (lf 1712209) (lf 1712209)) (node (lf 1728667) (lf 116560447045686) (lf 1728667) (lf 1728667))) (node (node (lf 10671579275) (lf 69826572574799) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 1148555359906676926) (lf 8523341855) (lf 8523341855)) (node (lf 14027399313) (lf 9371657637358869921808) (lf 14027399313) (lf 14027399313)) (node (lf 794719) (lf 138554572243056) (lf 794719) (lf 794719))))) (node (node (node (node (lf 1106053) (lf 1827023) (lf 136351656640566) (lf 1106053)) (node (lf 1288081172555022350) (lf 62129856946281) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 139650863194294) (lf 3293453) (lf 139650863194294) (lf 139650863194294)) (node (lf 123709085524113) (lf 138548129792016) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 10403029131) (lf 133056612319460) (lf 8265096208204882935862) (lf 10403029131)) (node (lf 3288653861) (lf 1135043461982863572) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 3375425) (lf 1646665) (lf 1646665)) (node (lf 1777863) (lf 116558836432926) (lf 1777863) (lf 1777863))) (node (node (lf 26939175854093) (lf 8121032777) (lf 11141382182) (lf 26939175854093)) (node (lf 62126769446929) (lf 16712130805) (lf 62126769446929) (lf 62126769446929)) (node (lf 990906280788394124) (lf 3375457) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1843417) (lf 1490998) (lf 1843417) (lf 1843417))) (node (node (lf 1302679) (lf 13429734148749317144620) (lf 12752224318) (lf 1302679)) (node (lf 12886450348) (lf 1711436586065690716) (lf 12886450348) (lf 12886450348)) (node (lf 62127843434513) (lf 3416479) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389402717) (lf 109964048269376) (lf 8389402717) (lf 8389402717)))) (node (node (node (lf 1204363) (lf 1585320401457348696) (lf 123158187999296) (lf 1204363)) (node (lf 105014166282383) (lf 7852679219) (lf 105014166282383) (lf 105014166282383)) (node (lf 21475369022) (lf 3490077) (lf 21475369022) (lf 21475369022)) (node (lf 1745107) (lf 131951059927056) (lf 1745107) (lf 1745107))) (node (node (lf 1140957195) (lf 16443580645) (lf 8265042170506912530496) (lf 1140957195)) (node (lf 1417261) (lf 8523800679) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 3522881) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023575) (lf 7379517371482252951582) (lf 2023575) (lf 2023575))) (node (node (lf 7674638256168252850316) (lf 1080992019110461640) (lf 103366039699506) (lf 7674638256168252850316)) (node (lf 12215279762) (lf 8523849851) (lf 12215279762) (lf 12215279762)) (node (lf 100949364644900102929465414) (lf 3514795) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 680011) (lf 1736788) (lf 680011) (lf 680011))) (node (node (lf 12282224791) (lf 132507057823917) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 1139548160517701820) (lf 4362592287) (lf 4362592287)) (node (lf 62128917192721) (lf 3408255) (lf 62128917192721) (lf 62128917192721)) (node (lf 1024093) (lf 138552290541646) (lf 1024093) (lf 1024093)))) (node (node (node (lf 9597689991) (lf 8302034753247350751392) (lf 139651399532616) (lf 9597689991)) (node (lf 8191210140627843072142) (lf 68727329415253) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 3473695) (lf 1613893) (lf 1613893)) (node (lf 8117540287063797563540) (lf 1294366) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 17043571204103) (lf 16443547845) (lf 8855365002464456196160) (lf 17043571204103)) (node (lf 103915728511141) (lf 17114783987) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 3342667) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8120967257) (lf 9371846796239801221150) (lf 8120967257) (lf 8120967257))) (node (node (lf 5704425477) (lf 7315742795) (lf 12751994942) (lf 5704425477)) (node (lf 12819292327) (lf 17114833147) (lf 12819292327) (lf 12819292327)) (node (lf 131405666967751) (lf 3178861) (lf 131405666967751) (lf 131405666967751)) (node (lf 1810635) (lf 2064508) (lf 1810635) (lf 1810635))) (node (node (lf 1319049) (lf 1957999) (lf 1319049) (lf 1319049)) (node (lf 69823350956063) (lf 14093884496544365527102) (lf 69823350956063) (lf 69823350956063)) (node (lf 114912858284177) (lf 86871082516496) (lf 114912858284177) (lf 114912858284177)) (node (lf 1810645) (lf 131956428636256) (lf 1810645) (lf 1810645)))) (node (node (node (lf 13490069641) (lf 1594336947366314084) (lf 139653010145376) (lf 13490069641)) (node (lf 123705863954577) (lf 139104933028053) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302198343) (lf 3309875) (lf 5302198343) (lf 5302198343)) (node (lf 778263) (lf 131951999451166) (lf 778263) (lf 778263))) (node (node (lf 113810124972175) (lf 16040911047) (lf 12617580552) (lf 113810124972175)) (node (lf 1450033) (lf 1693419988264583272) (lf 1450033) (lf 1450033)) (node (lf 1486246156383641610) (lf 3424599) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16711885013) (lf 9371954882630858309662) (lf 16711885013) (lf 16711885013))) (node (node (lf 116558232961156) (lf 16040943787) (lf 16375873652) (lf 116558232961156)) (node (lf 16644571318) (lf 17114816747) (lf 16644571318) (lf 16644571318)) (node (lf 53331750412361) (lf 3506553) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056395) (lf 123157516910646) (lf 2056395) (lf 2056395))) (node (node (lf 19059081228) (lf 140203907735787) (lf 19059081228) (lf 19059081228)) (node (lf 69823216672799) (lf 3252619) (lf 69823216672799) (lf 69823216672799)) (node (lf 16175079633) (lf 1179664) (lf 16175079633) (lf 16175079633)) (node (lf 778319) (lf 139654083887216) (lf 778319) (lf 778319))))) (node (node (node (node (lf 1138821) (lf 2089183) (lf 109964048269376) (lf 1138821)) (node (lf 1288081174635470870) (lf 132507192107241) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1144019871287656606) (lf 3293461) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 132505178546321) (lf 139647641436176) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 13624254603) (lf 7852630117) (lf 9298167919530025418806) (lf 13624254603)) (node (lf 1342130966025822218) (lf 1135043461982748884) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 99135754527527676485877828) (lf 3408193) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023641) (lf 123155906297886) (lf 2023641) (lf 2023641))) (node (node (lf 44531361898505) (lf 136905372803303) (lf 103365502828586) (lf 44531361898505)) (node (lf 132503030833297) (lf 16712114409) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062963874826322060) (lf 3408225) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1777865) (lf 1572928) (lf 1777865) (lf 1777865))) (node (node (lf 1499287) (lf 13429788191944845590572) (lf 129755123646526) (lf 1499287)) (node (lf 16913006781) (lf 1711436585663037532) (lf 16913006781) (lf 16913006781)) (node (lf 62128917192777) (lf 3506557) (lf 62128917192777) (lf 62128917192777)) (node (lf 794717) (lf 123158187999296) (lf 794717) (lf 794717)))) (node (node (node (lf 80273610948740) (lf 1585320401457348688) (lf 131954281152576) (lf 80273610948740)) (node (lf 8191075032088930599054) (lf 16846332147) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028272) (lf 3359007) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990867) (lf 139647641436176) (lf 1990867) (lf 1990867))) (node (node (lf 3020038157) (lf 15638241445) (lf 8855337980866691924032) (lf 3020038157)) (node (lf 59926403964965) (lf 8523800631) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 3547567) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076798002143725928598) (lf 8264961087021922041886) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 3422724115) (lf 1117020816129425608) (lf 11946688562) (lf 3422724115)) (node (lf 16241836211) (lf 8389615723) (lf 16241836211) (lf 16241836211)) (node (lf 100948774286038799349235726) (lf 3539297) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1007691) (lf 1835104) (lf 1007691) (lf 1007691))) (node (node (lf 1237141) (lf 16980517101) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 9335178535360133824700) (lf 8523358271) (lf 8523358271)) (node (lf 15101206735) (lf 3506559) (lf 15101206735) (lf 15101206735)) (node (lf 15101305045) (lf 139651802185806) (lf 15101305045) (lf 15101305045)))) (node (node (node (lf 13355835527) (lf 1013431976714764448) (lf 131955220676686) (lf 13355835527)) (node (lf 10805829777) (lf 68727597867093) (lf 10805829777) (lf 10805829777)) (node (lf 14295834821) (lf 3490079) (lf 14295834821) (lf 14295834821)) (node (lf 9003002018649834406036) (lf 100066161770526) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 43432789811215) (lf 15369543845) (lf 8265096213702441074752) (lf 43432789811215)) (node (lf 103915728511117) (lf 17114783975) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769480) (lf 3359055) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8120901705) (lf 9371873817837565493278) (lf 8120901705) (lf 8120901705))) (node (node (lf 1243039678052057092) (lf 7315742763) (lf 1044949473497514064) (lf 1243039678052057092)) (node (lf 1581239) (lf 16980599027) (lf 1581239) (lf 1581239)) (node (lf 131405532684431) (lf 3482023) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056413) (lf 2080894) (lf 2056413) (lf 2056413))) (node (node (lf 972865490509791368) (lf 69826572574827) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228309023) (lf 1148555360443678942) (lf 4228309023) (lf 4228309023)) (node (lf 132506252353743) (lf 6715326490739862650896) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980353237) (lf 138553498501216) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 900799099506311300) (lf 1892581) (lf 139654083887216) (lf 900799099506311300)) (node (lf 15100813457) (lf 136905641205973) (lf 15100813457) (lf 15100813457)) (node (lf 13893181639) (lf 3359035) (lf 13893181639) (lf 13893181639)) (node (lf 974919) (lf 138549069316126) (lf 974919) (lf 974919))) (node (node (lf 927820697673220230) (lf 1908841) (lf 104463000387596) (lf 927820697673220230)) (node (lf 35737416605713) (lf 1693419988264583256) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695947) (lf 3359067) (lf 1695947) (lf 1695947)) (node (lf 1777877) (lf 9298239963929923944478) (lf 1777877) (lf 1777877))) (node (node (lf 1237015) (lf 16846250155) (lf 104464611000356) (lf 1237015)) (node (lf 4228276267) (lf 2072701) (lf 4228276267) (lf 4228276267)) (node (lf 44535523123217) (lf 3187075) (lf 44535523123217) (lf 44535523123217)) (node (lf 2056347) (lf 131953610063926) (lf 2056347) (lf 2056347))) (node (node (lf 19059671060) (lf 140203907735783) (lf 19059671060) (lf 19059671060)) (node (lf 140200686117023) (lf 3318163) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101206673) (lf 100065222246416) (lf 15101206673) (lf 15101206673)) (node (lf 1040479) (lf 139654889193596) (lf 1040479) (lf 1040479))))) (node (node (node (node (lf 1138823) (lf 1826975) (lf 113262583201856) (lf 1138823)) (node (lf 1288081174635470862) (lf 1085498367919587504) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 3375389) (lf 1581121) (lf 1581121)) (node (lf 132506252353681) (lf 100065222246416) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 11476787339) (lf 7315693605) (lf 9372080996614564446262) (lf 11476787339)) (node (lf 15704883371) (lf 8523817079) (lf 15704883371) (lf 15704883371)) (node (lf 99135754491495030974873608) (lf 3440961) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1827015) (lf 136350046027806) (lf 1827015) (lf 1827015))) (node (node (lf 6493974569610265067656) (lf 136905372803301) (lf 11409817642) (lf 6493974569610265067656)) (node (lf 131954281685136) (lf 1121531563521933528) (lf 131954281685136) (lf 131954281685136)) (node (lf 1062970472298791052) (lf 3440993) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2040025) (lf 1638472) (lf 2040025) (lf 2040025))) (node (node (lf 10671546515) (lf 139104396091627) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1139548161054703836) (lf 1564735) (lf 1564735)) (node (lf 53331750363153) (lf 3359103) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389369941) (lf 138551351017536) (lf 8389369941) (lf 8389369941)))) (node (node (node (lf 1409392645) (lf 123709622460577) (lf 138551351017536) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 9224480056519836713138) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 3408159) (lf 175926223028272) (lf 175926223028272)) (node (lf 1744981) (lf 9297978747454954586128) (lf 1744981) (lf 1744981))) (node (node (lf 9887652990688889487364) (lf 16443613413) (lf 9371846814931498893376) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 17114800375) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 3424585) (lf 128107668906181) (lf 128107668906181)) (node (lf 6510288981) (lf 9297978755151535980574) (lf 6510288981) (lf 6510288981))) (node (node (lf 1220629) (lf 1117024664621465800) (lf 104466222415934) (lf 1220629)) (node (lf 133053122240658) (lf 1024123) (lf 133053122240658) (lf 133053122240658)) (node (lf 100949364644900102929465358) (lf 3162467) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 12765696389844770111562) (lf 1966192) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1319061) (lf 139104396091565) (lf 1319061) (lf 1319061)) (node (lf 35738356211743) (lf 14093884496544902529118) (lf 35738356211743) (lf 35738356211743)) (node (lf 14027448465) (lf 3539327) (lf 14027448465) (lf 14027448465)) (node (lf 1843421) (lf 138552693194836) (lf 1843421) (lf 1843421)))) (node (node (node (lf 1122313) (lf 1013431976714698912) (lf 139651802185806) (lf 1122313)) (node (lf 12953329823) (lf 68727329300565) (lf 12953329823) (lf 12953329823)) (node (lf 15369674949) (lf 3522847) (lf 15369674949) (lf 15369674949)) (node (lf 974937) (lf 109961766567966) (lf 974937) (lf 974937))) (node (node (lf 87420906365067) (lf 16040927463) (lf 8855392024062220468288) (lf 87420906365067)) (node (lf 130304812916909) (lf 17114783927) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443753096) (lf 3457359) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15101272277) (lf 8855446048566051340318) (lf 15101272277) (lf 15101272277))) (node (node (lf 14295408787) (lf 7449960523) (lf 13959954512) (lf 14295408787)) (node (lf 2039991) (lf 16980599019) (lf 2039991) (lf 2039991)) (node (lf 8781650092566125297862) (lf 3424633) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1810587) (lf 113261912113206) (lf 1810587) (lf 1810587))) (node (node (lf 10671579283) (lf 69826572574823) (lf 10671579283) (lf 10671579283)) (node (lf 8523341879) (lf 1148555360443547838) (lf 8523341879) (lf 8523341879)) (node (lf 15101206729) (lf 9297870661063897497616) (lf 15101206729) (lf 15101206729)) (node (lf 2072797) (lf 139653010145376) (lf 2072797) (lf 2072797)))) (node (node (node (lf 2885787659) (lf 1925349) (lf 139654889193596) (lf 2885787659)) (node (lf 15101075617) (lf 139104664461525) (lf 15101075617) (lf 15101075617)) (node (lf 13490512007) (lf 3391803) (lf 13490512007) (lf 13490512007)) (node (lf 974871) (lf 139648580960286) (lf 974871) (lf 974871))) (node (node (lf 1187857) (lf 66528037642313) (lf 12617629710) (lf 1187857)) (node (lf 4362477585) (lf 1693419988264484952) (lf 4362477585) (lf 4362477585)) (node (lf 1663115) (lf 3391835) (lf 1663115) (lf 1663115)) (node (lf 15101272265) (lf 9372026940224896368670) (lf 15101272265) (lf 15101272265))) (node (node (lf 3691241495) (lf 1941613) (lf 104465013653546) (lf 3691241495)) (node (lf 172631513350194) (lf 1711436586065756268) (lf 172631513350194) (lf 172631513350194)) (node (lf 62128917192783) (lf 3375485) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224371956932425629850) (lf 138550679928886) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 19059671052) (lf 140203907735759) (lf 19059671052) (lf 19059671052)) (node (lf 140200551833759) (lf 3326211) (lf 140200551833759) (lf 140200551833759)) (node (lf 16174948497) (lf 123154966773776) (lf 16174948497) (lf 16174948497)) (node (lf 778271) (lf 113261912113206) (lf 778271) (lf 778271))))))
set_option maxRecDepth 524288 in
private def p10212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23a14fc16d042109a606e844684b30c0c10541cb8366082a0d0c1f504d20a7c1734025804a082a0a6c313066e0c440ff8035023606840e5814c837306dc0f6821480f306e412c4069847a0afa006c067001a019c049809100d201e2099c17902650ad61b482b480ef0ab41b2406780ee019c047445b868e082a0dfc0fd02e5060e0df8183040506060df818104050886110845a842f05d410b448583d601fa23ac16b041911be0f2807c88db119c1a2830900f909461ad82e08277094409d4025804a0d0a104c1e104110da61478466867303d41a1821d05690af615382bc84e70a640b9827301ce0ce40a8433180be0cc21b1c2cf039d0d7617f82be86730ce418b80868543091c105428d851a0a82151c30906b60a8a118c2470419086e08c8231028d048610d812084a7094c0e7435985a60bd6157829880030bd4000435780ba020a1a7c0f505690d06089829105b503fe07f808e867f067c15e42ef839a0bba012c21d00490c760db831c867b0a9c17842d585220b5219dc11b02990cce0e08202854b0b2c17842a3893e0b82110c2a504420a8a198c2d101ea11b2190c1eb04f9045e08b82da863b07b410841f983f211d218cc0f908dd059e0fc816683f707e4249408783fe021a0a6c1fb029908360fc820c85e307f4178408383fe020a044c1ff01110bce0fe82f285df07f4177415183f605420a5c1fb0295053e0fd814e83430d640d042ff86b20d5a17bc36305ed073e1b481ce85f30da418e42f586420bd210dc35d069e086a0e7c33d039d0bde19f81ce83430cec0d0413b866204ea17ac3330275000617f8000856b017c042c1ff010908260fc8208832306e40f981908493018c0474219840a09220bec20102f9085e1008216842b080410a42138402084a108c2010421064e0c581928407080410c41578406055a14cc20505e905de10282f88127081c049408d840e0232047c207011d0246103809082e7081417b4135837e05da030c06100e9047608e8173026909ee09e814684930ad41a04239853e0a6413d403983d601f201bc2010909003601b8039001908ae0998131045608e4124420b83f2082a16bc2cf06310b56027848a84470b5c16a8222865f0d6419744ad81ae0402255c2d101da08dc0cb8470893307f41688498846f07940fc80ed046d0c0e18182be89530b440fe80f7055a0bc224bc1e505a203e41a8c3510332065c236424b840e03fc125430d83fe125a087c1ff021e0c8c193836906b20c341ab8085033e0afa253c309064911ae0f881c3040211aa252c11b025106560dd819481f7013c03e402583fe03ec01244a3826e116219ac369066912860f88229840202640e18214831b0b1c0c68228893f072403e4195831606520c8c18b032109660c58258893b07e424e42b183ee09b4173424585620914163434b83ee0b9a0cac29b03290d261a4834b0652044224ec48109250bf60ff82fc89370d6c192446d83fa11b2238c1fd08e1124614c822286cb07e40f182cb09210c2e185834b06c911b6236808489330a9c0768470892f0c540424285850a0432247c201091d0c660fc81b303c60c6218fc363063d0d5623f810e865b0a4415e432b865a0caa19bc355066d1256136817f028d06c60ff80fb0361124e0d981e504151246178847b0415123e0c38216890f06d411f82be890b07bc235c17b0421099e13382d705cd06c6165846b0049059e0d88167041106560fa819488eb0c8c194836906960c341a48487010908ee0c5823a862f0cb418b417d83de05f4109446b88d611d217ec2fd01090d86165836086cf0b441b0c0f106c211da142c28506cd11f610280fd011e077417b428f890a0c320c6c18d05b20a3a18ac31508fa0432246c18b03e60652245c18b0329064608a8190891300a403f404780fe00a402342db83160642123c34b069108de240820a8453091c16d40a1846e08a405044878332082a13ec2cf05c109ee13d827d04450d460fe8350890b0da41a1435184160d0c1b4830d06ce0d42239c20108e5120e2338481821611fe1a4847d86960ca223dc34308f30da41b3447783fa0ab407882f088eb07f415680fb05e111ce0dd81ed042911c6178836186ce0da4191810a84cb0ab40788264860b0804182435b86c60d821a9c1ff01d60212132c1fd05960994178836106c60daa1a8c085033e0bc2182c1c106090d0611b82f486330b84105847106c10b6e1578205048a088c16d827b05e90c261b18308860b07c410a430386920d2c1ad430181de11a417ec10b061a0a161b4832284cb0b2c170426388d201f41868369060d09660f981150325092e15b82f6841f096405341a584660a820d1c1a3034a083a11dc1ed032908d612a8264823f047c006415581d603a41d040a1850a092a008c011046a0282090c35304c5005600a8155047604820a4c1490601015602a82fd060905261ae8318828b05240e9814485f70d04181425185f60d4410d424f86320d741a9421d86d20c32107c201041e0bd40ed8156826f094410e824e825f08040c581b7035904ae097812b035901e603c800c826704dc0d1813288e30d8c1a2419b833e066c1784177840205dc0f7821084b7096c054446f83fe0b44043846d85e211ae18a834b06d911a60ff80ef0049119e0fc81af03c2082a012c05f0109008e011802503bd) (ReplayFast.packedGroup 6 0xbf2099c1c7055e018c1038099042a07440ea81d7035a0bd400a808c800f0264003413183de084a06fc2cf01bd04660cb82a080970ab4078804a803b04641a140078386080a002c007000a0072064c28b019104a604d81828247027410a409f813e0852056c45304d21132005c0ad04690026004800b0079047e0fa81a109220b9a08ec0050079046619a8479022101a60f5830906b600e413e804f00d1029e12e80a6822f07d416982e6822305440a7819d05dd043e0788285053d034e077805f061902ee0c383328153030c1a48474810b0d3c14784b0810703ac043407183c6005a032c29d0376045a030c1e3062901660ae814c80af0a6c0c8404988f208741688084808f05640a3402384a20c9200dc2cb05c50066118836c802f0b3c13082e28023011c0be840b00ae01840248019002e006c0da8123004607dc02382b9002204dc121840d02ca10242338059068e05bc19784a5080d004600c81f702fe09b4032814503b604fc008811904660bb407180c5015101860248071037a1234148806080cb07dc24a4061803606d4121833f03ca116a024c17d021e006c05d817f003606d40f2820b06860d1c10e82ff00ae01240188083033e047202bc1e5003606d402b40598246115410d816502b604f4219405784160d14184848880370ae406d805701a60714032801b00ea013c0be8047081610240f0846c80af015c0de82b90456015c023805880af0ae406d8047004607dc0bf826d00ca0c4402b811f054e06f40be8061047a04cc21581b303ca0442030c02303ee05fc1368065062206f40308047004607dc0bf826d00ca0c4402b811f054e05f421581b30251047e0de842f00c3006c08a80610262050409f811e80af0b4c15b82990472015a094c1e504b1047612182be8223082c1a2834706120bfc19681f506ae122a087c04707c9034e02383e28177048c25a40a385220af2025c47103a6042a023c14302460ae412184a3028606d412180d3009603cc011811d01460fdc0ac8143048606d40f281fb06860d141a3834d043a0c2417f832f06560afc0cf819d010604a40188017008d012e0798023023a028c1fb8143048606d40f281fb06860d141a3834d043a0c2417f832b057e067c0418031022202ec02540d382160bf40d283268147050c01182d30572036c121845904320adc0b980e701a6110c0da81230572090c22c810f049a028c1168440828705f40a14047808e044207dc0fb0915050e0c28143003605e418080eb038a0bf4085805d064a0c9c03a830905fe013c03e821f03d20a440c8842282f303ac0e2801b00ca01d4027810b06460c9410e8309010e01ec018802902f201220fcc10b054e11c40e9c3250612127a0d3c0eb03f20fca0c2c3e9028706cc0e9411d83e2123a034c291042d011e05d804680af0b4c158402387ce0ae40118295031e0882011c28d02fa008c21a81b303c60d741a18345068e087418482ff0912015c21b8069096a10a2034c17d086a06cc0bc801b038a115c024815f006210c4041811d033e01a202bc023051a05f421a81b306ba015c214834705fe103c15d4057868a0c240e283570309008e15c802300ae0a3425b4059857204dc120842c804705e4011405780ae0ae406d402380f20164011405782fa0a341f2828d02fa06f415c817f00ca0c440118057036a050c1ae834705fe0aea0a1c291091a102c027835d068a0c242374057851a1012011c1bd03e6062c03c8115003608bc02b8131034e047c011813f02850d5e027846e830b0d141848343043a07ac00d818500ea00c41ab44b7896a0f8a1f3c28d07cd06160c28489009112d615c813704861162259c29505ad050e0bc81150285129e08684a700fd012e025807e8437086c0a141a383460e0a249c30107bd079e0f38303852a09f213fc30107b50156026805483a703ac181405580aa0c6a0d4c0c3006a124a0abc0eb093502e605c827f02ea074c0ea815703520a62025c029009512c60d9835c8577090c15d4133822a006c099422b8322045400d817904550ffe18583fe89370b3c24d82e08617030c01a82e4842705b4109428d820e0c2a117c1db03aa064408a828d045e05021aec1e304150cfe17f82ba843f066419f4125824a030c10f41a5833e0d720c9c193034a122a185c0e508a10a26185807e847f06141444125847e06d417f8125033a121a257c0c102210fce075810a8683030c1f942c1820205ca11dc0eb0476066417e423b81d6042c17e823b064d09ae061811084770bfc19f421f864e044210bc1b70475049617f832f05820d0409241a381860fe205cc27f02ea085c0d182108153087c13580a901710906120845886c707fc1b14401852a100224dc49b02190d46076828506a1124e07582e4881f103c14a840880c306f402b8060890303ac24042bb8576065c160448181d203b41d8429f859611da07fc1ef053d023e031808e80d701ac07f42df836e0b7a1a8c2d101da0cf218ac2cb01e60d42172c315010d0b6e0db81ed05b5021607c82f1033e021216fc1ed0325072616f81c905c9095623d84a8814b0954052433184f20faa12dc2ad0661009e013825a841306bc1044365855a06bc1b24215838608520bec1c3013a05f2223c1bb03ea0a6c16d436989520f5a188c1bd0032016403a430383ca1204105408f812e)) (q (ReplayFast.packedGroup 6 0x35c00a81af046e001c05f814f02c2105c0fb826d027a002a00ac4a10799001e07483e0800b12840038005071206bc11b4005820e0012003c107070a001603181c7040e025406b81030492024c03381d703b20774065800704de031400282e6800f038c053844f01ba112a002c2c3058a08fc0d68015050d000e000818f0032018c04c822903ae023400381750302026c001800500e9006606b800f07aa00641e98467068611e414f83c2803310641b083da801707a4253814f0052011a000c3cf00020064007801f07aa022416e802501ae002a012c0d7005900761c9801d00920c8a00fc001094200661e78019001e0f541e680d7035e07a41c980250785006600783d5079a035c00c401d82f602ea00cc467068611e40f481070206007400f816b00320f0a00ec063012a024c018803b003a0da2015c0d707b5002e0618107020a1204015846108c602ac05a80b3016e02c421e845d08ca002c22f402b83d200e41d080f30041002e015800b014900b61c6838704b60dca00fc38709520e3200dc0f30905005e0798142800300041fc8001001e07a40c482cf07f607f40768033005a006c00b817a8037056c086849b06460c941498479039e0d6c152825700360aac0424001803e070400b800f0002068c1fe80ed02b60434198832300920e7404c81308003000401980c3059607f40f4818901da056c24d84a7021a09d413b827905260a5c01583230276073a019c01706f5000600f8017001e00f40198001073d00ce06181070132031c07284488003030c0f4818903fe02f407580ad00a6014408682e5061600ac191832500660d6c000403d802e003c1c2403981e2008601683c0803f035c0078017003e0fe4010800f002e007c1fa8383007207a4047403981e20f7a010c00f002e007c00783fc803f0f5400f83dd053e043c1b6824708ce052200fc01f0186043c1e1401f871206bc01e8386802f035c0078017010602740838105090203942274017802e007c04180d70042125c12d842480430ee41d7825508cd007e00b800f0106007c01081b100dd008606b80c8803f07a401f80ed0182007a00bc00f083e003c0418017087200e41df4017807e003c0f4807101d6005c05e805300a201dc03f841b08ce00841a240718776119c1a1834505f20c241ad8071019e035c1d840cd86020f82064c3b707ba0efc1de80f106c902be06880e305d1003e00783d0810702541464021859e07fc0f48189063e0d6c17b80df01c209f41718021019202bc066402f843a020a00bc469061e0d6c00b802e81ef05b413d400f801e041c043818f095a03d60e382af040a018c0998099000e08a4094817103a2075c0d6808d025a000c03a4039807201be06b83dc801f0f34083800f055e05940b9400180de07a40c4800106c5007e167810d06460c9417c830906b6038400b801e81a309c41a540cf81d2007c16780e0817b03ac03b807c815b03ac2534035806a046c0ae827281530134125402d805a02f4253409183ca069a047c0a908e9009e07e808f012211f403381dd056e0acc0678177004e02b2053c0a7088903360a6831a81730c041ec40a981860d5203ac1c30132018c03a406580ca088a053c20f014e0baa04fc0f70785021e157804d02e502161128120805f0b3c07a8469061e0c7c070835b0612034c061801e8013013401740038012000a037c2cd04a60b8a035c1eb054501560f582890641013602a800f03ba023c03580d905a6021c03783a705ae12c4026813e80df0364037808507a1021e06a800e80df100c16b84b1009a1002035c00f03aa027c1e6400f801e0f1202ac2d307a5003e16983d3001e0b4c08380e500aa075411483cd03c60f3c228809501520dea007c2d3020e0394007805503aa08a41e681e305b203341e180e9093a11441e88095038e05141bd8291017e126a02ac00f02aa041c08082d3020e0394231404d83060d12007c00f01ae0f42007c1dd001e01ac06b82d305b2075404c806f02f20f3425983ca801f035c1e881eb02fe0344164808706120c7c1ad80df06060b8403e8485009a003c02a80c8810f05fc1a281fb064a0c3c0838393079a021c008810d02f60dec05c80350791060e0de816e82ff03ac1c9417b86f6030c1e74179837a064a011c02304d505be0f582c903aa0c241ad807d05aa0b8208cc10b08e20464194414986820dfa00dc1eb0035024607e809080cb07cc03240138386004a047c0fd011d00e607482b480330064254402f855e0b0200fc2cf03d6121401c82e3001e007c0178149014905960738482823b070401b40778612016e192810a807b03c403b401383e20842001c05b00060472002c013000a00f20b1c2d1067a11ec0e5415f88f20c2424f8476803b057c13c801c82b70b440ad411182c603cc0888035010d056e14282f2817703b4086409b813602ea0acc1ef013d02460498091035607740df415182f60c720a7c10908fe0822005c227049e002a008c09d0021053617d802e82230c5c1b78313066e00d413c8110828f0dac18782d103360d4a00ec01d04110516157818c82870c34086819f06460c9423c8309093e0bc202fc29b00bd0506183830908f20d1417881970415022604e830480bf06e4037821680b30aa402f80f5036a00d402c8088827f0ea414a83a2826f03cc1658471033e) (ReplayFast.packedGroup 5 0x1c1cd400982d20022007c3510005003624c800280030ae4000400b81f2051a002c1b902a20012003c0f3000607e4085800b05f9001600383f9000e0264002839a8017013c1938199042e0bfc0514009800607b40db8124800f001c04c809d036e002400580eb061603fc1f5400b8132001c1ce400980060ddc07583f304760bf41938291033e0bfc16d8487022a0e42003c069064a09ac0348325013202741f98370800b01a4075805a80070f44000c005023a035c00280010006001c00483dd08d2087419180ef03da048c1c080bf02110026180800900160034061800f0222070400b804f032a03fc210400f80be109a006c1ed0246017c1c7400b80560f7a004c301001204dc1f0400983da0abc043804d05320c7409180e706fa030c185830d00ba04bc0a983d6800f0e6c1ca800700be0e72003c00903da070416e80070522003c0058123003d002e0f581ed04d6008c1918325064e073419a830906b601ac197807f0392013c014825f05be01e4089800d0765001e0f582dd03da080410b82db009e044c0be801f0186001c08a802504d60c8c1928327066a0c241ad832f001601ec24f801900520b8c12f800d801a03dc1da400d82d2046c19d814b00820a0c093400181ae000405c800300020e62002c005001a006c0dd829b048a07d4133826d00ca047a006c0d70006001400083cb005a00340ca804f00620f742378309064a12ba018c1e5032a013c131400d806200341ca403180560e7a016c02b032a013c13f83ad00960eea015c447032a0a6c0dd818b040a0abc1ac8117058e01b409580a0803f0dd41bc836106ed001606b8005003e00ac0308492805704dc1fa401f800a000c00f80cc800b035c001801f000a000c1cf8481073a07941658118800b00141dd402587660d841d5401f81ae002608380088007000c25080030002026423983ef01ae03d41f8836107b1005604c81b880070004001801f004a0f2c0ca804f002900961b3802a803f000c255800300560d8420c400f83d60992003c0f1001e0432001c0070002041c00f83cb000600940f28195009e0e3403e8309068a015c0b38412804b041c1e5800307ed007e1ea8007079a021c1bd80e7020e0394146808b087e0794085832900e6091c21d80450419006e00083ca8033062c09c816f03bd005607681e505a2050403e400f8646057c192400d832a013c025400b83ae03ea003c001020e018c04a8083000e0f2c18880d7020e040c00640078796000e14d81f705a602ba000c3d100020474007800300160f3400d80068017035c24084830749001e00783d4800b0ee41b083ac800700040078003000a))) (q (q (ReplayFast.packedGroup 3 0x70c00b400b800e12841c9400980060a9c00583190612010c03f400780060024083801106f60f4c004800700060a540f481e702ae01541af8043005d00261e980070726000c14a8005000202641104007879600160018107000a006c00a4005800a00fc0048081000e0a0400e4007800e00160018107002a00441bd8015000a06dc075830b01fe0f22002c135036e000c08380150022001401b838a800b06dc0028003002a005e01b80ff0822107420a82d300b200d415b83dc802b0064004c135002e002400a4017836e00dc00b401b80220dea00ac015072d006600a81ed02460dc200bc0150735001e0db8037002a) (ReplayFast.packedGroup 2 0xdec0058007000a0f2c0f48009001d001e1bd800b000e005c00980150186034c09a816d05a6006415b83c9006a0f1a00cc08102aa0ffa00bc017002a030c00283cb03d2002c00c80eb004100660f4800b000e07c413880f7005202b200bc01507da06a40054015802a0e042358006802b002c0018007026a)) (q (ReplayFast.packedGroup 1 0x25c031802701aa00140f283d5013e058a002c0d907a1000e1e28001800202440014001872600341ea80a90002041c06d4003879a000c083800b0022) (ReplayFast.packedGroup 0 0x83c502b20f340018007000a03541e1833903f5001e1c98001078a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10212 : (runProg 5 (evenMask 217) (s10212,get4 s10212 0) p10212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h76 h78 h84 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u14 := (R (R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87) u90 90)
  have u20 := (R (R (R (R (R Z5327 u23 23) u26 26) u84 84) u87 87) u90 90)
  have u29 := (R (R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90) u93 93)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s10212 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u109 (R u107 Z2409 107) 109),(R (R Z5592 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z724,Z2840,Z724,Z724⟩,⟨(R (R Z1619 u87 87) u93 93),Z3372,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2092,(R (R Z4822 u23 23) u87 87),Z2092,Z2092⟩⟩,⟨⟨(R u1 Z201 1),(R u113 Z2508 113),Z5691,(R u1 Z201 1)⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R Z2994 u90 90),(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨(R Z1833 u97 97),Z3613,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u43 Z2225 43),(R (R Z5235 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z354,(R u20 Z2646 20),(R (R (R Z7306 u16 16) u64 64) u128 128),Z354⟩,⟨(R u20 Z1219 20),(R (R Z3078 u28 28) u64 64),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u102 Z1990 102),Z3756,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u107 Z2274 107),(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z2749,(R (R Z7666 u64 64) u128 128),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R Z3181 u30 30) u64 64),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨Z2058,Z3874,Z2058,Z2058⟩,⟨(R u45 Z2330 45),(R (R Z5531 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2457 u16 16),(R (R Z5611 u26 26) u90 90),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R Z2892 u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z3452,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z4833 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z247,(R u113 Z2549 113),Z5755,Z247⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u43 Z3009 43),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z1862,Z3618,Z1862,Z1862⟩,⟨(R u107 Z2238 107),(R (R Z5245 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z401,(R Z2676 u84 84),(R (R Z7334 u16 16) u30 30),Z401⟩,⟨(R (R Z1278 u17 17) u26 26),Z3105,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨(R u102 Z1995 102),Z3762,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u45 Z2300 45),(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u107 Z556 107),Z2771,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1573 29),(R Z3207 u128 128),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2068,Z3881,Z2068,Z2068⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5554 u23 23) u87 87),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2482 u128 128),(R (R Z5621 u26 26) u90 90),(R u65 Z71 65)⟩,⟨Z774,Z2946,Z774,Z774⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z3463,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2202,Z4874,Z2202,Z2202⟩⟩,⟨⟨Z300,(R u113 Z2554 113),Z5768,Z300⟩,⟨Z1123,(R u107 Z3033 107),Z1123,Z1123⟩,⟨Z1885,Z3665,Z1885,Z1885⟩,⟨(R u43 Z2247 43),Z5257,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u14 Z466 14),(R Z2680 u84 84),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u14 Z466 14)⟩,⟨Z1360,(R u45 (R u29 Z3121 29) 45),Z1360,Z1360⟩,⟨Z2021,Z3769,Z2021,Z2021⟩,⟨(R u109 Z2314 109),(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R u102 Z2780 102),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1579,(R Z3234 u64 64),Z1579,Z1579⟩,⟨Z2080,(R (R Z4770 u23 23) u87 87),Z2080,Z2080⟩,⟨(R u109 Z2358 109),(R (R Z5576 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z2486 u128 128),(R (R Z5645 u26 26) u90 90),(R u76 Z178 76)⟩,⟨(R u76 Z810 76),Z2978,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1781 u97 97),Z3517,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u43 Z2214 43),(R (R Z5229 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z331,(R u113 Z2604 113),Z5865,Z331⟩,⟨Z1144,Z3052,Z1144,Z1144⟩,⟨Z1890,Z3688,Z1890,Z1890⟩,⟨(R u107 Z2270 107),Z5305,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u76 Z500 76),(R u113 Z2714 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u76 Z500 76)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R u109 Z3143 109),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨Z2049,Z3861,Z2049,Z2049⟩,⟨(R u109 Z2324 109),(R (R Z5526 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u109 Z659 109),Z2795,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1588 29),(R Z3261 u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u102 Z2088 102),Z4783,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5582 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u107 Z2419 107) 109),(R (R Z5595 u26 26) u90 90),(R u65 Z19 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z2841,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),Z3378,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2093,(R (R Z4824 u23 23) u87 87),Z2093,Z2093⟩⟩,⟨⟨(R u65 Z225 65),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5693,(R u65 Z225 65)⟩,⟨(R u20 Z990 20),(R Z2995 u90 90),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,Z3614,Z1837,Z1837⟩,⟨(R u107 Z2228 107),(R (R Z5241 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z356,(R u20 Z2648 20),(R (R (R Z7319 u16 16) u64 64) u128 128),Z356⟩,⟨Z1221,(R u92 Z3082 92),Z1221,Z1221⟩,⟨(R u102 Z1991 102),Z3758,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z2757 u38 38),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R Z3182 u30 30) u64 64),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨Z2059,Z3875,Z2059,Z2059⟩,⟨(R u45 Z2332 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2458 u16 16) u64 64),(R (R Z5612 u26 26) u90 90),(R u65 Z28 65)⟩,⟨Z758,(R u49 Z2902 49),Z758,Z758⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z3456,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z4834 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u14 Z249 14),(R u113 Z2550 113),Z5756,(R u14 Z249 14)⟩,⟨Z1095,(R u43 Z3016 43),Z1095,Z1095⟩,⟨Z1866,Z3619,Z1866,Z1866⟩,⟨(R u107 Z2240 107),Z5249,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z403,(R Z2677 u84 84),(R (R Z7344 u16 16) u30 30),Z403⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R u45 Z3108 45),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2017,Z3763,Z2017,Z2017⟩,⟨(R u45 Z2306 45),(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u107 Z557 107),Z2773,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1575 29),(R Z3208 u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2069,Z3882,Z2069,Z2069⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5570 u23 23) u87 87),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2483,(R (R Z5624 u26 26) u90 90),(R u65 Z115 65)⟩,⟨Z775,Z2952,Z775,Z775⟩,⟨Z1731,Z3464,Z1731,Z1731⟩,⟨Z2203,(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90),Z2203,Z2203⟩⟩,⟨⟨Z305,(R u113 Z2556 113),Z5770,Z305⟩,⟨Z1132,(R u107 Z3037 107),Z1132,Z1132⟩,⟨Z1886,Z3670,Z1886,Z1886⟩,⟨(R u43 Z2248 43),Z5284,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u14 Z477 14),(R u49 Z2687 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u14 Z477 14)⟩,⟨(R u92 Z1391 92),(R u109 Z3134 109),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2028,Z3810,Z2028,Z2028⟩,⟨(R u109 Z2315 109),(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z2787,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1582,(R Z3235 u64 64),Z1582,Z1582⟩,⟨Z2082,(R (R Z4771 u26 26) u90 90),Z2082,Z2082⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5577 u23 23) u87 87),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5646 u26 26) u90 90),(R u76 Z185 76)⟩,⟨Z812,Z2984,Z812,Z812⟩,⟨(R u43 Z1789 43),Z3560,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u43 Z2221 43),(R (R Z5231 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z335,(R u113 Z2613 113),(R (R (R Z6855 u30 30) u64 64) u128 128),Z335⟩,⟨Z1201,(R (R Z3074 u28 28) u64 64),Z1201,Z1201⟩,⟨(R (R Z1913 u33 33) u38 38),Z3719,(R (R Z1913 u33 33) u38 38),(R (R Z1913 u33 33) u38 38)⟩,⟨(R u107 Z2271 107),Z5306,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R u113 Z2720 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 (R (R Z1461 u84 84) u90 90) 92),(R u109 Z3145 109),(R u92 (R (R Z1461 u84 84) u90 90) 92),(R u92 (R (R Z1461 u84 84) u90 90) 92)⟩,⟨Z2054,Z3863,Z2054,Z2054⟩,⟨(R u109 Z2325 109),(R (R Z5527 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z2815,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1591,Z3322,Z1591,Z1591⟩,⟨(R u102 Z2089 102),(R (R (R (R Z4813 u23 23) u26 26) u87 87) u90 90),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5583 u23 23) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u107 Z2420 107) 109),(R (R Z5608 u26 26) u90 90),(R u65 Z20 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z2867,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1621 u93 93),Z3418,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2094,(R (R Z4825 u23 23) u87 87),Z2094,Z2094⟩⟩,⟨⟨(R u65 Z227 65),(R u49 Z2527 49),Z5700,(R u65 Z227 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R Z2998 u90 90),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1858,Z3615,Z1858,Z1858⟩,⟨(R u107 Z2229 107),(R (R Z5242 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z360,Z2659,(R (R Z7323 u16 16) u30 30),Z360⟩,⟨Z1243,(R u92 Z3093 92),Z1243,Z1243⟩,⟨(R u102 Z1992 102),Z3759,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z2759 u38 38),(R (R Z7814 u64 64) u128 128),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R Z3184 u30 30) u64 64),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨Z2066,Z3878,Z2066,Z2066⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5546 u23 23) u87 87),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z2459 u16 16) u64 64),(R (R Z5613 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z772,(R u113 Z2924 113),Z772,Z772⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z3460,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z4837 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u14 Z261 14),(R u113 Z2552 113),Z5757,(R u14 Z261 14)⟩,⟨Z1102,(R u43 Z3018 43),Z1102,Z1102⟩,⟨Z1870,Z3620,Z1870,Z1870⟩,⟨(R u107 Z2241 107),Z5253,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2678 u84 84),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R u45 Z3113 45),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2018,Z3764,Z2018,Z2018⟩,⟨(R u45 Z2309 45),(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R u102 Z2774 102),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u29 Z1576 29),Z3209,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u102 Z2077 102),Z3885,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u109 Z2356 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2484 u128 128),(R (R Z5634 u26 26) u90 90),(R u65 Z127 65)⟩,⟨(R u76 Z808 76),Z2958,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u102 Z1768 102),Z3465,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2204,(R (R Z5223 u23 23) u87 87),Z2204,Z2204⟩⟩,⟨⟨Z309,(R u113 Z2558 113),Z5774,Z309⟩,⟨Z1135,(R u107 Z3042 107),Z1135,Z1135⟩,⟨Z1888,Z3680,Z1888,Z1888⟩,⟨(R u43 Z2250 43),Z5297,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R u49 Z2688 49),(R Z7383 u16 16),(R (R Z483 u12 12) u26 26)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R u109 Z3137 109),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2041,Z3830,Z2041,Z2041⟩,⟨(R u109 Z2316 109),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u76 Z613 76),Z2789,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u29 Z1584 29),(R Z3258 u128 128),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2083,Z4772,Z2083,Z2083⟩,⟨(R u109 Z2361 109),(R (R Z5579 u23 23) u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u113 Z2506 113),(R (R Z5649 u26 26) u90 90),(R Z190 u84 84)⟩,⟨(R u76 Z821 76),Z2986,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1815 107),Z3589,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u43 Z2222 43),(R (R Z5233 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R Z349 u87 87),Z2628,(R (R Z7015 u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1215,(R (R Z3075 u28 28) u64 64),Z1215,Z1215⟩,⟨(R u109 (R u102 Z1918 102) 109),Z3733,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5308,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩⟩,⟨⟨Z512,(R u113 Z2725 113),(R (R Z7467 u64 64) u128 128),Z512⟩,⟨(R u29 Z1477 29),Z3158,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2056,Z3866,Z2056,Z2056⟩,⟨(R u109 Z2327 109),(R (R Z5528 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z2818,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1608,Z3326,Z1608,Z1608⟩,⟨(R u102 Z2090 102),(R (R Z4814 u23 23) u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5586 u23 23) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u107 Z2421 107) 109),(R (R Z5610 u26 26) u90 90),(R u65 Z24 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z2888 u128 128),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1625,Z3451,Z1625,Z1625⟩,⟨Z2095,(R (R Z4826 u26 26) u90 90),Z2095,Z2095⟩⟩,⟨⟨(R u65 Z232 65),(R u49 Z2529 49),Z5707,(R u65 Z232 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R u43 Z3005 43),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1860,Z3616,Z1860,Z1860⟩,⟨(R u107 Z2235 107),(R (R Z5244 u26 26) u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z400,Z2665,(R (R (R Z7331 u16 16) u64 64) u128 128),Z400⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z3099 u128 128),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u102 Z1993 102),Z3760,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨(R u107 Z551 107),Z2762,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R Z3205 u128 128),Z1572,Z1572⟩,⟨Z2067,Z3880,Z2067,Z2067⟩,⟨(R u45 Z2335 45),(R (R Z5549 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2479,(R (R Z5615 u26 26) u90 90),(R u1 Z40 1)⟩,⟨Z773,Z2942,Z773,Z773⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z3462,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2155,Z4847,Z2155,Z2155⟩⟩,⟨⟨(R Z270 u38 38),(R u113 Z2553 113),Z5760,(R Z270 u38 38)⟩,⟨Z1105,(R u107 Z3031 107),Z1105,Z1105⟩,⟨Z1877,Z3654,Z1877,Z1877⟩,⟨(R u43 Z2243 43),Z5256,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z459,(R Z2679 u84 84),(R (R Z7362 u16 16) u30 30),Z459⟩,⟨(R (R Z1304 u81 81) u90 90),(R u45 (R u29 Z3115 29) 45),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2020,Z3765,Z2020,Z2020⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z2775,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1578,(R Z3232 u64 64),Z1578,Z1578⟩,⟨(R u102 Z2079 102),Z3886,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z5575 u23 23) u87 87),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩⟩,⟨⟨⟨Z141,(R Z2485 u128 128),(R (R Z5637 u26 26) u90 90),Z141⟩,⟨(R u76 Z809 76),Z2963,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u102 Z1774 102),Z3467,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u43 Z2213 43),(R (R Z5226 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z328,(R u113 Z2602 113),Z5775,Z328⟩,⟨Z1136,(R u107 Z3044 107),Z1136,Z1136⟩,⟨Z1889,Z3684,Z1889,Z1889⟩,⟨(R u107 Z2269 107),Z5303,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u76 Z489 76),(R u49 Z2693 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u76 Z489 76)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R u109 Z3139 109),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2043,Z3860,Z2043,Z2043⟩,⟨(R u109 Z2317 109),(R (R Z5525 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u109 Z657 109),Z2792,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1585 29),(R Z3260 u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u102 Z2086 102),Z4782,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z5580 u23 23) u87 87),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u113 Z2507 113),(R (R Z5652 u26 26) u90 90),(R u1 Z200 1)⟩,⟨(R u76 Z822 76),Z2989,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1819 107),Z3591,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u43 Z2224 43),(R (R Z5234 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z353,Z2645,(R (R (R Z7144 u30 30) u64 64) u128 128),Z353⟩,⟨(R u20 Z1218 20),(R (R Z3077 u28 28) u64 64),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z3735,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u107 Z2273 107),Z5309,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u43 Z531 43),Z2734,(R (R Z7611 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R Z3180 u30 30) u64 64),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨Z2057,Z3873,Z2057,Z2057⟩,⟨(R u109 Z2328 109),(R (R Z5530 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z2821,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1617,Z3327,Z1617,Z1617⟩,⟨(R u102 Z2091 102),(R (R Z4821 u23 23) u87 87),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5591 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10212 ok10212)
